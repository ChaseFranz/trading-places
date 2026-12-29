"""Time stamps from outside services for every commit of this repository. Needs Python (standard library only), git and OpenSSL.

python -I -B -X utf8 timestamp.py make GIT REPO STAMPS             lists all commits, on all branches, that stand in no earlier list, and writes a
                                                                   statement about them into a new folder below STAMPS. Sends nothing. The
                                                                   statement names all branches and tags: so make it where there are only those
                                                                   that may be shown, and never change a stamped commit later.
python -I -B -X utf8 timestamp.py send FOLDER OPENSSL              sends a number made from the statement's fingerprint and a random number to
                                                                   OpenTimestamps (32 bytes), and a question that holds the fingerprint to FreeTSA
                                                                   (about 70 bytes). Keeps what comes back. If one of the two did not answer at all,
                                                                   run it again. (OpenTimestamps has three calendars: one that is silent does no harm.)
python -I -B -X utf8 timestamp.py complete FOLDER                  some hours later: fetches the way from the promise of OpenTimestamps to a Bitcoin
                                                                   block, and the head of that block (from blockstream.info, by its number).
python -I -B -X utf8 timestamp.py show FOLDER OPENSSL              says what the stamps of a folder show, and whether its list is the one in the
                                                                   statement. Needs no net.
python -I -B -X utf8 timestamp.py check GIT REPO STAMPS OPENSSL    works all lists out again from the repository, compares, looks at all stamps, holds
                                                                   the files that lie in the folder REPO against the last commit with a stamp, and
                                                                   says what is wrong and what is still open. Needs no net.
python -I -B -X utf8 timestamp.py one GIT REPO FOLDER COMMIT       is this one commit the one in the list of this folder, and the list the one in
                                                                   the statement? Needs nothing of the repository but this commit with its files.
python -I -B -X utf8 timestamp.py part GIT REPO STAMPS COMMIT PATH NEWFOLDER
                                                                   writes what is needed to show one file alone, as it stood at this commit.
The exit code is 1 if something is wrong, and for "send" also if a service did not answer, for "complete" also if no block is reached yet.

A folder below STAMPS holds:
  commits.csv        one line for each commit: a number, git's name for it, the date written in it, and two SHA-256 fingerprints: that of all the
                     files as they stood at this commit, and that of the commit itself. (The commit names the ones before it.)
  statement.txt      where each branch stood, the fingerprint of commits.csv, and that of the statement before this one
  statement.txt.ots  the proof of OpenTimestamps, in the form that its own programs read
  bitcoin-block-N.txt  the head of the Bitcoin block to which the proof leads (80 bytes), its number and its name
  freetsa.tsq, .tsr  the question to FreeTSA and its signed answer (RFC 3161)

How the two fingerprints of a commit are worked out: "itself" is the SHA-256 of what `git cat-file commit NAME` gives. "All files" is that of the top
folder. For a folder, write one line for each thing in it, in git's order: "MODE NAME FINGERPRINT" and a line end. MODE is git's own: 100644 for a file (100755 if
it is marked as a program, 120000 for a link) and 40000 for a folder. The fingerprint of a file is the SHA-256 of its content, and that of a folder is the SHA-256 of its lines.

What a stamp shows: that the statement was there at the time of the stamp at the latest, and with it each commit in the list.
What it does not show: that a commit was there earlier (the dates in the commits are what git was told), who wrote it, or that it is right.
Whoever wants to use a stamp has to keep the files of its folder byte for byte, and the repository.
What this program cannot see: that the last folder is missing, and whether a block with this name stands in the chain of Bitcoin. Any public list of its
blocks shows the second: number and name in bitcoin-block-N.txt have to belong together there, and the date there has to be the one that is shown here.
"check" does not look at .git, .lake and __pycache__, nor for further files in the folders of the stamps.
Take this program from the original, not from the copy that is to be checked, and use it on a clone of your own: a .git that somebody else has set up can make
git do odd things.
"""
import datetime, hashlib, os, re, secrets, ssl, subprocess, sys, tempfile, time, urllib.request

CALENDARS = ["https://a.pool.opentimestamps.org", "https://b.pool.opentimestamps.org", "https://finney.calendar.eternitywall.com"]
FREETSA = "https://freetsa.org/tsr"
# SHA-256 fingerprints of FreeTSA's certificates as they stand on https://www.freetsa.org/freetsa.html, section 9, read on 28 December 2026
FREETSA_ROOT = "a6379e7cecc05faa3cbf076013d745e327bbbaa38c0b9af22469d4701d18aabc"
FREETSA_STAMPER = "32e841a95cc1164101ffde41298ef2fc75c1c4372ef095e88a6bbd47dfb191fc"
HEAD = "number,commit,date_written_in_it,sha256_of_all_files_at_this_commit,sha256_of_the_commit_itself"
LIST, BEFORE, FIRST = "SHA-256 of the list (commits.csv): ", "SHA-256 of the statement before this one: ", "none, this is the first"
WHEN = "written on this machine at "
LEFT_OUT = (".git", ".lake", "__pycache__")     # folders of git, of Lean's builds and of Python's
sha256 = lambda b: hashlib.sha256(b).hexdigest()
plain = lambda s: re.sub(r"[^ -~]", "?", str(s))[:200]          # words from outside, before they reach the screen


def read(*p):
    if os.path.getsize(os.path.join(*p)) > 2 ** 25: raise ValueError("this file is longer than any of its kind: " + os.path.join(*p))
    with open(os.path.join(*p), "rb") as f: return f.read()


def mark_of(p):
    """The SHA-256 of a file of any length."""
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(2 ** 20), b""): h.update(b)
    return h.hexdigest()


def write(b, *p):
    with open(os.path.join(*p), "xb") as f: f.write(b)


def there(*p): return os.path.exists(os.path.join(*p))


# ---- the commits

def run(git, repo, *a, data=None):
    """git, without stand-ins for commits, and without fetching what is missing (settings in a folder handed over could start a program by that)."""
    r = subprocess.run([git, "--no-replace-objects", "-C", repo, *a], input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="none"))
    if r.returncode: raise SystemExit("SOMETHING IS WRONG, git says: " + plain(r.stderr.decode("utf8", "replace").strip()))
    return r.stdout


def branches(git, repo):
    """The name of each branch and tag, and the commit it stands at."""
    rows = run(git, repo, "for-each-ref", "--format=%(refname) %(symref)", "refs/heads", "refs/remotes", "refs/tags").decode().splitlines()
    return [(r.strip(), run(git, repo, "rev-parse", r.strip() + "^{commit}").decode().strip()) for r in rows if " " not in r.strip()]


def objects(git, repo, commits):
    """The commits and all folders and files in them: git's name -> (kind, content)."""
    names = run(git, repo, "rev-list", "--objects", "--no-walk", "--stdin", data=("\n".join(commits) + "\n").encode()).decode("utf8", "replace")
    names = sorted(set(l.split(" ", 1)[0] for l in names.split("\n") if l.strip()))
    out = run(git, repo, "cat-file", "--batch", data=("\n".join(names) + "\n").encode())
    got = {}; pos = 0
    for n in names:
        end = out.index(b"\n", pos); name, kind, size = out[pos:end].decode().split(); size = int(size); pos = end + 1
        assert name == n
        got[n] = (kind, out[pos:pos + size]); pos += size + 1
    return got


def inside(got, sha, name, memo):
    """What is in a folder: one line for each thing (mode, name, SHA-256 of its content), and git's name for each."""
    raw = got[name][1]; pos = 0; lines = []; children = {}
    while pos < len(raw):
        a = raw.index(b" ", pos); b = raw.index(b"\0", a); mode, fname, child = raw[pos:a], raw[a + 1:b], raw[b + 1:b + 21].hex(); pos = b + 21
        if any(x < 32 for x in fname): raise SystemExit("a name with a control character in it would blur the list: " + repr(fname))
        if mode == b"40000": inner = folder(got, sha, child, memo)
        elif mode != b"160000" and child in got and got[child][0] == "blob": inner = sha[child]
        else: raise ValueError("the list would not hold what is in this (a repository inside this one, or a folder written in an odd way): " + repr(mode + b" " + fname))
        lines.append(mode + b" " + fname + b" " + inner.encode() + b"\n"); children[fname] = child
    return b"".join(lines), children


def folder(got, sha, name, memo):
    """The SHA-256 of the lines of a folder."""
    if name not in memo: memo[name] = sha256(inside(got, sha, name, memo)[0])
    return memo[name]


def written(commit):
    """The date of the commit, as it stands in it."""
    line = [l for l in commit.split(b"\n\n", 1)[0].split(b"\n") if l.startswith(b"committer ")][0]; seconds, zone = line.decode("utf8", "replace").rsplit(" ", 2)[1:]
    away = (int(zone[1:3]) * 60 + int(zone[3:5])) * (-1 if zone[0] == "-" else 1)
    t = datetime.datetime(1970, 1, 1) + datetime.timedelta(seconds=int(seconds), minutes=away)
    return t.strftime("%Y-%m-%dT%H:%M:%S") + ("Z" if not away else zone[:3] + ":" + zone[3:5])


def top(commit): return commit.split(b"\n", 1)[0].split()[1].decode()


def lines_for(git, repo, commits):
    """For each commit the three things that stand behind its name in the list."""
    if not commits: return {}
    got = objects(git, repo, commits); sha = {n: sha256(c) for n, (k, c) in got.items()}; memo = {}
    return {c: f"{written(got[c][1])},{folder(got, sha, top(got[c][1]), memo)},{sha[c]}" for c in commits}


def chain(stamps):
    """The folders in the order in which each statement names the one before it, and those that hang on nothing."""
    if not os.path.isdir(stamps): return [], []
    rest = {d: read(stamps, d, "statement.txt").split(b"\n") for d in sorted(os.listdir(stamps)) if there(stamps, d, "statement.txt")}; row, mark = [], FIRST
    while True:
        after = [d for d, t in rest.items() if any(l.startswith((BEFORE + mark).encode()) for l in t)]
        if len(after) != 1: return row, list(rest)
        row.append(after[0]); mark = sha256(b"\n".join(rest.pop(after[0])))


def folders(stamps):
    row, loose = chain(stamps); return row + loose


ROW = re.compile(r"[0-9]+,[0-9a-f]{40},[0-9TZ:+-]+,[0-9a-f]{64},[0-9a-f]{64}")


def listed(stamps, d):
    rows = read(stamps, d, "commits.csv").decode().split("\n")
    if rows[0] != HEAD or rows[-1] != "" or not all(ROW.fullmatch(r) for r in rows[1:-1]): raise ValueError("the list cannot be read (changed, or saved with other line ends)")
    return [r.split(",", 2) for r in rows[1:-1]]


def told(out, start):
    """What the statement says in the line that begins like this. Nothing if there is no such line, or more than one: then it could say two things."""
    x = [l[len(start):] for l in read(out, "statement.txt").decode("utf8", "replace").split("\n") if l.startswith(start)]; return x[0] if len(x) == 1 else ""


def own_time(out):
    """The time that the statement gives of itself, if it does so plainly."""
    x = told(out, WHEN); return x if re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", x) else ""


def holds(out):
    """Whether the list in this folder is the one whose fingerprint stands in the statement."""
    return there(out, "commits.csv") and told(out, LIST) == sha256(read(out, "commits.csv"))


def standins(git, repo):
    """Stand-ins (git replace): with them git shows other things under a name than those that are checked here."""
    x = run(git, repo, "for-each-ref", "--format=%(refname)", "refs/replace").decode("utf8", "replace").split()
    if x: print("THERE ARE STAND-INS IN THIS REPOSITORY, git shows other things for these names than those checked here:", plain(", ".join(x)))
    return bool(x)


def lying(git, repo, stamps, sure):
    """The last commit with a stamp, from the one that is checked out backwards, and how the files that lie in the folder compare with it: how many are the same, which
    are not (changed or added since), and which are missing. Git is not asked about the files: its settings, its index or stand-ins could make it say what somebody
    likes. The folders of the stamps are looked at for themselves, and LEFT_OUT is left out."""
    commit = next((c for c in run(git, repo, "rev-list", "HEAD").decode().split() if c in sure), None); want = {}; seen = set(); other = []
    if commit is None: return None, 0, [], []
    got = objects(git, repo, [commit]); sha = {n: sha256(c) for n, (k, c) in got.items()}; memo = {}; own = [os.path.realpath(os.path.join(stamps, d)) for d in folders(stamps)]

    def go(name, path):
        lines, children = inside(got, sha, name, memo)
        for l in lines.split(b"\n")[:-1]:
            mode, rest = l.split(b" ", 1); fname, mark = rest.rsplit(b" ", 1)
            if mode == b"40000": go(children[fname], path + fname + b"/")
            else: want[path + fname] = mark.decode()

    go(top(got[commit][1]), b"")
    for a, dirs, files in os.walk(repo):
        links = [d for d in dirs if os.path.islink(os.path.join(a, d))]
        dirs[:] = [d for d in dirs if d not in LEFT_OUT and d not in links and os.path.realpath(os.path.join(a, d)) not in own]
        for f in files + links:
            p = os.path.join(a, f); n = os.path.relpath(p, repo).replace(os.sep, "/")
            if n == ".git": continue
            mark = sha256(os.fsencode(os.readlink(p))) if os.path.islink(p) else mark_of(p) if os.path.isfile(p) else ""
            seen.add(os.fsencode(n))
            if mark != want.get(os.fsencode(n)): other.append(n)
    missing = [n.decode("utf8", "replace") for n in sorted(want) if n not in seen]
    missing = [n for n in missing if not set(LEFT_OUT) & set(n.split("/")) and not os.path.realpath(os.path.join(repo, n)).startswith(tuple(o + os.sep for o in own))]
    return commit, len(seen) - len(other), other, missing


def make(git, repo, stamps):
    before, loose = chain(stamps); tips = branches(git, repo)
    if loose: raise SystemExit("the row of statements is broken, run check: " + ", ".join(loose))
    for d in before:
        if not holds(os.path.join(stamps, d)): raise SystemExit("this list is not the one in its statement, run check: " + d)
    old = {r[1] for d in before for r in listed(stamps, d)}
    order = run(git, repo, "rev-list", "--reverse", "--topo-order", "--stdin", data=("\n".join(c for _, c in tips) + "\n").encode()).decode().split()
    new = [c for c in order if c not in old]
    if not new: raise SystemExit("nothing new to stamp")
    rows = lines_for(git, repo, new); table = "\n".join([HEAD] + [f"{i},{c},{rows[c]}" for i, c in enumerate(new, 1)]) + "\n"
    now = datetime.datetime.now(datetime.timezone.utc)
    text = "\n".join([
        "What was in the repository trading-places of Chase Franz",
        "written on this machine at " + now.strftime("%Y-%m-%dT%H:%M:%SZ"),
        f"commits in the list beside this text: {len(new)}" + (", all that stood in no earlier list" if before else ", all there were on all branches"),
        "where the branches stood:"] + [f"  {c} {name}" for name, c in tips] + [
        LIST + sha256(table.encode()),
        BEFORE + (sha256(read(stamps, before[-1], "statement.txt")) + f" ({before[-1]})" if before else FIRST),
        "a random number, so that the fingerprint of this text gives nothing away: " + secrets.token_hex(32), ""])
    name = now.strftime("%Y-%m-%dT%H%MZ")
    if there(stamps, name): raise SystemExit("there is a stamp of this minute already, wait for the next one")
    os.makedirs(os.path.join(stamps, name)); write(table.encode(), stamps, name, "commits.csv"); write(text.encode(), stamps, name, "statement.txt")
    print(text); print("folder:", name); print("fingerprint (SHA-256 of statement.txt):", sha256(text.encode()))


def check(git, repo, stamps, openssl):
    row, loose = chain(stamps); seen = set(); sure = set(); last = None; good = True; still = []
    if not row and not loose: print("SOMETHING IS WRONG: there is no stamp in", stamps); return False
    for d in sorted(x for x in os.listdir(stamps) if os.path.isdir(os.path.join(stamps, x)) and x not in row + loose): good = False; print(plain(d) + ": A FOLDER WITHOUT A STATEMENT")
    for d in row + loose:
        out = os.path.join(stamps, d); own = own_time(out)
        try: rows = listed(stamps, d)
        except (OSError, ValueError) as e: good = False; last = sha256(read(stamps, d, "statement.txt")); print(f"{plain(d)}: SOMETHING IS WRONG:", plain(e)); continue
        names = [r[1] for r in rows]; kinds = run(git, repo, "cat-file", "--batch-check=%(objecttype)", data=("\n".join(names) + "\n").encode()).decode().splitlines() if names else []
        gone = [n for n, k in zip(names, kinds) if k != "commit"]; lost = set(gone); real = lines_for(git, repo, [n for n in names if n not in lost])
        a = bool(rows) and [r[0] for r in rows] == [str(i) for i in range(1, len(rows) + 1)] and all(real[c] == rest for _, c, rest in rows if c in real) and not seen & set(names) and len(names) == len(set(names))
        b = holds(os.path.join(stamps, d))
        c = d in row and (told(out, BEFORE) == FIRST if last is None else told(out, BEFORE).startswith(last))
        n = bool(own) and d == own[:13] + own[14:16] + "Z"; good = good and a and b and c and n and not gone
        print(f"{plain(d)}: {len(names)} commits | the list is that of the repository: {a} | the statement holds it: {b} | and names the statement before: {c} | the folder is named after its time: {n}")
        for x in gone: print("  THIS COMMIT IS NOT IN THIS REPOSITORY:", x)
        well, more = show(os.path.join(stamps, d), openssl); good = good and well; sure |= set(names) if well and a and b and c and not gone else set(); still += [plain(d) + ": " + x for x in more]
        seen |= set(names); last = sha256(read(stamps, d, "statement.txt"))
    every = set(run(git, repo, "rev-list", "--all").decode().split()); print("commits in a list:", len(seen)); good = good and not standins(git, repo)
    for x in sorted(seen - every): print("  on no branch any more, git may clean it up:", x)
    if every - seen: still.append(f"commits that stand in no list yet ({len(every - seen)}): " + ", ".join(sorted(every - seen)[:5]))
    last_one, alike, other, missing = lying(git, repo, stamps, sure); some = lambda x: ", ".join(plain(n) for n in x[:12]) + (" and more" if len(x) > 12 else "")
    if last_one is None: still.append("no stamp speaks for the files that lie here")
    else: print(f"files that lie here, held against the last commit with a stamp ({last_one}): {alike} the same, {len(other)} changed or added, {len(missing)} missing")
    if other: still.append(f"no stamp speaks for these files, they were changed or added since ({len(other)}): " + some(other))
    if missing: still.append(f"these files of that commit are missing here ({len(missing)}): " + some(missing))
    print("SOMETHING IS WRONG" if not good else "NOTHING IS WRONG. Still open:" if still else "ALL IS WELL")
    for x in still: print(" ", x)
    return good


def one(git, repo, out, commit):
    """Is this one commit the one in the list, and the list the one in the statement?"""
    rest = [r[2] for r in listed(*os.path.split(os.path.abspath(out))) if r[1] == commit]; same = rest == [lines_for(git, repo, [commit])[commit]]; ours = holds(out)
    same = not standins(git, repo) and same
    print("this commit is the one in the list" if same else "THIS COMMIT IS NOT IN THE LIST" if not rest else "THIS COMMIT IS NOT THE ONE IN THE LIST")
    print("this list is the one in the statement. What its stamps say: show" if ours else "THIS LIST IS NOT THE ONE IN THE STATEMENT, so no stamp speaks for it"); return same and ours


def part(git, repo, stamps, commit, path, new):
    """What is needed to show one file alone: the file, the lines of each folder above it, and a text that says how they hang together."""
    home = [(d, r[2].split(",")[1]) for d in folders(stamps) for r in listed(stamps, d) if r[1] == commit]
    if not home: raise SystemExit("this commit stands in no list")
    if not holds(os.path.join(stamps, home[0][0])): raise SystemExit("this list is not the one in its statement, run check: " + home[0][0])
    got = objects(git, repo, [commit]); sha = {n: sha256(c) for n, (k, c) in got.items()}; memo = {}; at = top(got[commit][1]); steps = path.strip("/").split("/"); levels = []
    for i, x in enumerate(steps):
        lines, children = inside(got, sha, at, memo); levels.append(lines); at = children.get(x.encode())
        if at is None or got[at][0] != ("blob" if i == len(steps) - 1 else "tree"): raise SystemExit("there is no such file at this commit: " + path)
    assert sha256(levels[0]) == home[0][1], "the list does not fit"
    os.makedirs(new); write(got[at][1], new, "file-" + steps[-1]); n = len(levels)
    for i, lines in enumerate(levels): write(lines, new, f"folder-{n - i}.txt")
    say = ["One file of the repository trading-places of Chase Franz: " + path, "as it stood at the commit " + commit, "", f"1. file-{steps[-1]} has the SHA-256 {sha[at]}.",
           f'   It stands in folder-1.txt, in the line of "{steps[-1]}".']
    for i in range(1, n + 1):
        say += [f"{i + 1}. folder-{i}.txt has the SHA-256 {sha256(levels[n - i])}.",
                f'   It stands in folder-{i + 1}.txt, in the line of "{steps[n - i - 1]}".' if i < n else f"   It stands in commits.csv of the stamp {home[0][0]}, in the line of the commit, as the fingerprint of all files."]
    say += [f"{n + 2}. The SHA-256 of commits.csv stands in statement.txt, and the two time stamps are for statement.txt.", "",
            "So this folder and the folder of the stamp are all that is needed. The files folder-N.txt also show the names of the other things in these", "folders, with their fingerprints, but nothing of what is in them.", ""]
    write("\n".join(say).encode(), new, "how.txt"); print("\n".join(say))


# ---- the OpenTimestamps proof file. The limits are those of its own programs, so that they can read whatever is written here.

MAGIC = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
PENDING, BITCOIN = bytes.fromhex("83dfe30d2ef90c8e"), bytes.fromhex("0588960d73d71901")
KNOWN = re.compile(r"https://([a-z0-9-]+\.)+calendar\.(opentimestamps\.org|eternitywall\.com|catallaxy\.com)")


class Bytes:
    def __init__(self, b): self.b, self.pos = b, 0
    def take(self, n):
        if n < 0 or self.pos + n > len(self.b): raise ValueError("the proof breaks off")
        self.pos += n; return self.b[self.pos - n:self.pos]
    def number(self):
        value, shift = 0, 0
        while True:
            x = self.take(1)[0]; value |= (x & 0x7f) << shift; shift += 7
            if not x & 0x80: return value
            if shift >= 63: raise ValueError("number too long")
    def text(self, most):
        n = self.number()
        if n > most: raise ValueError("part too long")
        return self.take(n)
    def end(self):
        if self.pos != len(self.b): raise ValueError("something is left over at the end")


def number(n):
    out = b""
    while True:
        out += bytes([n & 0x7f | (0x80 if n > 0x7f else 0)]); n >>= 7
        if not n: return out


def step(op, arg, msg):
    if op == 0x08: return hashlib.sha256(msg).digest()
    if op == 0xf0: out = msg + arg
    elif op == 0xf1: out = arg + msg
    elif op == 0x02: return hashlib.sha1(msg).digest()
    elif op == 0x03: return hashlib.new("ripemd160", msg).digest()
    else: raise ValueError("unknown step " + hex(op))
    if len(out) > 4096: raise ValueError("message too long")
    return out


def meaning(kind, content):
    """What a thing seen says: the address of a calendar, or the number of a block."""
    r = Bytes(content)
    if kind == PENDING:
        x = r.text(1000).decode("ascii")
        if not re.fullmatch(r"[A-Za-z0-9._/:-]*", x): raise ValueError("strange address")
    elif kind == BITCOIN:
        x = r.number()
        if x >= 2 ** 32: raise ValueError("strange block number")
    else: return None
    r.end(); return x


def read_proof(r, msg, depth=0):
    """What hangs on this message: [('seen', kind, content)] and [('step', op, arg, what hangs on the outcome)]."""
    if depth > 255: raise ValueError("too deep")
    out, had = [], set()
    while True:
        tag = r.take(1)[0]; more = tag == 0xff
        if more: tag = r.take(1)[0]
        if tag == 0: kind, content = r.take(8), r.text(8192); meaning(kind, content); out.append(("seen", kind, content))
        else:
            arg = r.text(4096) if tag in (0xf0, 0xf1) else b""
            if tag in (0xf0, 0xf1) and not arg: raise ValueError("empty step")
            if (tag, arg) in had: raise ValueError("the same step twice")
            had.add((tag, arg)); out.append(("step", tag, arg, read_proof(r, step(tag, arg, msg), depth + 1)))
        if not more: return out


def write_proof(tree):
    parts = []
    for x in sorted(tree, key=lambda x: (x[0] != "seen", x[1] if x[0] == "seen" else bytes([x[1]]), x[2])):
        if x[0] == "seen": parts.append(b"\x00" + x[1] + number(len(x[2])) + x[2])
        else: parts.append(bytes([x[1]]) + (number(len(x[2])) + x[2] if x[1] in (0xf0, 0xf1) else b"") + write_proof(x[3]))
    return b"".join(b"\xff" + p for p in parts[:-1]) + parts[-1]


def merge(a, b):
    """Two trees that hang on the same message, as one."""
    out = list(a)
    for y in b:
        if y[0] == "seen":
            if y not in out: out.append(y)
            continue
        for k, x in enumerate(out):
            if x[0] == "step" and x[1:3] == y[1:3]: out[k] = ("step", x[1], x[2], merge(x[3], y[3])); break
        else: out.append(y)
    return out


def whole_answer(b, msg):
    r = Bytes(b); tree = read_proof(r, msg); r.end(); return tree


def load_proof(out, b=None):
    digest = hashlib.sha256(read(out, "statement.txt")).digest(); b = b or read(out, "statement.txt.ots"); head = MAGIC + b"\x01\x08" + digest
    if not b.startswith(head): raise ValueError("this proof file does not belong to this statement")
    return digest, whole_answer(b[len(head):], digest)


def ends(tree, msg):
    for x in tree:
        if x[0] == "seen": yield x[1], x[2], msg
        else: yield from ends(x[3], step(x[1], x[2], msg))


# ---- the Bitcoin blocks

BLOCKS = "https://blockstream.info/api"
WORK = 76   # a block of these years takes about 2 to the 79 tries. A head that shows fewer than 2 to this many is not believed.


def head_of(raw):
    """Name and time of a block from its 80 bytes, if they show enough work. Nobody has to be trusted for this: making such bytes costs that work."""
    if len(raw) != 80: raise ValueError("the head of a block has 80 bytes")
    name = hashlib.sha256(hashlib.sha256(raw).digest()).digest()[::-1]; bits = int.from_bytes(raw[72:76], "little")
    target = (bits & 0x7fffff) << 8 * ((bits >> 24) - 3) if bits >> 24 >= 3 else 0
    if int.from_bytes(name, "big") > target or target >> 256 - WORK: raise ValueError("this head of a block does not show enough work")
    return name.hex(), datetime.datetime.fromtimestamp(int.from_bytes(raw[68:72], "little"), datetime.timezone.utc)


def in_block(out, height, msg, fetch):
    """Whether the block with this number holds the message, and its date. Its head is kept in the folder. Only the number of the block is asked for."""
    f = f"bitcoin-block-{height}.txt"
    if there(out, f):
        told = dict(l.split(" ", 1) for l in read(out, f).decode().split("\n")[:-1]); raw = bytes.fromhex(told["head"])
        if read(out, f) != f"number {height}\nname {told['name']}\nhead {raw.hex()}\n".encode(): raise ValueError("the file of the block is not as it was written")
    elif fetch:
        name = ask(f"{BLOCKS}/block-height/{height}", "text/plain").decode().strip()
        if not re.fullmatch(r"[0-9a-f]{64}", name): raise ValueError("strange answer")
        raw = bytes.fromhex(ask(f"{BLOCKS}/block/{name}/header", "text/plain").decode().strip()); told = {"name": name}
    else: return None
    name, when = head_of(raw)
    if name != told["name"]: raise ValueError("this head belongs to another block")
    if raw[36:68] != msg: raise ValueError(f"the proof does not lead to block {height}")
    if not there(out, f): write(f"number {height}\nname {name}\nhead {raw.hex()}\n".encode(), out, f)
    return when


# ---- sending, completing, showing

class Stay(urllib.request.HTTPRedirectHandler):
    """A service that answers with another address is not followed."""
    def redirect_request(self, *a, **k): return None


OPENER = urllib.request.build_opener(Stay)
MOST = 20000    # bytes of an answer


def ask(url, accept, data=None, kind=None):
    h = {"User-Agent": "timestamp-client", "Accept": accept}; b = b""; until = time.monotonic() + 60
    if kind: h["Content-Type"] = kind
    with OPENER.open(urllib.request.Request(url, data=data, headers=h), timeout=30) as r:
        while True:
            x = r.read1(4096); b += x
            if not x: return b
            if len(b) > MOST: raise ValueError("answer too long")
            if time.monotonic() > until: raise ValueError("answer too slow")


def ask_freetsa(q):
    """The certificate of their web page is checked either way. Python may lack the authority behind it; Windows' own web client brings its own list."""
    try: return ask(FREETSA, "application/timestamp-reply", read(q), "application/timestamp-query")
    except Exception as e: first = e
    curl = os.path.join(os.environ.get("SystemRoot", ""), "System32", "curl.exe")
    if os.name != "nt" or not os.path.isabs(curl) or not os.path.exists(curl): raise first
    r = subprocess.run([curl, "-q", "-sS", "--fail", "--max-time", "40", "--max-filesize", str(MOST), "-w", "%{http_code}", "-A", "timestamp-client", "-H", "Content-Type: application/timestamp-query",
                        "-H", "Accept: application/timestamp-reply", "--data-binary", "@" + q, FREETSA], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode or r.stdout[-3:] != b"200" or len(r.stdout) > MOST: raise OSError(f"{first}; and with curl: {r.stderr.decode('utf8', 'replace').strip()} {r.stdout[-3:]}")
    return r.stdout[:-3]


def send(out, openssl):
    """Fetches the stamps that are not in the folder yet."""
    digest = hashlib.sha256(read(out, "statement.txt")).digest(); print("fingerprint:", digest.hex())
    if there(out, "statement.txt.ots") and there(out, "freetsa.tsr"): raise SystemExit("there are stamps in this folder already")
    if not there(out, "statement.txt.ots"):
        nonce = secrets.token_bytes(16); inner = hashlib.sha256(digest + nonce).digest(); tree = []
        for c in CALENDARS:
            try: tree = merge(tree, whole_answer(ask(c + "/digest", "application/vnd.opentimestamps.v1", inner, "application/x-www-form-urlencoded"), inner)); print("OpenTimestamps answered:", c)
            except Exception as e: print("NO ANSWER:", c, plain(e))
        if tree:
            b = MAGIC + b"\x01\x08" + digest + write_proof([("step", 0xf0, nonce, [("step", 0x08, b"", tree)])]); load_proof(out, b); write(b, out, "statement.txt.ots")
    if not there(out, "freetsa.tsr"):
        q = os.path.join(out, "freetsa.tsq")
        if not there(q): subprocess.run([openssl, "ts", "-query", "-digest", digest.hex(), "-sha256", "-cert", "-out", q], check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if digest not in read(q) or len(read(q)) > 100: print("freetsa.tsq IS NOT THE QUESTION FOR THIS STATEMENT. Nothing was sent to FreeTSA."); return False
        try:
            b = ask_freetsa(q)
            if digest not in b: raise ValueError("what came back is no stamp for this fingerprint")
            write(b, out, "freetsa.tsr"); print("FreeTSA answered")
        except Exception as e: print("NO ANSWER:", FREETSA, plain(e))
    well, _ = show(out, openssl); return well and there(out, "statement.txt.ots") and there(out, "freetsa.tsr")


def late(out, when):
    """A word of warning if a service saw the statement much later than the statement says of itself."""
    own = own_time(out)
    if not own: return " | THE STATEMENT DOES NOT SAY PLAINLY WHEN IT WAS WRITTEN: only the time of the service counts"
    days = (when - datetime.datetime.strptime(own, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc)).days
    return f" | {days} DAYS LATER THAN THE STATEMENT SAYS OF ITSELF: only the time of the service counts" if days > 1 else ""


def signed(out, openssl):
    """What FreeTSA signed, and whether the signature leads to the certificate that FreeTSA publishes. The head of an answer is signed by nobody: a forger can
    write there what looks like a time. So all of it is read from the signed part alone, and held against statement.txt itself."""
    say = lambda r: r.stdout.decode("utf8", "replace"); openssl = os.path.abspath(openssl) if os.path.dirname(openssl) else openssl
    want = sha256(read(out, "statement.txt")); lead = False
    try:
        with tempfile.TemporaryDirectory() as t:
            part, certs, root, stamper = "signed-part.der", "certs.pem", "root.pem", "stamper.pem"; write(read(out, "freetsa.tsr"), t, "answer.tsr")
            go = lambda *a: subprocess.run([openssl, *a], cwd=t, stdout=subprocess.PIPE, stderr=subprocess.PIPE)     # its own names only: OpenSSL cannot read each path
            go("ts", "-reply", "-in", "answer.tsr", "-token_out", "-out", part); go("pkcs7", "-inform", "DER", "-in", part, "-print_certs", "-out", certs)
            text = say(go("ts", "-reply", "-in", part, "-token_in", "-text")).replace("\r", "")
            when = re.findall(r"^Time stamp: ([A-Za-z0-9:. ]+ GMT)$", text, re.M)[0]; rows = re.findall(r"^ +00[01]0 - ((?:[0-9a-f]{2}[ -]){16})", text, re.M)
            at = datetime.datetime.strptime(re.sub(r"\.[0-9]+", "", when), "%b %d %H:%M:%S %Y GMT").replace(tzinfo=datetime.timezone.utc)
            ours = re.sub("[ -]", "", "".join(rows)) == want and "Hash Algorithm: sha256" in text.split("\n")
            pems = re.findall(r"-----BEGIN CERTIFICATE-----.*?-----END CERTIFICATE-----", read(t, certs).decode("ascii", "replace"), re.S)
            marks = {sha256(ssl.PEM_cert_to_DER_cert(p)): p.encode() + b"\n" for p in pems}

            def held(trusted, *more):
                r = go("ts", "-verify", "-digest", want, "-in", part, "-token_in", "-CAfile", trusted, "-attime", str(int(at.timestamp())), *more)
                return r.returncode == 0 and "Verification: OK" in say(r).splitlines()

            fits = held(certs, "-partial_chain")
            if FREETSA_ROOT in marks and FREETSA_STAMPER in marks:
                write(marks[FREETSA_ROOT], t, root); write(marks[FREETSA_STAMPER], t, stamper); lead = held(root) and held(stamper, "-partial_chain")
    except Exception as e: print("  FreeTSA: THIS ANSWER CANNOT BE READ:", type(e).__name__, plain(e)); return False
    print(f"  FreeTSA: {when} | for this statement: {ours} | signature fits: {fits} | with the certificate that FreeTSA publishes: {lead}{late(out, at)}")
    return ours and fits and lead


def show(out, openssl):
    """What the stamps say. Returns whether what is there is right, and what is still open."""
    well, still, done = holds(out), [], False
    if not well: print("  THE LIST (commits.csv) IS NOT HERE, OR NOT THE ONE IN THE STATEMENT")
    if not there(out, "statement.txt.ots"): print("  OpenTimestamps: no proof in this folder"); still.append("OpenTimestamps has not answered yet (send)")
    else:
        try:
            digest, tree = load_proof(out); waits = []
            for kind, content, msg in ends(tree, digest):
                if kind == PENDING: waits.append(meaning(kind, content))
                elif kind == BITCOIN:
                    n = meaning(kind, content); when = in_block(out, n, msg, False); done = done or bool(when)
                    print(f"  OpenTimestamps: in Bitcoin block {n}, {when:%Y-%m-%d %H:%M} UTC, give or take two hours; its head is in this folder and fits" + late(out, when) if when
                          else f"  OpenTimestamps: the proof names Bitcoin block {n}, but the head of this block is not in this folder: so this is not shown yet")
            if not done: print("  OpenTimestamps: a promise in the name of", ", ".join(waits) or "nobody", "| no Bitcoin block yet, so it shows nothing by itself"); still.append("OpenTimestamps: only a promise so far, no block (complete)")
        except Exception as e: print("  OpenTimestamps: SOMETHING IS WRONG:", plain(e)); well = False
    if not there(out, "freetsa.tsr"): fine = False; print("  FreeTSA: no answer in this folder"); still.append("FreeTSA has not answered yet (send)")
    else: fine = signed(out, openssl); well = fine and well
    if not done and not fine: print("  NO STAMP IS SHOWN IN THIS FOLDER (a promise alone can be written by anybody)"); well = False
    return well, still


def complete(out):
    """Asks each calendar for the way from its promise to a Bitcoin block. Sends only the number that the calendar gave, and the number of the block."""
    digest, tree = load_proof(out); new = [0]
    if sum(k == PENDING for k, _, _ in ends(tree, digest)) > 20: raise ValueError("this proof holds more promises than any that was made here: nobody is asked")
    for k, c, m in ends(tree, digest):
        try:
            if k == BITCOIN: in_block(out, meaning(k, c), m, True)
        except Exception as e: print("the head of block", meaning(k, c), "was not fetched, or does not fit:", plain(e))

    def go(tree, msg):
        have = any(k == BITCOIN for k, _, _ in ends(tree, msg)); res = [("step", x[1], x[2], go(x[3], step(x[1], x[2], msg))) if x[0] == "step" else x for x in tree]
        for x in tree:
            if x[0] == "step" or x[1] != PENDING or have: continue
            url = meaning(x[1], x[2]).rstrip("/")
            if not KNOWN.fullmatch(url): print("an address that is not known, left alone:", plain(url)); continue
            try: more = whole_answer(ask(url + "/timestamp/" + msg.hex(), "application/vnd.opentimestamps.v1"), msg)
            except Exception as e: print("not yet:", url, plain(e)); continue
            blocks = [(meaning(k, c), m) for k, c, m in ends(more, msg) if k == BITCOIN]
            if not blocks: print("not in a block yet:", url); continue
            try:
                for n, m in blocks: in_block(out, n, m, True)
            except Exception as e: print("NOT TAKEN, the answer does not hold:", url, plain(e)); continue
            new[0] += 1; res = merge(res, more); print("completed:", url, "block", ", ".join(str(n) for n, _ in blocks))
        return res

    tree = go(tree, digest)
    if new[0]:
        p = os.path.join(out, "statement.txt.ots"); b = MAGIC + b"\x01\x08" + digest + write_proof(tree); load_proof(out, b)
        if not there(out, "statement.txt.first.ots"): write(read(p), out, "statement.txt.first.ots")
        if os.path.lexists(p + ".new"): os.remove(p + ".new")
        write(b, p + ".new"); os.replace(p + ".new", p); print("ways to a block fetched:", new[0])
    return any(k == BITCOIN and in_block(out, meaning(k, c), m, False) for k, c, m in ends(tree, digest))


if __name__ == "__main__":
    do = {"make": make, "send": send, "check": check, "complete": complete, "one": one, "part": part, "show": lambda *a: show(*a)[0]}
    what, *a = sys.argv[1:] or [""]
    if what not in do: sys.exit(__doc__)
    if what in ("one", "part") and not re.fullmatch("[0-9a-f]{40}", (a + [""] * 4)[3]): sys.exit("the full name of the commit is needed, 40 signs: git rev-parse NAME")
    try: good = do[what](*a)
    except (OSError, ValueError, LookupError, AssertionError) as e: good = False; print("SOMETHING IS WRONG:", type(e).__name__, plain(e))
    if good is False: sys.exit(1)
