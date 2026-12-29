"""The examples of the paper "Trading places in two equal steps", worked out. Python alone, nothing to install:

    python examples.py

1 the example with numbers, and the rule behind it  2 coins with a secret
3 places for one electron each                      4 coins with odds whose step goes by no fixed sums
5 things with four faces                            6 without the first demand: one step, a chance below nought
7 the pair that always agrees: the chance -1/4      8 things with four questions: the chance -5/32
9 without the last item of the list: half a hop in the place of half the trade

Parts 2, 3, 4 and 9 and the rule in part 1 are tried on many cases, and misses are counted. The other parts are worked out in full."""
from fractions import Fraction as F
from itertools import product
import math, random
random.seed(5)

print("The numbers are those of the list at the head of this file. The examples are told in sections 3 and 4 of the paper and in A.7.")


# ---------- quantum bits, as matrices
def mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def kron(A, B): return [[a * b for a in ra for b in rb] for ra in A for rb in B]
def add(*Ms): return [[sum(x) for x in zip(*rs)] for rs in zip(*Ms)]
def times(c, A): return [[c * x for x in r] for r in A]
def dag(A): return [[complex(A[j][i]).conjugate() for j in range(len(A))] for i in range(len(A[0]))]
def tr(A): return sum(A[i][i] for i in range(len(A)))


I2 = [[1, 0], [0, 1]]; P = {1: [[0, 1], [1, 0]], 2: [[0, -1j], [1j, 0]], 3: [[1, 0], [0, -1]]}


def words(a):
    """answers in words: 1 is yes, -1 or 0 is no"""
    return ", ".join("yes" if x == 1 else "no" for x in a)


def many(ops):
    M = [[1]]
    for o in ops: M = kron(M, o)
    return M


def swap(n, i, j):
    M = many([I2] * n)
    for k in (1, 2, 3): M = add(M, many([P[k] if q in (i, j) else I2 for q in range(n)]))
    return times(.5, M)


def half_trade(n, i, j): return times(2 ** -.5, add(many([I2] * n), times(-1j, swap(n, i, j))))
def do(U, R): return mul(mul(U, R), dag(U))
def leaning(*l): return times(.5, add(I2, *[times(x, P[k + 1]) for k, x in enumerate(l)]))


def least(R, n):
    """the least chance of any row of answers, with the questions and the answers (1 yes, -1 no)"""
    return min((round(tr(mul(R, many([times(.5, add(I2, times(s, P[q]))) for q, s in zip(qs, ss)]))).real, 9), qs, ss)
               for qs in product((1, 2, 3), repeat=n) for ss in product((1, -1), repeat=n))


print("1 the example with numbers (leans of the first, of the second, match of 2 and 3, match of 3 and 2)")
R = kron(leaning(1, 0, 0), leaning(0, 0, 0)); U = half_trade(2, 0, 1)
for k in range(5):
    print("   after", k, "steps:", [round(tr(mul(R, kron(a, b))).real, 9) + 0.0 for a, b in ((P[1], I2), (I2, P[1]), (P[2], P[3]), (P[3], P[2]))])
    R = do(U, R)


def leans_and_matches(R): return [[tr(mul(R, kron(P.get(a, I2), P.get(b, I2)))).real for b in range(4)] for a in range(4)]   # 0 stands for: not listened to


def rule(t):
    """what a step makes of the leans t[k][0], t[0][k] and of the matches t[a][b], said without matrices"""
    s = [r[:] for r in t]
    for k, a, b in ((1, 2, 3), (2, 3, 1), (3, 1, 2)):
        D, X = t[k][0] - t[0][k], t[a][b] - t[b][a]; lean, match = t[k][0] + t[0][k], t[a][b] + t[b][a]
        s[k][0], s[0][k] = (lean - X) / 2, (lean + X) / 2                    # -X stands in the place of D
        s[a][b], s[b][a] = (match + D) / 2, (match - D) / 2                  # and D in the place of X
    return s


worst = 0.0
for _ in range(300):
    V = [[complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(4)] for _ in range(4)]; R = mul(V, dag(V)); R = times(1 / tr(R).real, R)
    worst = max(worst, max(abs(x - y) for ra, rb in zip(rule(leans_and_matches(R)), leans_and_matches(do(U, R))) for x, y in zip(ra, rb)))
print("   the rule behind it, tried on 300 ways of two quantum bits: greatest miss below 1e-12:", worst < 1e-12)


# ---------- 2. coins with a secret: the faces, and a sign between each two that no look at a coin shows
def secret_step(st, i, j):
    faces, signs = list(st[0]), set(st[1]); k = frozenset((i, j))
    if k in signs: signs.remove(k); faces[i], faces[j] = faces[j], faces[i]
    else: signs.add(k)
    return tuple(faces), frozenset(signs)


bad = seen = 0
for n in (2, 3, 4, 5):
    twos = [frozenset(c) for c in product(range(n), repeat=2) if c[0] < c[1]]
    for f in product((0, 1), repeat=n):
        for _ in range(40):
            st = (f, frozenset(k for k in twos if random.random() < .5)); i, j = random.sample(range(n), 2)  # signs from earlier meetings
            u = secret_step(st, i, j); v = secret_step(u, i, j); seen += 1; rest = [k for k in range(n) if k not in (i, j)]
            if v[0][i] != f[j] or v[0][j] != f[i] or v[1] != st[1]: bad += 1                                 # two steps are the trade
            if u[0][i] + u[0][j] != f[i] + f[j] or any(u[0][k] != f[k] for k in rest): bad += 1              # gain is loss, the others left alone
print("2 coins with a secret: tried", seen, "| misses", bad)

# ---------- 3. places for one electron each, its spin fixed: a sum of sets of taken places, each with a complex number
N = 5


def hop(i, j, s):
    """an electron goes from place j to place i; the sign counts the taken places before"""
    if not s >> j & 1: return None
    g = (-1) ** bin(s & ((1 << j) - 1)).count("1"); t = s & ~(1 << j)
    return None if t >> i & 1 else (g * (-1) ** bin(t & ((1 << i) - 1)).count("1"), t | 1 << i)


def half_hop(psi, i, j):
    out = {}
    for s, c in psi.items():
        a, b = s >> i & 1, s >> j & 1
        if a + b == 0: out[s] = out.get(s, 0) + c
        elif a + b == 2: out[s] = out.get(s, 0) + 1j * c
        else:
            g, t = hop(j, i, s) if a else hop(i, j, s)
            out[s] = out.get(s, 0) + (1 + 1j) / 2 * c; out[t] = out.get(t, 0) + (1 - 1j) / 2 * g * c
    return {s: c for s, c in out.items() if abs(c) > 1e-14}


def chances(mix):
    r = [0.0] * (1 << N)
    for w, psi in mix:
        for s, c in psi.items(): r[s] += w * abs(c) ** 2
    return r


def apart(ps):
    """each place by itself, the place k taken with the chance ps[k]"""
    out = []
    for s in range(1 << N):
        w = 1.0
        for k in range(N): w *= ps[k] if s >> k & 1 else 1 - ps[k]
        if w: out.append((w, {s: 1.0}))
    return out


def step_mix(mix, i, j): return [(w, half_hop(p, i, j)) for w, p in mix]


def asked(mix, k, a):
    out = [(w, {s: c for s, c in p.items() if (s >> k & 1) == a}) for w, p in mix]; m = sum(chances(out))
    return [(w / m, p) for w, p in out if p] if m > 1e-9 else mix


def taken(r, k): return sum(x for s, x in enumerate(r) if s >> k & 1)


worst = 0.0; low = 1.0; seen = 0
for _ in range(400):
    mix = apart([random.choice((0, 1, random.random())) for _ in range(N)])
    for _ in range(random.randrange(8)):
        a, b = random.sample(range(N), 2); mix = step_mix(mix, a, b)
        if random.random() < .2: mix = asked(mix, random.randrange(N), random.randrange(2))
    i, j = random.sample(range(N), 2); m1 = step_mix(mix, i, j); r0, r1, r2 = chances(mix), chances(m1), chances(step_mix(m1, i, j))
    traded = lambda s: s & ~(1 << i) & ~(1 << j) | (s >> i & 1) << j | (s >> j & 1) << i
    others = lambda r, t: sum(x for s, x in enumerate(r) if s & ~(1 << i) & ~(1 << j) == t)
    worst = max(worst, max(abs(r2[traded(s)] - r0[s]) for s in range(1 << N)), abs(taken(r1, i) + taken(r1, j) - taken(r0, i) - taken(r0, j)),
                max(abs(others(r1, t) - others(r0, t)) for t in range(1 << N)))
    low = min(low, min(r1), min(r2)); seen += 1
print("3 places for one electron each: tried", seen, "| greatest miss below 1e-12:", worst < 1e-12, "| no chance below nought:", low >= 0)
mix = [(1.0, {1: 1.0})]; line = []
for k in range(5): r = chances(mix); line.append(tuple(round(x, 3) + 0.0 for x in (taken(r, 0), taken(r, 1), r[3]))); mix = step_mix(mix, 0, 1)
print("   one taken, one free; after 0 to 4 steps (first taken, second taken, both):", line)


# ---------- 4. coins with odds: a way of n coins is a dict from rows of 0/1 (1 = yes) to chances
NEAR = 1e-12


def on_their_own(p, q): return p * q, p * (1 - q), (1 - p) * q, (1 - p) * (1 - q)


def pair_step(w):
    """w: the chances (yy, yn, ny, nn) of two coins. A step that goes by no fixed sums."""
    yy, yn, ny, nn = w; p, q = yy + yn, yy + ny; tie = yy - p * q; m = (p + q) / 2; half = math.sqrt(abs(tie))
    if abs(tie) < NEAR:                                       # each on its own: what a fair toss between two other cases would leave
        a, b = (on_their_own(p, p), on_their_own(q, q)) if p > q else (on_their_own(p, q), on_their_own(q, p))
        return tuple((x + y) / 2 for x, y in zip(a, b))
    if abs(p - q) < NEAR and half <= min(m, 1 - m) + NEAR:    # tied so: read p and q off the tie, and leave the coins with q and p
        return on_their_own(m - half, m + half) if tie > 0 else on_their_own(m + half, m - half)
    return w                                                  # tied in any other manner: leave them


def step_coins(t, i, j):
    n = len(next(iter(t))); out = {}
    for rest in product((0, 1), repeat=n - 2):                # go by what the others answer
        def row(a, b):
            r = list(rest); lo, hi = sorted((i, j)); r.insert(lo, a if lo == i else b); r.insert(hi, b if hi == j else a); return tuple(r)
        w = [t[row(a, b)] for a, b in ((1, 1), (1, 0), (0, 1), (0, 0))]; s = sum(w)
        v = pair_step(tuple(x / s for x in w)) if s > NEAR else (.25,) * 4
        for (a, b), x in zip(((1, 1), (1, 0), (0, 1), (0, 0)), v): out[row(a, b)] = x * s
    return out


def beside(a, b): return {x + y: a[x] * b[y] for x in a for y in b}
def coin(p): return {(1,): float(p), (0,): 1 - float(p)}
def shows(t, i): return sum(x for r, x in t.items() if r[i])


def without(t, i, j):
    o = {}
    for r, x in t.items(): k = tuple(v for m, v in enumerate(r) if m not in (i, j)); o[k] = o.get(k, 0) + x
    return o


def hear(t, i, v):
    c = sum(x for r, x in t.items() if r[i] == v)
    return None if c < 1e-6 else {r[:i] + r[i + 1:]: x / c for r, x in t.items() if r[i] == v}


bad = tried = among = 0; ways = [coin(k / 12) for k in range(13)]
for _ in range(400):
    t = random.choice(ways); n = 1
    for _ in range(random.randint(1, 9)):
        what = random.random()
        if what < .35 and n < 5: t = beside(t, random.choice(ways)); n += 1
        elif what < .7 and n > 1:
            i, j = random.sample(range(n), 2); u = step_coins(t, i, j); a, b = without(t, i, j), without(u, i, j); t = u; among += 1
            if max(abs(a[k] - b[k]) for k in a) > 1e-9: bad += 1                            # the others are left alone
        elif what < .8 and n > 1:
            u = hear(t, random.randrange(n), random.randint(0, 1))
            if u: t = u; n -= 1
        elif what < .9:
            o = step_coins(t, 0, 1) if n > 1 else random.choice(ways); lam = random.randint(1, 5) / 6
            t = {r: lam * t[r] + (1 - lam) * o[r] for r in t}
        if min(t.values()) < -NEAR or abs(sum(t.values()) - 1) > 1e-9: bad += 1
    if n == 1 and len(ways) < 60: ways.append(t)
for a in ways:
    for b in ways:
        w = beside(a, b); s1 = step_coins(w, 0, 1); s2 = step_coins(s1, 0, 1); tried += 1
        if min(s1.values()) < -NEAR or abs(shows(s1, 0) + shows(s1, 1) - shows(w, 0) - shows(w, 1)) > 1e-9: bad += 1
        if abs(shows(s2, 0) - shows(w, 1)) + abs(shows(s2, 1) - shows(w, 0)) > 1e-5: bad += 1   # (a root is taken, so less exact)
print("4 coins with odds, a step by no fixed sums: ways of one coin", len(ways), "| steps among others", among, "| pairs tried", tried, "| misses", bad)
yy, nn = beside(coin(1), coin(1)), beside(coin(0), coin(0)); word = lambda t: {" ".join("yes" if x else "no" for x in r): round(v, 9) for r, v in t.items() if v > 1e-9}
print("   the price: a fair toss between both yes and both no. Who saw it, after a step:", word(step_coins(yy, 0, 1)), "or", word(step_coins(nn, 0, 1)),
      "| who did not:", word(step_coins({r: (yy[r] + nn[r]) / 2 for r in yy}, 0, 1)))

# ---------- 5. four faces: circles of four on the pairs of unlike faces
nxt = {(a, a): (a, a) for a in range(1, 5)}
for (a, b), (x, y) in (((1, 2), (3, 4)), ((1, 3), (2, 4)), ((1, 4), (2, 3))):
    ring = [(a, b), (x, y), (b, a), (y, x)]
    for k in range(4): nxt[ring[k]] = ring[(k + 1) % 4]
ok = len(nxt) == 16 and len(set(nxt.values())) == 16 and all(nxt[nxt[p]] == (p[1], p[0]) for p in nxt); sh = [0] * 5
for a, b in product((1, 2), repeat=2): sh[nxt[(a, b)][0]] += F(1, 4)
print("5 four faces: a step moves the 16 pairs one to one, and two steps trade:", ok, "| pairs whose sum is not kept:", sum(sorted(nxt[p]) != sorted(p) for p in nxt))
print("   two alike (each 1 or 2 at even odds): the first shows the faces 1 to 4 after a step with the chances", [str(v) for v in sh[1:]])

print("6 without the first demand: two that surely say yes, yes, yes and yes, yes, no; least chance after one step of the quantum bit:",
      least(do(U, kron(leaning(1, 1, 1), leaning(1, 1, -1))), 2)[0])

W = times(.25, add(kron(I2, I2), *[kron(P[k], P[k]) for k in (1, 2, 3)]))    # always the same answer to the same question
print("7 the pair that always agrees: least chance by itself", least(W, 2)[0], "| a step of the two changes nothing:",
      max(abs(a - b) for ra, rb in zip(W, do(U, W)) for a, b in zip(ra, rb)) < 1e-12)
R3 = do(half_trade(3, 0, 2), kron(W, leaning(1, 0, 0))); one = least(R3, 3)[0]; two = least(do(half_trade(3, 0, 1), R3), 3)
print("   with a third that says yes to 1: after the step with the third", one, "| and then with the second", two[0], "for the questions", two[1], "and the answers", words(two[2]))

# ---------- 8. four questions: tables in the products of e0 (even odds) and e1 to e4 (leanings), as in A.7
J = {}
for a, b in (((0, 1), (2, 3)), ((0, 2), (3, 4)), ((0, 3), (1, 4)), ((0, 4), (1, 2)), ((1, 3), (2, 4))): J[a] = (b, 1); J[b] = (a, -1)


def four_step(t, i, j):
    out = {}
    def put(k, x, y, v):
        q = list(k); q[i], q[j] = x, y; q = tuple(q); out[q] = out.get(q, 0) + v
    for k, v in t.items():
        a, b = k[i], k[j]
        if a == b: put(k, a, b, v); continue
        put(k, a, b, v / 2); put(k, b, a, v / 2)
        (c, d), g = J[min(a, b), max(a, b)]; g = g if a < b else -g
        put(k, c, d, g * v / 2); put(k, d, c, -g * v / 2)
    return {k: v for k, v in out.items() if v}


def four_least(t, n):
    return min((sum(v * (-1) ** sum(1 for i, x in enumerate(k) if x and not ans[i]) for k, v in t.items() if all(x in (0, qs[i]) for i, x in enumerate(k))) / 2 ** n, qs, ans)
               for qs in product((1, 2, 3, 4), repeat=n) for ans in product((1, 0), repeat=n))


def side(t, i): return {k[i]: v for k, v in t.items() if k[1 - i] == 0}        # what the one at i shows


def added(x, y): return {k: v for k in range(5) if (v := x.get(k, 0) + y.get(k, 0))}


fine = True
for a, b in product(range(5), repeat=2):                                      # it is enough to try the 25 products, for steps go by fixed sums
    t0 = {(a, b): F(1)}; t1 = four_step(t0, 0, 1); fine &= four_step(t1, 0, 1) == {(b, a): F(1)}
    fine &= added(side(t1, 0), side(t1, 1)) == added(side(t0, 0), side(t0, 1))
print("8 four questions: two steps are the trade, and what the one gains the other loses:", fine)
t = {k: F(1) for k in product((0, 1), (0, 2), (0, 3))}                       # three things, sure of a yes to 1, to 2 and to 3
w0 = four_least(t, 3)[0]; t = four_step(t, 0, 1); w1 = four_least(t, 3)[0]; t = four_step(t, 0, 2); w2 = four_least(t, 3)
print("   three that are sure of a yes to 1, to 2 and to 3: least chance at the beginning", w0, "| after a step of the first with the second", w1, "| and then with the third", w2[0], "for the questions", w2[1], "and the answers", words(w2[2]))

# ---------- 9. half a hop (the square root of iSWAP) for quantum bits that are at even odds on the questions 1 and 2
hop2 = [[1, 0, 0, 0], [0, 2 ** -.5, 1j * 2 ** -.5, 0], [0, 1j * 2 ** -.5, 2 ** -.5, 0], [0, 0, 0, 1]]


def each_shows(R): return [[tr(mul(R, kron(P[k], I2))).real for k in (1, 2, 3)], [tr(mul(R, kron(I2, P[k]))).real for k in (1, 2, 3)]]


def misses(x, y):
    """by how much the second and the third demand are missed for two quantum bits that lean by x and by y"""
    one = each_shows(do(hop2, kron(leaning(*x), leaning(*y)))); two = each_shows(do(hop2, do(hop2, kron(leaning(*x), leaning(*y)))))
    return max(max(abs(u - v) for u, v in zip(two[0] + two[1], tuple(y) + tuple(x))), max(abs(u + v - a - b) for u, v, a, b in zip(*one, x, y)))


worst = max(misses((0, 0, random.uniform(-1, 1)), (0, 0, random.uniform(-1, 1))) for _ in range(300))
R = do(hop2, kron(leaning(0, 0, 1), leaning(0, 0, 0))); A = kron(I2, times(.5, add(I2, P[1]))); c = tr(mul(R, A)).real; left = [round(tr(mul(R, mul(A, kron(P[k], I2)))).real / c, 9) + 0.0 for k in (1, 2, 3)]
print("9 half a hop, for quantum bits that lean on question 3 alone: misses of the two demands below 1e-12:", worst < 1e-12)
print("   one sure of 3 and one at even odds take a step, and the second says yes to question 1: the first is left with the leans", left, "| with such a one the demands are missed by", round(max(misses(left, (0, 0, x / 4)) for x in range(-4, 5)), 3))
