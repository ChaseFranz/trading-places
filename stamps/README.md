# Time stamps

These stamps show that the files of this repository were there at a certain time *at the latest*. New commits can get one, too, a little after they are made, from two outside services. The newest commit stands in no list yet. The lists say which commits have a stamp.

## The words

- A **commit** is one save in git, with all files as they stood then.
- A **fingerprint** (SHA-256) is a number of 64 signs worked out from a file. Change one letter in the file and the number is another one. Nobody knows a way to make a second file with the same number. So if a file is changed later, everybody can see that it is not the one that was stamped.
- A **block** is one entry in the public chain of Bitcoin. Whoever wanted to change an old one would have to do the work of all blocks since then again.

## What is here

One folder for each stamp, named after the time at which it was made (UTC, by the clock of the machine; what counts is the time of the services). In it:

| file | what it is |
|---|---|
| `commits.csv` | one line for each commit that stood in no earlier list: git's name for it, the date written in it, the fingerprint of all files as they stood then, and that of the commit itself |
| `statement.txt` | where each branch stood, the fingerprint of the list, and that of the statement before this one. This is the file that is stamped. |
| `statement.txt.ots` | the proof of [OpenTimestamps](https://opentimestamps.org/). Right after sending it holds only a promise. Some hours later it can be completed, and then it leads to a block of Bitcoin. |
| `statement.txt.first.ots` | the proof as it was before it was completed |
| `bitcoin-block-N.txt` | the 80 bytes at the head of that block, with its number and its name |
| `freetsa.tsq`, `freetsa.tsr` | the question to [FreeTSA](https://www.freetsa.org/index_en.php) and its signed answer, with the time to the second |

## What a stamp shows, and what it does not

It shows that the statement was there at the time of the stamp at the latest, and with it each commit in its list, with all its files.

- **OpenTimestamps.** Once the proof is completed, no single service has to be trusted: whoever has the files here and the chain of Bitcoin can work it out. The time of a block can be off by some two hours.
- **FreeTSA** gives the time to the second. Here one has to trust that it gave the true time and kept its key safe. It is a free service, gives no guarantee, and has not been audited.

It does not show that a commit was there earlier: the dates in the commits are only what git was told. It does not show who wrote it, that it is right, or that this was the only version.

## How to check it

With the tool in this repository, and without the net. It needs Python, git and OpenSSL (not LibreSSL, which a Mac has under the same name):

    python -I -B -X utf8 tools/timestamp.py check GIT REPO REPO/stamps OPENSSL

GIT and OPENSSL are the two programs with their full paths, and REPO is the folder of this repository. The tool works out all lists again, compares them, looks at all stamps, holds the files that lie in the folder against the last commit with a stamp, and says what is wrong and what is still open.

Take the tool from the original repository, not from a copy that is to be checked, and use it on a clone of your own. In a folder that somebody sends you with its `.git` inside, git can have been set up to do odd things.

What the tool cannot see:

- That the last folder is missing: then the commits in it stand in no list, and the tool says how many do.
- Whether a block with the name in `bitcoin-block-N.txt` stands in the chain of Bitcoin. Any public list of its blocks shows that. Number and name have to belong together there, and the date there has to be the one that the tool shows.
- What lies in `.lake` and `__pycache__`, where Lean and Python keep what they build, and further files in the folders of the stamps.

Without the tool:

1. **The list is the one in the statement.** The SHA-256 of `commits.csv` stands in `statement.txt`, and there is just one line for it.
2. **OpenTimestamps.** Its program checks a completed proof with `ots verify statement.txt.ots`. It needs a Bitcoin node on the same machine. [Their page](https://opentimestamps.org/) checks a proof without one, but then it asks other services for the block.
3. **FreeTSA.** With OpenSSL:

       openssl ts -reply -in freetsa.tsr -token_out -out token.der
       openssl pkcs7 -inform DER -in token.der -print_certs -out certs.pem
       openssl ts -verify -data statement.txt -in freetsa.tsr -CAfile certs.pem

   This says whether the signature fits the certificates that came with the answer. Whose they are has to be seen by their fingerprints: put each certificate of `certs.pem` into a file of its own, and `openssl x509 -in FILE -noout -fingerprint -sha256` shows it. FreeTSA gives them on [this page](https://www.freetsa.org/freetsa.html), section 9. On 28 December 2026 they were `32e841a95cc1164101ffde41298ef2fc75c1c4372ef095e88a6bbd47dfb191fc` for the certificate that signs and `a6379e7cecc05faa3cbf076013d745e327bbbaa38c0b9af22469d4701d18aabc` for the one behind it. The tool compares with these two. There must be just these two. A forger can send them along beside others, and the third command then says *OK* all the same. If there are others, put only these two into a file `freetsa.pem` and run the third command with `-CAfile freetsa.pem`: it has to say *Verification: OK*.

   The time stands in the signed part: `openssl ts -reply -in token.der -token_in -text` shows it after *Time stamp*. Do not read it from the whole answer. The head of an answer is signed by nobody, and a forger can write there what looks like a time.
4. **A commit is the one in the list.** The fingerprint of the commit itself is the SHA-256 of what `git cat-file commit NAME` gives. That of all files goes from the inside out. For each folder write one line for each thing in it, in git's order: `100644` for a file or `40000` for a folder, a blank, its name, a blank, its fingerprint, a line end. The fingerprint of a file is the SHA-256 of its content, that of a folder the SHA-256 of its lines. The top folder's is that of all files.

The files in these folders have to stay as they are, byte for byte.

`tools/timestamp.py` was written by Claude (AI). AI checkers have tried several times to fool it, and what they found has been mended. That does not show that nothing is left. No person has checked it.
