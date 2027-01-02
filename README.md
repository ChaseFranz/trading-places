# Trading places in two equal steps

New to the subject? [Read the one-page guide](guide/README.md) or [try the four-step example](https://chasefranz.com/projects/trading-places/guide/#trade-demo).

> **Any two things can trade places in two equal steps, whatever else there is, and in each step what the one gains the other loses.**

**Status.** No person has checked this yet, and it has not been peer reviewed. The text, the definitions and the proofs were written by Claude, an AI system made by Anthropic, in work directed by Chase Franz. Codex, an AI system made by OpenAI, mended six places in the text. The proof assistant [Lean](https://lean-lang.org) has checked the proofs of the theorems. If you find a mistake, please open an issue.

Take two things of one kind and let them trade places. Can the trade be done in two equal steps, so that in each step what the one gains the other loses? By a *thing* we mean whatever answers yes or no, by chance, to each of finitely many questions, and what is gained and lost is the chance of a yes. Two coins cannot do it. Quantum things can. This repository holds a paper and a computer-checked proof that **nothing else can, within a frame that is told below.** In which ways any number of the things can be together comes out as well, and so do the complex numbers of each thing by itself. (The words *two equal steps* put in a square root of minus one, but only between two things.)

What comes out is known: the ways in which quantum things with finitely many levels can be, alone and in groups, and the step, which is a gate of quantum computing. That they come out of these demands we did not find in print. The paper says which works are near.

**In the words of the field.** Take systems of one type with finitely many fiducial two-outcome measurements, and let joint states be tables of joint outcome probabilities, so that tomographic locality is put in. Let *T* be a linear map on the tables of two systems. Begin with any states of any numbers of systems, and close them under parallel composition, under *T* on any two systems, under mixing, and under conditioning on an outcome of a fiducial measurement of one system, which is then discarded. Suppose that all tables that are reached, for any number of systems, are non-signalling tables of probabilities. Suppose that for all reached states *x* and *y* of one system the marginals of *T*²(*x* ⊗ *y*) are *y* and *x*, and the two marginals of *T*(*x* ⊗ *y*) add up to *x* + *y*. And let more than one state of one system be reached. Then there is an *N* ≥ 2 such that for each *n* the closure of the reached states of *n* systems is the set of all density operators on (ℂ<sup>N</sup>)<sup>⊗n</sup>, seen through an informationally complete list of effects that is the same for all *n*. On the tables of Hermitian operators *T* is conjugation by (1 − i*S*)/√2, where *S* is the swap. The converse holds, and each *N* occurs. Nothing is assumed of reversible transformations of single systems, of continuity in time, of pure states, of subspaces, or of which joint states there are besides products.

## What is here

| | |
| --- | --- |
| [guide/](guide/) | the short explanation and optional reading notes for the website, written by Codex |
| [paper/trading-places.md](paper/trading-places.md) | the paper. The same as a page for a browser: [trading-places.html](paper/trading-places.html) (download it and open it) |
| [lean/TradingPlaces/Statement.lean](lean/TradingPlaces/Statement.lean) | every definition and the exact claims, 419 lines with many comments, and no proof. Whoever trusts Lean and its library Mathlib has to read this one file. |
| [lean/TradingPlaces/Main.lean](lean/TradingPlaces/Main.lean) | the theorems, each proved in the words of `Statement.lean` |
| [lean/TradingPlaces/Proof](lean/TradingPlaces/Proof) | the proofs behind them: 208 files with 56,435 lines |
| [tools/examples.py](tools/examples.py) | a small program that works out the examples of the paper |
| [stamps](stamps/README.md) | time stamps from two outside services. With them anybody can check that these files were there by the time they name, and whether one of them has been changed since. |

## Check it yourself

You need [Lean](https://lean-lang.org/install/) and about 12 GB of disk space, Lean counted in. Its installer `elan` fetches the right version of Lean by itself.

```
cd lean
lake exe cache get
lake build
lake env lean TradingPlaces/Main.lean
```

The first command after `cd` fetches Mathlib ready built. The second checks all proofs of this repository. On a fast desktop computer that took less than five minutes. It prints some fifty remarks on style, and none of them is an error. The third goes over the main file once more and names the axioms on which each theorem rests. They should be `propext`, `Classical.choice` and `Quot.sound`, the three usual ones, and no others. If `sorryAx` stood among them, a proof would be missing. After each change GitHub's own machines build it all, too, and look at the axioms: the result stands on the page *Actions* of this repository.

The examples need only Python 3 (on Linux and Mac the command is often `python3`). Go back to the top folder first:

```
cd ..
python tools/examples.py
```

## What is put in besides the sentence

One sentence is not one assumption. A thing has to be able to be in more than one way, and by how all this is written, more is put in:

1. each question has two answers (one with more can be cut into such: *is it the first?*, *is it the second?*, and so on);
2. a finite list of questions tells all about one thing;
3. the answers of single things, taken together, tell all about a group;
4. a step goes by fixed sums, the same for any two things, whatever the others are asked and whatever they answer, and the others are left alone;
5. of each group that comes about there are as many as one likes, and one of them tells nothing of another;
6. all things are of one kind, and they have numbers: one can always say which is the one and which the other;
7. each thing is asked once and is then gone, and a hand from outside settles which two take a step, which one is asked, and what;
8. what one has learned about a thing belongs to its way. So the way that a toss or an answer leaves is a way like any other, however unlikely the answer was.

[Section 3 of the paper](paper/trading-places.md) says more about them. The third item is the weightiest: without it even coins can do it, if they may have a secret that no look at a coin shows.

## The five parts of the proof files

| part | files | what it is for |
| --- | --- | --- |
| 1 | `HalfATrade*` | the words for one thing and for two, and that quantum things meet the demands |
| 2 | `JustQuantum*` | one thing is a quantum thing, and a step is half the trade |
| 3 | `Things*` | two of the things, taken as one |
| 4 | `AnyNumber*` | any number of things: just the quantum ways come about, and all of them |
| 5 | `FourDemands*`, `ThreeDemands*` | from the sentence to the parts before; that no part of it can go; groups, names, numbers of things |

The files were written one after the other. On the way the list of demands got shorter, and the sentence got its last part. So many of them quote an earlier sentence and speak of longer lists of demands, and their comments use short names for claims on the way, such as *claim O* or *joint 3*. The files with `Words` or `Joint` in their names say what these claims are, and those with `Settled` where they are proved. (In part 3 the claims K and L are proved in `ThingsOfThingsCanBe.lean`. J and M have no proof here, and no theorem of the paper needs them.) Some comments name files and notes that are not here, since no theorem of the paper rests on them. And where one says that words were *saved before any proof was begun*, it cannot be checked here, for this repository begins with the finished files. What is claimed in the end stands in `Statement.lean`.

## Cite, reuse, write to us

The text is under [CC BY 4.0](LICENSE-TEXT.md): share it and change it as you like, and name where it is from. The proofs and programs are under [Apache 2.0](LICENSE), as is Mathlib. How to cite it is in [CITATION.cff](CITATION.cff). Questions and mistakes: please open an issue.
