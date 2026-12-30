# Trading places in two equal steps

*Draft of 30 December 2026 (UTC). No person has checked it yet, and it has not been peer reviewed. The text, the definitions and the proofs were written by Claude, an AI system made by Anthropic, in work directed by Chase Franz. Codex, an AI system made by OpenAI, mended six places in the text. The proof assistant Lean has checked the proofs of the theorems.*

> **Any two things can trade places in two equal steps, whatever else there is, and in each step what the one gains the other loses.**

## Abstract

Take two things of one kind and let them trade places. Can the trade be done in two equal steps, so that in each step what the one gains the other loses? Two coins cannot do it. Quantum things can. We show that nothing else can, within a frame that is told below.

By a thing we mean whatever answers yes or no, by chance, to each of finitely many questions. The sentence above is demanded of a kind of things, and it is read as three demands. Whatever comes about, and however many things there are, all answers still come by chance (they may be sure): no chance falls below nought, and none hangs on what the others are asked. Take two things, each on its own: after two steps each shows what the other showed before. And for each question, the two chances of a yes add up to as much after a step as before.

It follows, if a thing can be in more than one way, that there is a whole number *N*, two or more, such that *n* of the things can be together in just the ways in which *n* quantum things with *N* levels can be together, as near as one likes, and this for each *n*. The step is the one that quantum computing calls the square root of the swap. Each *N* occurs, and none of the three demands can be left out. The words *two equal steps* put in a square root of minus one, but only between two things: a step done twice turns what sets them apart into its opposite. Out come the complex numbers of each thing by itself, the squares in the rule for chances, and the ways in which quantum things can be together.

More is put in than the three demands, and section 3 lists it. Without any one of three items, other things can do it, too: the answers of single things, taken together, tell all about a group; each new chance is a sum of the old ones with fixed numbers; and there are always more things to be had. The first is the weightiest. It shuts out even a case that nature has, places for electrons.

Lean has checked the theorems, and Appendix A gives a proof that a person can read. What comes out is known, and that is what one hopes for. That it comes out of these demands we did not find in print. The sentence says what things can do. Why they should be able to do it, it does not say.

**In the words of the field.** Take systems of one type with finitely many fiducial two-outcome measurements, and let joint states be tables of joint outcome probabilities, so that tomographic locality is put in. Let *T* be a linear map on the tables of two systems. Begin with any states of any numbers of systems, and close them under parallel composition, under *T* on any two systems, under mixing, and under conditioning on an outcome of a fiducial measurement of one system, which is then discarded. Suppose that all tables that are reached, for any number of systems, are non-signalling tables of probabilities. Suppose that for all reached states *x* and *y* of one system the marginals of *T*²(*x* ⊗ *y*) are *y* and *x*, and the two marginals of *T*(*x* ⊗ *y*) add up to *x* + *y*. And let more than one state of one system be reached. Then there is an *N* ≥ 2 such that for each *n* the closure of the reached states of *n* systems is the set of all density operators on (ℂ<sup>N</sup>)<sup>⊗n</sup>, seen through an informationally complete list of effects that is the same for all *n*. On the tables of Hermitian operators *T* is conjugation by (1 − i*S*)/√2, where *S* is the swap. The converse holds, and each *N* occurs. Nothing is assumed of reversible transformations of single systems, of continuity in time, of pure states, of subspaces, or of which joint states there are besides products.

## 1. The question

Two coins lie next to each other. The left one shows heads and the right one tails. Let them trade places. Now the left one shows tails and the right one heads. Can this be done in two steps, and in two equal ones? Equal means that one and the same rule says what each of the two steps makes of what it finds.

*Slide each coin half of the distance*, one would say. But then there is more to tell in between than heads or tails. A coin can also be on the move.

**Say that this can be seen.** Then each thing has four faces: heads, tails, heads on the move, tails on the move. The first step sets both coins going, and the second lets them arrive. So it can be done, and there is even one rule that does it for any two of the four faces (section 4). But look at the first step. Both things now show a face that neither showed before. They have gained something that nobody lost, and the second step takes it away again. That is more than half of a trade. So we demand that ***in each step what the one gains the other loses*.**

**Say that it cannot be seen.** Then the two coins have a secret that no look at a coin shows. We come back to this in section 3. For now: how a thing answers is all there is to tell of it.

So read, two coins cannot do it. If both show the same, a step leaves them as they are. Two cases are left, heads and tails or tails and heads, and a step would have to lead from the one to something from which the same step leads to the other. There is nothing there for it to lead to. Throwing dice in between does not help either, for a step that sees only the faces cannot sort out again what chance has mixed.

What would be needed? Look at how the two differ. After the trade this difference has turned into its opposite. So the question is what lies half way between a difference and its opposite. It can't be *no difference*, for then the second step could not know in which direction to go on. It has to be a difference of another kind.

Quantum things have such a difference, and they can be traded so. The step is well known. In quantum computing it is called the *square root of the swap*: one lets the spins of two electrons act on each other for half as long as a trade takes [1]. Here we turn the question round. **What can a thing be like, if any two of its kind can do this, whatever else there is?** The answer is that it is a quantum thing. There is one for each number of levels from two on (that is how many of its ways, at most, can be told apart for sure), and within the frame of the next two sections nothing else can do it.

Since the 1930s [2], and with new zeal since 2001, people have looked for simple sentences from which quantum theory follows [3, 4, 5, 6]. Most of the lists that were found say something of what can be done to one thing by itself, for instance that it can be turned from any one of its sharpest states into any other, or they say how several things can be together. Here nothing of the first kind is demanded, and of the second only this: the answers of single things, taken together, tell all there is to tell of a group; none of them hangs on what the others are asked; and whatever comes about can be had beside whatever else comes about, the one telling nothing of the other. One begins with whatever there is, lets any two take a step, again and again, and demands that no chance ever falls below nought.

## 2. Things, ways and steps

**A thing** can be asked questions, and to each it says yes or no, by chance. There is a finite list of its questions, and how likely a yes is to each question on it tells all there is to tell about one thing. This we call the *way* in which the thing is. In the books it is called a state. To a programmer, a way is a function from questions to numbers from 0 to 1.

**Several things** are all of one kind: they can be asked the same questions. Ask each of *n* things one question. A *way of n things* says how likely each row of answers is, for each row of questions. Again this is all there is to tell. So nothing is hidden in a group that would not show if its things were asked one by one and their answers were written down in one row. (This frame is common in the field [3, 7].)

**Side by side.** Two groups are *side by side* if the answers of the one tell nothing of the other. Then the chance of a row of answers of both is the product of the two chances. Two things that are side by side are *each on its own*. If the answers of the one do tell something of the other, the two are *tied*.

**A step** is something that is done to two things. It says how likely each pair of their answers is afterwards, from how likely each pair was before. It does this by sums with fixed numbers: each new chance is a sum of the old ones, each times a number that is settled once and for all. (Some of these numbers may be below nought.) So a step goes along with tosses: if a coin decides between two beginnings, it decides at the same odds between the two outcomes. If there are more things, the others stand by and do nothing. Whatever they are asked and whatever they answer, the two do what two things do, by the same sums.

**The trade** of two things does this: what could be told of the first can now be told of the second, and the other way round.

**What one of them shows.** After a step one can still look at each of the two by itself: ask the one, and pay no heed to the other. How likely it says yes to each question is what it *shows*.

**What can come about.** At the beginning some groups of things are there, of any sizes and in any ways whatever. It may be that there are only single things, or pairs, or larger groups, and only a few ways for each. We say nothing of what they are. Then this can happen, in any order and as often as one likes:

- two groups are put side by side, also two in the same way;
- any two things of a group take a step;
- a toss, with any odds, decides between two ways of a group that can come about;
- one of a group is asked, answers and is gone. The others are left in the way that this answer tells of them.

## 3. The three demands

The sentence has three parts, and each of them is a demand.

1. ***Can*, and *whatever else there is*.** What leads to answers that do not come by chance cannot be done. So whatever comes about, all answers come by chance: no row of answers has a chance below nought, the chances of all rows of answers to a row of questions add up to one, and how likely the answers of some things are does not hang on what the others are asked. (An answer may be sure.)
2. ***Trade places in two equal steps*.** Take two things, each on its own, however they came to be as they are. After two steps each of them shows what the other showed before.
3. ***In each step what the one gains the other loses*.** Take two things, each on its own. For each question, the two chances of a yes add up to as much after a step as before. (So the second of two steps keeps the sum, too: by the second demand the two show after it what they showed at the beginning, only traded.)

And there has to be something to tell: a thing can be in more than one way.

The second demand and the third look at each of the two by itself. They say nothing of a tie that a step may leave between the two, and nothing of things that are tied to others. That is on purpose. Theorem 4 says that the sentence then holds at its word, for any two among others.

### What is put in besides

By how all this is written, more is put in than these three:

1. each question has two answers (one with more can be cut into such: *is it the first?*, *is it the second?*, and so on);
2. a finite list of questions tells all about one thing;
3. the answers of single things, taken together, tell all about a group;
4. a step goes by fixed sums, the same for any two things, whatever the others are asked and whatever they answer, and the others are left alone;
5. of each group that comes about there are as many as one likes, and one of them tells nothing of another;
6. all things are of one kind, and they have numbers: one can always say which is the one and which the other;
7. each thing is asked once and is then gone, and a hand from outside settles which two take a step, which one is asked, and what;
8. what one has learned about a thing belongs to its way. So the way that a toss or an answer leaves is a way like any other, however unlikely the answer was.

(That no answer hangs on what the others are asked stands in the first demand. It is more than *no chance below nought* says.)

**Three of these we know to keep other things out:** without any one of them, things that are no quantum things can do it, too.

*What the answers do not show is not there.* This is the third item, and it is the weightiest. Without it coins can do it. In the two examples that follow, the way of a group is more than its answers show. The fixed sums of a step then take in all of it, also what does not show. Give any two coins a secret, a sign between the two that no look at a coin shows. The first step sets the sign and does nothing else. The second step finds the sign, trades the coins, and wipes it. (If the sign is there from an earlier meeting, the first step trades and the second sets it again.) Each coin then shows just what it should. All three demands are met by what the coins show, for any number of coins.

Nature has such a case. Think of places for one electron each, with its spin fixed. A place can be asked only whether it is taken, so by itself it is like a coin. Half a hop between two places, done twice, trades what they show, in each step what the one gains the other loses, and all answers come by chance, for any number of places. Begin with the first place taken and the second free. After one step and after three all answers of the two have the same chances, and yet the next step does different things. (That the answers of single places do not tell all is known [8].)

We shut this out by what we mean by a group: how its single things answer, taken together, is all there is to tell of it. This is no matter of course. In quantum theory with real numbers in the place of the complex ones it is false as well: there two quantum bits need nine numbers, and the answers of single ones settle eight.

*A step goes by fixed sums.* So it goes along with tosses, and it makes no difference whether the others are asked before the step or after it. That is what one usually means by leaving the others alone. But it is put in, and without it coins with odds can do it. Let two coins on their own say yes with the chances *p* and *q*. If *p* is larger, let a step be a fair toss: after it both have the chance *p*, or both have *q*. If *q* is larger, let it be a fair toss, too: they keep *p* and *q*, or they trade them. (If the two are the same, nothing happens.) Nobody sees how the toss falls. So each now says yes with the chance (*p* + *q*)/2, and *p* and *q* can be read off what the two show and how they are tied. The next step does so, and leaves the coins with *q* and *p*. (Two coins that are tied in any other manner it leaves as they are, and if there are more coins, it goes by what the others answer.) All three demands are met as they are written down. But no fixed sums do this, and it has a price. Let a fair toss decide whether both coins say yes or both say no. Whoever saw the toss knows that a step leaves the two alike. Whoever did not see it is told that now they surely differ. If both are to be right, the fixed sums follow.

*There are always more to be had.* With a fixed number of things in all, others can do it, too (Theorem 6).

*What an answer leaves is a way like any other.* This last item of the list counts as well. For the first demand it adds nothing: a step does the same whatever the others answer, so all asking can be put off to the end. But the second demand and the third are asked of what an answer leaves, too. If they were not, another step than half the trade would do as well: half a hop (the square root of iSWAP), for quantum bits that at the beginning are at even odds on all questions but one.

Without the second item, the finite list, quantum things with endlessly many levels could do it as well, if the sums of a step may be endless, too. Whether still others could, we do not know.

**Two more points sit in the sentence itself.**

*The square root of minus one.* Where a trade turns something into its opposite, one step done twice does the same. So the words *two equal steps* put in something that is minus one if it is done twice. (Nett says the same of waves [9].) We put it in between *two* things. By itself this fixes little: things with four questions can have such a step, too, and they are no quantum things (Theorem 6). What shuts them out is that no chance may fall below nought, however many things there are. That the square root of minus one belongs to each thing by itself, that chances are squares, how many questions it takes, and how any number of things can be together, all this comes out.

*An endless demand.* *Whatever else there is* speaks of any number of things and any number of steps. Nobody can try all this out, and Theorem 6 says that no fixed number would do. It is demanded as one demands that a law hold, and not as something that somebody has found out.

**What is not put in.** How many questions it takes. That one thing can be turned from one way into another. That a step can be undone. (It follows soon: four steps are two trades.) That anything goes on gradually. In which ways two things or more can be together, but for side by side. That several things, taken as one, are a thing again. Vectors, complex numbers, squares.

**Short is not cheap.** One sentence is not one assumption. The three demands, that there is something to tell, and the eight items above make a dozen, and some of them could be cut finer. The sentence is short because one thought carries its three parts, and not because little is put in.

## 4. What comes out

### An example with numbers

Take two quantum bits. They are the smallest quantum things, and three questions, chosen fittingly, tell all about one of them. A thing *leans* to yes on a question as far as yes is likelier than no: 1 if yes is sure, −1 if no is sure, 0 at even odds. The *match* of two questions is the chance that the first thing, asked the one, and the second, asked the other, say the same, less the chance that they do not. Let the first thing be sure to say yes to question 1, and let the second be at even odds on everything.

| steps | the first leans on 1 | the second leans on 1 | match of 2 and 3 | match of 3 and 2 |
| --- | --- | --- | --- | --- |
| 0 | 1 | 0 | 0 | 0 |
| 1 | 1/2 | 1/2 | 1/2 | −1/2 |
| 2 | 0 | 1 | 0 | 0 |
| 3 | 1/2 | 1/2 | −1/2 | 1/2 |
| 4 | 1 | 0 | 0 | 0 |

What the one has lost in the first step the other has gained. Now nothing sets the two apart, as long as one looks at each by itself. But ask the first thing question 2 and the second thing question 3, and they agree three times in four. Ask the first 3 and the second 2, and they agree only one time in four. That is the difference of another kind. After the third step it is there again, turned about. So the second step and the fourth know in which direction to go on.

The rule behind the numbers is short. Call *D* the lean of the first on question 1 less that of the second, and *X* the match of 2 and 3 less that of 3 and 2. A step puts *D* in the place of *X*, and −*X* in the place of *D*. The sums of the same two leans and of the same two matches stay as they are, and so does the match of each question with itself. The same goes with 1, 2 and 3 moved round. That is all that a step does to two quantum bits.

### The theorems

**What a quantum thing is.** A *quantum thing with N levels* is told by a density matrix: a square matrix *R* with *N* rows of complex numbers, Hermitian, with trace 1 and with no eigenvalue below nought. A yes-or-no question to it is a Hermitian matrix *E* such that neither *E* nor 1 − *E* has an eigenvalue below nought, and a yes has the chance Tr(*RE*). If *n* such things are together, *R* has *N*<sup>n</sup> rows, and the chance that they say yes to *E*<sub>1</sub>, …, *E*<sub>n</sub> is Tr(*R*(*E*<sub>1</sub> ⊗ … ⊗ *E*<sub>n</sub>)). A list of questions *tells all* if every matrix is a sum of its matrices and the matrix 1, each times a number. For this there have to be *N*² − 1 questions at least: 3, 8, 15, 24 and so on. With two levels one speaks of a *quantum bit*. *Half the trade* makes *URU*\* out of *R*, with *U* = (1 − i*S*)/√2, where *S* is the matrix that trades the two things. Done twice, it is the trade.

**Theorem 1 (just the quantum things).** Let the three demands be met, and let a thing be in more than one way. Then there is a number *N*, two or more, and each question to the things stands for one to quantum things with *N* levels. The list of these questions tells all, a step is half the trade, and for each *n* the following holds. What can come about for *n* of the things comes as near as one likes to each way in which *n* of these quantum things can be together, and to no other.

How one tells of a group is put in: by the answers of its single things, taken together. In which ways a group can be is not put in, but for side by side. That comes out. The theorem speaks of *n* = 1 as well. Whatever there is at the beginning, by steps with others, by their answers and by tosses one thing can be brought as near as one likes to each way of a quantum thing, also to those that are no toss between others. (It need not be sure of any answer, for the list may hold only questions that nothing answers for sure.)

**Theorem 2 (each of them).** The converse holds as well. Take quantum things with *N* levels, *N* from two on, and a list of questions that tells all. Let a step be half the trade, let any groups of them be there at the beginning, in any ways in which such things can be together, and let a thing be in more than one way. Then the three demands are met. And for each *N* from two on there are such things that can be together in all these ways.

**Theorem 3 (none can go).** Whichever of the three demands is left out, there are things with three questions, as many as a quantum bit needs, that answer by chance at the beginning, meet the two other demands, can be in more than one way, and are no quantum things: whatever number of levels and whatever list that tells all one tries, some way in which one thing is there at the beginning is no way of the quantum thing.

Without the first demand, take a thing that may answer its three questions with any chances at all, and the step of the quantum bit. One step can already bring a chance below nought. Without the second, take the same things and a step that does nothing. Without the third, take the things with four faces from section 1. Number the faces from 1 to 4. A step makes 3 and 4 out of 1 and 2, and 2 and 1 out of 3 and 4. The other pairs of unlike faces go round likewise, always four in a circle, and two equal faces stay as they are. Ask for three of the faces. A step leads each pair of faces to one pair of faces, so no chance falls below nought, for any number of such things.

**What *whatever else there is* does.** Two quantum bits can be together in such a way that they never give the same answer to the same question, whichever of three questions it is, and tell nothing of each other if the questions differ. Could two also always give the same answer, whichever of the three it is, and tell nothing of each other if the questions differ? Looked at each by itself, such two show nothing odd, and a step of the two leaves them as they are. But put a third quantum bit beside them that surely says yes to question 1. Let the first of the pair take a step with the third, and then with the second. Now some row of answers has the chance −1/4. So there is no such pair. What rules it out is what it does with a third. (That such a pair comes to grief beside a third quantum bit was seen by Dakić and Brukner [4].)

### How the sentence can be read

**Theorem 4 (at its word).** Let the three demands be met, and let a thing be in more than one way. Take any two things in any group that can come about, however they are tied to each other and to the rest. Two steps are their trade. In a step what the one gains the other loses, whatever the others are asked and answer. And if their trade leaves the whole as it is, so does a step.

So it is enough to demand it of two that are each on their own. A step also keeps a count. Ask all things of a group the same question: how many of them say yes, on average, is the same after a step as before. (All this is said of the one step. Two quantum things can do much else to each other that keeps no such sum.)

**Theorem 5 (nothing to trade, nothing happens).** Let the first two demands be met. Then the third says the same as this: *a step leaves two that are alike as they are*. That is, take two things in the same way, each on its own. After a step each of them shows what it showed before.

The one form speaks of something that is kept. The other says only that nothing happens where there is nothing to trade. In this form two are *alike* if they have the same odds and each is on its own. Two things with four faces can be alike without having the same face: let each have 1 or 2 at even odds, and let nobody look. After a step each of them has 3 or 4 as often as 1 or 2. And in the example with numbers the two show the same after the first step. But they are tied, and the second step goes on. A third form is the last sentence of Theorem 4: *where the trade changes nothing, neither does a step*. It is right for any two in any group, if *nothing* is meant of the whole, ties and odds counted in.

### How much of *whatever else there is* it takes

**Theorem 6 (no fixed number is enough).** For each number *m* there are things with four questions, only single ones at the beginning, that meet the second demand and the third, can be in more than one way, and answer by chance as long as no more than *m* of them are used in all. (Those that have been asked and are gone count, too.) They are no quantum things.

These things all stay near even odds, and the larger *m* is, the nearer. If enough of them are used, some chance falls below nought. So such things give themselves away only among many. (If they could be sure of an answer, three would be enough. A.7 has an example with numbers.)

**Theorem 7 (groups of two are enough).** Let there be only single things at the beginning, and at least one question. Let the things meet in groups of at most two, take steps and be asked, and let tosses decide. Any two single things that come about so may be put side by side, each with its own history. While one is made ready, others may have to wait. There is no limit to how many may wait, nor to how many are used in all. Let no question be told by the other questions (for each there are two ways of one thing that come about so and differ in this question alone). If all answers come by chance in such groups, and if the second demand and the third are met for the single things that come about so, then all three demands are met, for groups of any size.

### More steps, larger things, and names

**Theorem 8 (any even number of steps).** Let 2*k* equal steps do what the second demand asks of two, let the first demand and the third be met, and let a thing be in more than one way. Then the outcome is that of Theorem 1, with *k* steps in the place of one: *k* steps are half the trade.

So nothing hangs on the number two, as long as the number is even. With three steps coins could do it. Take the whole trade as the step, for three trades are a trade. (For waves it is the same: even will do, odd will not [9].)

**Theorem 9 (things of things are things).** Let the three demands be met, and let a thing be in more than one way. Take *n* of the things as one, *n* one or more, and let any number of such groups be there in all ways that can come about, tied to each other or not. A question to such a group names some of its things and a question for each of these, and the answer is yes if each of them says yes to its own. The groups are again things of one kind that meet the three demands and can be in more than one way, with a step of their own.

Nothing in the sentence says how big a thing is. By Theorem 9 nothing needs to. Draw the line around one of them or around five: the sentence holds each time. The step of the groups is half the trade of whole groups. For groups of two it can't be made out of half trades of the four things among themselves, not even nearly, also if tosses decide. With further things beside them it can, as near as one likes, if these give the answers that are wanted.

**Theorem 10 (yes and no are only names).** Let the three demands be met, let a thing be in more than one way, and let one demand be added: whatever can come about for one thing, the same with yes and no changed over can come about as well, or something as near to it as one likes. Then *N* is two. The thing is a quantum bit.

## 5. How it goes

This section tells the thoughts. The proof is in Appendix A.

**What shows as a trade is a trade.** The second demand says only what each of the two shows after two steps. The first thing shows *y*, which is what the second showed. Could the two be tied even so? Then some answer of the second, a yes say, would leave the first in another way *y*′, in which some answer is likelier than in *y*. Take the *y* for which this rise is the greatest, while the first thing always begins in the same way *x*. As long as nobody listens to the second, *y* is a toss between *y*′ and what a no leaves. The rise for a toss is the average of the two rises, and neither is above the greatest. So for *y*′ the rise is as great again. Now begin with *y*′, and so on without end. But nothing gets likelier than sure. So the answers of the second tell nothing of the first. The two are each on its own, and two steps are the trade in full.

**Where there is nothing to trade, nothing shows.** Three steps can be read as a trade and then a step, or as a step and then a trade. So it is all one whether one trades before a step or after it. Now take two things in the same way. After a step they still show the same as each other, and by the third demand what they show adds up to what they showed before. So each of them shows what it showed.

**Only what sets two things apart can move.** Let the first of two things be in the way *x* and the second in the way *y*, each on its own. Write *xy* for this way of the two, and *yx* for the same after a trade. Then *xy* is made of two parts. The *still part* is half of *xy* + *yx*: a trade leaves it as it is. The *turning part* is half of *xy* − *yx*: a trade turns it into its opposite. In the still part a step changes nothing that the one or the other shows by itself. For take two alike, each in the way that a fair toss between *x* and *y* leaves. As with (*x* + *y*)² in school, this pair is made of *xx*, *yy* and *xy* + *yx*. Nothing shows for it, nor for *xx* and *yy*, so nothing shows for *xy* + *yx*. (In the end it turns out that a step changes nothing there at all.) What a step does to what sets the two apart, it does in the turning part.

**A quarter turn.** Two steps are the trade. So on the turning part two steps give the opposite. Call *J* what one step does there. Then *J* done twice is minus one. No number does that: whatever number one multiplies by, twice the same never gives minus one. With one single difference there is no such step. That is the case of the coin. The differences have to go in pairs, and *J* gives each pair a quarter turn, like the hand of a clock that goes from twelve to three. Once more, and it points to six, the opposite of where it began. In the books the quarter turn is called i.

![A dial with four places: the first leans to yes on 1; questions 2 and 3 match; the second leans to yes on 1; questions 3 and 2 match. Each step is a quarter turn.](trading-places-dial.svg)

Let there be *d* questions, none of which follows from the others. Then two things can differ in *d* leans and in *d*(*d* − 1)/2 matches (that of 2 and 3, say, less that of 3 and 2). These differences can go in pairs only if their number is even. That leaves 3, 4, 7, 8, 11, 12 and so on for *d*. So one question and two are out by a mere count. The rest takes more.

**What comes about is closed in itself.** Gather all that can come about. If one of two things has answered, what is left of the other is in this collection, too. That is put in, as the last item of the list in section 3. So the few ways that one began with grow into a whole set of ways for one thing, for two, and for any number, and in none of them is a chance below nought.

**The thing itself gets a quarter turn.** Now let two of the things take a step, and ask the second. What is left of the first comes about, so none of its chances is below nought. This says a lot. What *J* adds to a chance can have either sign, and only the still part can make up for it. Of the still part one knows what each of the two shows, so one knows how much it can give at most. Where it gives nothing, *J* must add nothing. Take a way *x* of one thing that is no toss between others. It lies on the rim of all ways, and by what has been said *J* can push it only along the rim. From this it follows, with some geometry (A.4), that the quarter turn of the pair becomes a quarter turn of the directions in which there are more such ways near *x*. So these directions go in pairs as well, and each pair makes one complex number. Say that there are *m* of them. Then the ways of this kind near *x* are told by *m* complex numbers *z*<sub>1</sub>, …, *z*<sub>m</sub>. Take a question of the finest kind: it is no toss between other questions, just one way surely says yes to it, and *x* does not surely say no. (It need not be on the list.) Leave aside one factor for the way and one for the question. Then the chance of a yes is

> |1 + *c*<sub>1</sub>*z*<sub>1</sub> + … + *c*<sub>m</sub>*z*<sub>m</sub>|².

That is the rule for chances of a quantum thing with *m* + 1 levels. If none of its questions follows from the others, it has (*m* + 1)² − 1 of them: 3, 8, 15 and so on. So 4, 7, 11 and 12 are out, too. **The complex numbers come from the quarter turn, and the squares come with them.** A small change of the way tilts a chance, and it also bends it. The quarter turn settles how much it bends: just so much that the chance is the square of what stays and the square of what has turned, added up. Together these are the square of the size of one complex number.

**Nothing else is left.** Now it is known what one thing is, and that the turning part goes as in half the trade. Could a step do something more in the still part, some tie that neither of the two shows by itself? Take two that are alike, and turn one of them a little away from the other. Such a tie would add something to some chance and take the same from another one, and this grows as the square of the turn. But the questions can be so chosen that half the trade gives both of these chances only the fourth power of the turn. So for a small turn the one that loses would fall below nought. So a step is half the trade and nothing more.

**Any number of things.** One thing is known, and the step. What can be done with them? Let a thing take half a trade with a fresh thing, and then half a trade undone with another. (Three more steps undo a step.) All three together have made a turn, by an angle whose cosine is 1/4. No number of such turns ever comes back to the start. So by doing it again and again one comes as near as one likes to every angle, the smallest ones too. After a small turn the two fresh things are asked. What is left of the first has changed a little. How, depends on the two and on what they said. Many such small changes one after the other add up to something simple: in the matrix of the one thing a multiple of one row is added to another, and the same with the columns. This can be done to each thing by itself, whatever it is together with. A step then carries it over to two things at once, and from two it goes on to any number. In the end every matrix *W* can be put before the matrix *R* of a group and its mirror image *W*\* behind it, as near as one likes and up to a factor. With fresh things, steps, answers and tosses, one can start from any one way of *n* things and come as near as one likes to every other. And nothing else can come about: if a matrix had an eigenvalue below nought, it could be turned until the chance of some answer is below nought.

## 6. What it does not say

- **Why things should be able to do this.** That the answers of single things tell all about a group is put in, that a trade can be done by halves, and what a step keeps. The sentence says what is possible.
- **Nothing on which other questions can be asked,** to one thing or to several at once. What comes out is in which ways things can be, and one step. A further question that goes along with tosses and keeps all chances between nought and one is a question of quantum theory. But it is not said that each of those can be asked.
- **Nothing on the price.** *As near as one likes* may take very many things and steps, and answers that hardly ever come. We have not counted them.
- **Nothing on what section 3 shuts out:** things with endlessly many levels, things of different kinds, things that cannot be told apart, things like places for electrons, of which the answers of single ones do not tell all, and what becomes of a thing that has answered.
- **Nothing on what else can happen to things,** nor on time. There is one step, and it is not said when or how often anybody takes it. So this is a workshop, with a hand from outside and more things to be had without end. It is not yet a world.
- **Nothing on a margin.** All is demanded exactly. What is left if it holds only nearly we have not worked out.
- **Nothing on the space around us.** The three questions of a quantum bit are no directions in space.
- **The demands were looked for.** We tried several sets of demands until one left just the quantum things. That this one does so is no test of it. And since nothing else is left, the demands taken together say as much as the rules that come out. What is gained is that one thought carries them.
- **It is not claimed that our world is built like this.** That the outcome agrees with what is known of our world proves nothing, for the demands were looked for until it did.

## 7. What is known, and what is not

**What comes out is known:** the ways in which quantum things with finitely many levels can be, alone and in groups, and the step. That two spins which touch act on each other as by a trade goes back to Heisenberg and Dirac [10, 11]. The square root of the swap has been a proposed gate for quantum computers since 1998 [1]. And that quantum theory follows from demands on chances has been shown in many ways [3, 4, 5, 6, 12, 13, 14].

**The nearest works,** for one thing and for the step, are two of 2026. Giannelli and Chiribella ask of things in general that two alike ones, each on its own, are left as they are, the two together, at every time of a motion that goes on evenly [15]. They ask besides that every change of a single thing that can be undone comes about in many short meetings with further things that are all alike, and with four more principles they derive complex quantum theory. How several things go together is given there and not derived. Katerinochkin asks less [16]: not that every change comes about, but that the motion does something to a single thing at once, for one way of the other at least. (Without this, things with seven questions can do it as well.) In that work, too, the joining of two things is given, and the single things come from the list of Jordan, von Neumann and Wigner [17], on which quantum theory with real numbers and with quaternions stands beside the usual one. Only the usual one is left, and the motion of the two is the *partial swap*, which is our step for a part of the trade that may be of any size. Here the single things come from no list, and one step stands in the place of a motion. But we take for granted that the answers of the parts tell all about a pair, and neither of the two works does.

**The same two demands, for waves.** Nett asks of *packets* that can be added, as waves can: two equal steps exchange the packets at two places, two equal packets are left as they are, and a step goes along with the adding [9]. Out of this come a square root of minus one and the square as the only weight that adds up over the places and never grows. How a weight becomes a chance takes a demand of its own there. Here nothing can be added, and from the start there are only the chances of answers. This preprint, of 26 November 2026 in the version that has these two demands, was found on 29 December, after the first version of this paper was finished. An AI reader read its first theorem with the proof and searched the rest, more than 500 pages, for words only.

**Each of the three demands has forerunners.** Inside quantum theory it is known that of all steps which can be undone only the partial swap keeps the sum of what the two show [18, 19, 20]. Hardy asks that ways of one thing can be traded in two steps, neither of which does nothing [12], and the law of our step, as an even motion, stands in Dakić and Brukner [21]. That what two can do to each other settles how any number can be together is shown, under other conditions, by De la Torre and others [22] and by Masanes and Müller [5]. In several preprints of 2026 any number of things with any number of levels come out, for instance in that of Nakahira, from two principles on top of a common frame [23]. Appendix B goes through these works and almost forty more, one by one.

**Not found in print** is that half a trade, in which the one gains what the other loses, is enough, if no more is put in than section 3 lists. So nothing is said of what can be done to one thing by itself, and nothing of what the doings of one or two can reach. Of how several can be together only this is said: single answers tell all, none of them hangs on what the others are asked, and things can be had side by side.

**How the search was done.** On 28 and 29 December 2026 (UTC) AI readers made about 400 searches for the steps of this work, with general words of the field only, and opened the nearest works once more. Most of the works were read in part and in their free versions, [15] and [16] from beginning to end. No proof in them was checked. Of the works from before 1975 they opened only [24], [25], [26] and [27]; what is said of the others comes from later works. The nearest work was found last. For the words *what the one gains the other loses* there was a search of its own. As a demand on things in general, made for every question, the readers did not find them. That they did not find something does not show that it is not there.

## 8. What is checked

All theorems are proved in Lean 4, a program that checks every step of a proof [28, 29]. The proofs use the three usual axioms of Lean, and nothing else is taken for granted in them. One file, `Statement.lean`, holds every definition that one needs and the exact claims, and no proof. Whoever trusts Lean and Mathlib has to read this one file. Appendix C shows the first half of it. The files lie in the folder `lean` of the repository of this paper ([github.com/ChaseFranz/trading-places](https://github.com/ChaseFranz/trading-places)), with the versions of Lean and Mathlib that they were checked with, and its front page (`README.md`) says how to run the check.

| claim | name in Lean |
| --- | --- |
| Theorem 1, just the quantum things | `just_the_quantum_things` |
| Theorem 2, each of them | `each_of_them` |
| Theorem 3, none can go | `none_can_go` |
| Theorem 4, at its word | `at_its_word` |
| what each step keeps | `kept_on_average` |
| Theorem 5, nothing to trade, nothing happens | `in_other_words` |
| Theorem 6, no fixed number is enough | `no_fixed_number_is_enough` |
| Theorem 7, groups of two are enough | `two_at_a_time_is_enough` |
| Theorem 8, any even number of steps | `any_even_number` |
| Theorem 9, things of things are things | `things_of_things` |
| Theorem 10, yes and no are only names | `only_names` |
| the step of groups of two is not made of steps of the four things among themselves | `step_of_pairs` |

(The names in Appendix B stand in other files of the same folder.)

**Not checked by Lean:** the text of this paper and of Appendix A. Then these single points. In section 3: the coins with a secret, the places for electrons, the coins whose step goes by no fixed sums, the half hop, that all asking can be put off to the end, and what is said there of endlessly many levels and of real numbers. In section 4: the example with numbers and the rule behind it, the pair that gives −1/4, the two alike with four faces, and what further things do for groups of two. In section 6: what is said of further questions. In A.7: the chances −1/2 and −5/32. And what is said in Appendix B, but where it names Lean. One small program, `examples.py`, tries the coins, the places, the half hop and the rule of the quantum bit on many cases, and works out the things with four faces, the example with numbers, and the three chances below nought.

**What was written down beforehand.** The exact words of an earlier and stronger sentence were fixed before its proof was begun: there two steps are to be the trade in full, and what a trade leaves alone a step has to leave alone. That its demands are enough was then proved. (The repository of this paper cannot show the order, for it begins with the finished files.) The weaker demands, and the words *what the one gains the other loses*, came up while the proofs were being attacked and made simpler.

**How mistakes were looked for.** AI readers that had not written the proofs attacked the words, the argument and the plain sentences. Eight of them read an earlier version. They found no gap in the argument. They did find plain sentences that said more than was proved, two claims in `Statement.lean` that were weaker than the text, and works of others that were left out. Five others read the mended text. They, too, found no gap that matters: in the proof for one thing one reason was given only by half, and a remark in A.7 left out a condition. They found conditions that the abstract did not name, an example that was told too loosely, one work of others that was told wrongly, credit that belonged to others, and two claims in `Statement.lean` that could be made stronger. Four more looked at what had changed, and at the repository as a stranger finds it. They found no gap either, but one more reason that was given only by half, on tosses at the end of A.7, and some sentences that the mending had made loose or wrong. Two more read the last changes and the finished repository, and found only slips. All this was mended. On 30 December 2026 Codex, an AI system made by OpenAI, read the paper as a referee, found nothing that breaks Theorem 1 (it did not go over every line of the proof), but found six places in the text that said more than is proved or left out a condition, and mended them. All of this was done by AI. No person has checked any of it, and we would be glad if somebody did.

## Appendix A. The proof

This is a whole proof of the theorems of section 4, written in the words of the field, for a person to check. Lean has checked the theorems. It has not checked this text, and in places its proofs go another way; the larger differences are named. What is taken from books is named, too.

### A.0 The setting

*Q* is a finite list of questions. *V* is the space of all functions *x* on *Q* × {yes, no} for which *x*(*q*,yes) + *x*(*q*,no) is the same number *u*(*x*) for all *q*. It has the dimension |*Q*| + 1. A way of one thing is an element of *V* with *u*(*x*) = 1. *V*\* is the space of all linear forms on *V*. A *table of n things* is any real function on the rows of *n* questions and *n* answers; its numbers may be below nought. *V*<sub>n</sub> = *V* ⊗ … ⊗ *V* is the space of all sums of the tables *x*<sub>1</sub>(*q*<sub>1</sub>,*a*<sub>1</sub>)⋯*x*<sub>n</sub>(*q*<sub>n</sub>,*a*<sub>n</sub>) with all *x*<sub>i</sub> in *V*. These are just the tables in which what one is asked does nothing to the answers of the others: there the sum over the answer at each one place does not hang on the question at this place, and by the remark on slices in A.1 (a), with *V* in the place of *V*′, this is enough. *S* is the trade of the two places of *V*<sub>2</sub>. A step is a linear map *T* of tables of two, and *T*<sub>ij</sub> is *T* at the places *i* and *j* of a table of *n*, the others left alone. *A*<sub>n</sub> is the set of all tables of *n* things that can come about. So the *A*<sub>n</sub> hold what is there at the beginning, and they are closed under products, under all *T*<sub>ij</sub>, under tosses, and under hearing one of the things (one fixes a question and an answer at one place, and divides by the chance of this answer if it is not nought).

For a linear form *e* on *V*, *e* ⊗ *u* is what *e* says of the first of two things by itself, and *u* ⊗ *e* what it says of the second. The three demands say:

- (1) all tables in all *A*<sub>n</sub> are chances: they lie in *V*<sub>n</sub>, are not below nought, and *u* ⊗ … ⊗ *u* is 1 on them;
- (2) (*e* ⊗ *u*)*T T*(*x* ⊗ *y*) = *e*(*y*) and (*u* ⊗ *e*)*T T*(*x* ⊗ *y*) = *e*(*x*) for *x*, *y* in *A*<sub>1</sub>;
- (3) (*e* ⊗ *u* + *u* ⊗ *e*)*T*(*x* ⊗ *y*) = *e*(*x*) + *e*(*y*) for *x*, *y* in *A*<sub>1</sub>.

They are asked for the forms *e* that say how likely some answer to some question is. These span all linear forms on *V*, so they hold for all *e*. And *A*<sub>1</sub> has two elements at least.

### A.1 From the demands to cones

Let *V*′ be the span of *A*<sub>1</sub> in *V*. Two different ways of one thing are linearly independent, for *u* is 1 on both. So *V*′ has two dimensions at least.

(a) *A*<sub>n</sub> *lies in the n-fold product of V*′. Fix a place, and fix what all others are asked and answer. What is left at this place we call a *slice* along it. For a table in *A*<sub>n</sub> it is a multiple of an element of *A*<sub>1</sub>: hear the others one after the other. (If the chance of these answers is nought, the slice is nought, for nothing is below nought and the sums do not hang on the question.) And a table all of whose slices along each place lie in *V*′ lies in the product. For let *P* be a linear map of all functions on *Q* × {yes, no} onto *V*′ that leaves each element of *V*′ as it is. *P* at any one place leaves such a table as it is. So *P* ⊗ … ⊗ *P* does, and what this map gives lies in the product.

(b) *T* takes *V*′ ⊗ *V*′ into itself, for this space is spanned by the *x* ⊗ *y* with *x*, *y* in *A*<sub>1</sub>, and *T*(*x* ⊗ *y*) is in *A*<sub>2</sub>. The demands (2) and (3) are linear in *x* and in *y*. So for each table *w* in *V*′ ⊗ *V*′

> (2′)  (*e* ⊗ *u*)*T T w* = (*u* ⊗ *e*)*w* and (*u* ⊗ *e*)*T T w* = (*e* ⊗ *u*)*w*,

> (3′)  (*e* ⊗ *u* + *u* ⊗ *e*)*T w* = (*e* ⊗ *u* + *u* ⊗ *e*)*w*.

(c) Write *V* for *V*′ from here on. Let *C*<sub>n</sub> be the closure of the set of all multiples, from nought on, of elements of *A*<sub>n</sub>. It is a closed convex cone (tosses). *C* = *C*<sub>1</sub> has inner points, for *A*<sub>1</sub> spans *V*. It is pointed, for if *z* and −*z* are in *C*, all *z*(*q*,·) are nought. So *C* is a *proper* cone. For each question *q* and each answer the chance of this answer is a linear form on *V* that is not below nought on *C*. Let *F* be the set of these forms. It spans *V*\*, for an element of *V* at which all of them are nought is nought. The sum of the two forms for one question is *u*, so with *f* also *u* − *f* is in *F*. On *C* the form *u* is nought at 0 only. Let Δ be the set of all *x* in *C* with *u*(*x*) = 1. It is the closure of *A*<sub>1</sub>: if *t*<sub>k</sub>*x*<sub>k</sub> goes to *x* with *x*<sub>k</sub> in *A*<sub>1</sub>, then *t*<sub>k</sub> = *u*(*t*<sub>k</sub>*x*<sub>k</sub>) goes to 1. (In the same manner the closure of *A*<sub>n</sub> is the part of *C*<sub>n</sub> on which *u* ⊗ … ⊗ *u* is 1.) Δ is compact and convex, and it spans *V*. The dual cone *C*\* is the set of all linear forms that are not below nought on *C*. **An element of *C*\* we call a *rule*.** So the forms in *F* and *u* are rules. Then:

- (C1) *x* in *C*<sub>n</sub> and *y* in *C* give *x* ⊗ *y* in *C*<sub>n+1</sub>;
- (C2) *w* in *C*<sub>n+1</sub> and *f* in *F* give *f*<sub>i</sub>(*w*) in *C*<sub>n</sub>, where *f*<sub>i</sub> is *f* at the place *i*, 1 at the others;
- (C3) *T*<sub>ij</sub> takes *C*<sub>n</sub> into *C*<sub>n</sub>.

In particular (*e* ⊗ *f*)*T*(*x* ⊗ *y*) ≥ 0 for all *x*, *y* in *C*, all *f* in *F* and all rules *e*.

### A.2 Two steps are the trade

**Lemma 0.** *T T* = *S* on *V* ⊗ *V*.

Let *x* be in Δ and *f* in *F*, and let *c* = *f*(*x*). For *y* in *V* let *Ly* = (1 ⊗ *f*)*T T*(*x* ⊗ *y*). This is what is left of the first if after two steps the second gives the answer *f*. *L* is a linear map of *V*, by (C1) to (C3) it takes *C* into *C*, and by (2′) *u*(*Ly*) = *c* *u*(*y*). The same goes for *u* − *f*, with a map *L*′ and the number 1 − *c*. By (2′) *Ly* + *L*′*y* = (1 ⊗ *u*)*T T*(*x* ⊗ *y*) = *y*.

*We show that Ly = cy.* If *c* = 0, then *u*(*Ly*) = 0 for *y* in *C*, so *Ly* = 0. If *c* = 1, then *L*′*y* = 0 likewise. If 0 < *c* < 1, then *M* = *L*/*c* and *M*′ = *L*′/(1 − *c*) take Δ into Δ, and *y* = *c* *My* + (1 − *c*)*M*′*y*. Let *e* be any linear form, and let *g*(*y*) = *e*(*My*) − *e*(*y*) be what *e* gains. Let *G* be the greatest value of *g* on Δ, and let it be taken at *y*. Then *G* = *g*(*y*) = *c* *g*(*My*) + (1 − *c*)*g*(*M*′*y*). Neither *g*(*My*) nor *g*(*M*′*y*) is above *G*, so *g*(*My*) = *G*. So the greatest gain is taken at *My* as well, and at *MMy*, and so on, and after *k* times *e*(*M*<sup>k</sup>*y*) = *e*(*y*) + *kG*. But *e* is bounded on Δ. So *G* ≤ 0. The same holds for −*e*. So *e*(*My*) = *e*(*y*) for all *e* and all *y* in Δ, and *M* = 1.

So (1 ⊗ *f*)*T T*(*x* ⊗ *y*) = *f*(*x*)*y* = (1 ⊗ *f*)(*y* ⊗ *x*) for all *f* in *F*, and *F* spans *V*\*. So *T T*(*x* ⊗ *y*) = *y* ⊗ *x*. ∎

### A.3 Even and odd

By Lemma 0 *T S* = *T T T* = *S T*. Call a table *w* *even* if *Sw* = *w*, and *odd* if *Sw* = −*w*. So *T* takes even tables to even ones and odd tables to odd ones.

On an even table *u* ⊗ *e* and *e* ⊗ *u* say the same. If *w* is even, so is *Tw*, and (3′) says:

> (E)  (*e* ⊗ *u*)*Tw* = (*e* ⊗ *u*)*w* for each even table *w* and each *e*.

So where a trade changes nothing, a step changes nothing that one of the two shows by itself. Call *J* what *T* does on odd tables. There *T T* = *S* = −1. So *J J* = −1. Write *x*∧*y* = *x* ⊗ *y* − *y* ⊗ *x*. Then:

> (P)  |(*e* ⊗ *f*)*J*(*x*∧*y*)| ≤ *u*(*x*)*e*(*y*) for *x*, *y* in *C*, *f* in *F*, and *e* in *C*\* with *e*(*x*) = 0.

For *a* = (*e* ⊗ *f*)*T*(*x* ⊗ *y*) and *b* = (*e* ⊗ *f*)*T*(*y* ⊗ *x*) are not below nought, and the same two numbers with *u* − *f* in the place of *f* are not below nought either. So *a* + *b* ≤ (*e* ⊗ *u*)*T*(*x* ⊗ *y* + *y* ⊗ *x*). By (E) this is *e*(*x*)*u*(*y*) + *e*(*y*)*u*(*x*) = *u*(*x*)*e*(*y*). And (*e* ⊗ *f*)*J*(*x*∧*y*) = *a* − *b*. ∎

### A.4 One thing

**Theorem A.** Let *V* be a real space of finite dimension ≥ 2, *C* a proper cone in *V*, *F* a set in *C*\* that spans *V*\*, *u* in *C*\*, and *J* a linear map of the odd tables in *V* ⊗ *V* with *J J* = −1 for which (P) holds. Then for some *N* ≥ 2 there is a linear bijection of *V* onto the Hermitian *N* × *N* matrices that takes *C* onto the positive semidefinite ones, and *J* to what conjugation by *U* = (1 − i*S*)/√2 does to odd tables. Here *S* is the matrix that trades the two factors of ℂ<sup>N</sup> ⊗ ℂ<sup>N</sup>. At a matrix the star stands for the conjugate transpose, conjugation by *U* is the map *X* ↦ *UXU*\*, and *V* ⊗ *V* is read as the space of the Hermitian matrices with *N*² rows (A.6 says why it may be).

**Notation.** *n* is the dimension of *V*. (*x*∧*y*)(*e*,*f*) = *e*(*x*)*f*(*y*) − *e*(*y*)*f*(*x*). A *ray* is a point other than 0 on an extreme ray of a cone. Each point of *C*, and of *C*\*, is a finite sum of rays (Minkowski; see [30]). A *rule* is an element of *C*\*, and an *inner rule* is an inner point of *C*\*. A rule *e* ≠ 0 is *shown* (in the books: exposed) if there is a *p* in *C* at which *e* and its multiples are zero and no other rule is; one says that *p* shows *e*. Shown rules are rays of *C*\*, they span *V*\*, and they cut out *C*: what is not below zero under any shown rule is in *C* (Straszewicz [31]). *F*<sub>e</sub> is the set of all *x* in *C* with *e*(*x*) = 0. The points of a compact convex set that are farthest from some point have the whole set as their closed convex hull: else a large ball would hold them all and leave out a point of the set, and then the point of the set that is farthest from the middle of this ball would lie outside it. *J*(*x*∧*y*)(*e*,*f*) stands for (*e* ⊗ *f*)*J*(*x*∧*y*). It changes its sign if *x* and *y* are traded, and if *e* and *f* are traded. *D*(*y*,*f*) is the linear map of *V* with *e*(*D*(*y*,*f*)*x*) = *J*(*x*∧*y*)(*e*,*f*). So *D*(*y*,*f*)*x* = −*D*(*x*,*f*)*y*. Fix an inner point *ω* of *C* once and for all. In Steps 1 and 2 each ray of *C*\* is taken so that it is 1 at *ω*.

**Step 1. What one zero gives.**

**Lemma 1.** Let *x* be a ray of *C* and *e* a shown rule with *e*(*x*) = 0. Then there is a number *c* with *J*(*x*∧*y*)(*e*,*f*) = *c* *e*(*y*)*f*(*x*) for all *y* in *V* and *f* in *V*\*.

(a) Let *e* be a ray of *C*\*, *x* in *C* and *e*(*x*) = 0. For *f* in *F*, (P) says that *u*(*x*)*e* + *J*(*x*∧·)(*e*,*f*) and *u*(*x*)*e* − *J*(*x*∧·)(*e*,*f*) are rules. They add up to 2*u*(*x*)*e*, and *e* is a ray. So *J*(*x*∧*y*)(*e*,*f*) is a multiple of *e*(*y*). As *F* spans, this holds for all *f*. So with the linear map *W*<sub>e</sub> of *V* for which *f*(*W*<sub>e</sub>*x*) = *J*(*x*∧*ω*)(*e*,*f*):

> *J*(*x*∧*y*)(*e*,*f*) = *e*(*y*) *f*(*W*<sub>e</sub>*x*) for *x* in *F*<sub>e</sub>, all *y* and all *f*.

(b) Let *e* and *e*′ be rays of *C*\*, both zero at *q* in *C*. Then *e*′(*W*<sub>e</sub>*q*) = 0. For *e*(*y*)*e*′(*W*<sub>e</sub>*q*) = *J*(*q*∧*y*)(*e*,*e*′) = −*J*(*q*∧*y*)(*e*′,*e*) = −*e*′(*y*)*e*(*W*<sub>e′</sub>*q*) for all *y*. If *e* and *e*′ differ, they are independent, and both numbers are zero. If they are the same, *J*(*q*∧*y*)(*e*,*e*) = 0 says it.

(c) *If p shows e, then w = W<sub>e</sub>p lies in the span of F<sub>e</sub>.* The idea: tilt *e* a little. The tilted rule *g* is zero at a point *q* near *p*, and then *J*(*p*∧*q*)(*e*,*g*) has to be above zero seen from *p* and below zero seen from *q*. Take a scalar product, and with it read rules as points of *V*. Let *v* be the part of *w* at right angles to *F*<sub>e</sub>, and suppose that it is not zero. So *v*(*p*) = 0 and *v*(*w*) = |*v*|² > 0. For small *s* > 0 let *q* be the point of *C* that is nearest to *p* − *v* − *e*/*s*. If *q* is the point of a closed convex cone that is nearest to a point *z*, then *q* − *z* is a rule and is zero at *q* (Moreau [32]). Here *s* times *q* − *z* is *g*. So

> *g* = *e* + *s*(*v* + *q* − *p*)

is a rule and *g*(*q*) = 0. The point *p* is not nearer than *q*, and *e*(*p*) = *v*(*p*) = 0, so |*q* − *p*|² + 2*v*(*q*) + (2/*s*)*e*(*q*) ≤ 0. As *e*(*q*) ≥ 0 and *v*(*q*) = *v*(*q* − *p*), it follows that |*q* − *p*| ≤ 2|*v*|. So *e*(*q*) ≤ −*s* *v*(*q*) goes to 0 with *s*; each limit of *q* lies in *F*<sub>e</sub>, where *v* is zero; and |*q* − *p*|² ≤ −2*v*(*q*) → 0. So *q* → *p*, *g* → *e*, and (*g* − *e*)/*s* → *v*.

Write *g* = Σ *l*<sub>i</sub>*e*<sub>i</sub> with *l*<sub>i</sub> > 0 and rays *e*<sub>i</sub> of *C*\* with *e*<sub>i</sub>(*ω*) = 1. All *e*<sub>i</sub> are zero at *q*. As *q* → *p*, each limit of such *e*<sub>i</sub> is zero at *p*, so it is *e*, for *p* shows *e*. (So all of them come near to *e*, however many there are.) So *W*<sub>e<sub>i</sub></sub>*q* → *w*, for all *i* alike, and for small *s* the form *g* − *e* is above zero at *w* and at all *W*<sub>e<sub>i</sub></sub>*q*. Now look at the number *A* = *J*(*p*∧*q*)(*e*,*g*) in two ways.

- By (a), *A* = *e*(*q*)*g*(*w*). By (b), *e*(*w*) = 0, so *g*(*w*) = (*g* − *e*)(*w*) > 0. So *A* ≥ 0.
- Also *A* = *J*(*q*∧*p*)(*g*,*e*) = Σ *l*<sub>i</sub>*e*<sub>i</sub>(*p*)*e*(*W*<sub>e<sub>i</sub></sub>*q*). By (b) *g*(*W*<sub>e<sub>i</sub></sub>*q*) = 0, so *e*(*W*<sub>e<sub>i</sub></sub>*q*) = −(*g* − *e*)(*W*<sub>e<sub>i</sub></sub>*q*) < 0. So *A* ≤ 0.

So *A* = 0, all *e*<sub>i</sub>(*p*) are zero, and *g*(*p*) = 0. As *p* shows *e*, *g* is a multiple of *e*, and *g*(*w*) = 0. A contradiction. (The Lean proof goes a longer way here.)

(d) If *p* shows *e* and *z* is in *F*<sub>e</sub>, then *p* + *z* shows *e* as well. So by (c) *W*<sub>e</sub> takes the span of *F*<sub>e</sub> into itself.

(e) *For each shown rule f there is a number k with f(W<sub>e</sub>x) = k f(x) on the span of F<sub>e</sub>.* Let *r* show *f*. If *e*(*r*) = 0, then *e* is a multiple of *f*, and (b) gives *k* = 0. If not, then for *x* in *F*<sub>e</sub>: *e*(*r*)*f*(*W*<sub>e</sub>*x*) = *J*(*x*∧*r*)(*e*,*f*) = *J*(*r*∧*x*)(*f*,*e*) = *f*(*x*)*e*(*W*<sub>f</sub>*r*).

So *f*, seen on the span of *F*<sub>e</sub>, is zero or an eigenvector, and |*k*| is at most the norm *M* of *W*<sub>e</sub> there. So no shown rule is below zero at *Mx* + *W*<sub>e</sub>*x* or at *Mx* − *W*<sub>e</sub>*x*, for *x* in *F*<sub>e</sub>. So both are in *C*. They add up to 2*Mx*. If *x* is a ray, then *W*<sub>e</sub>*x* = *cx*. ∎

**Step 2. One number, and it is zero.**

**Lemma 2.** The number *c* of Lemma 1 is the same for all pairs (*x*,*e*).

(a) If (*x*,*e*) and (*y*,*f*) are such pairs, *e*(*y*) ≠ 0 and *f*(*x*) ≠ 0, then they have the same number, for *J*(*x*∧*y*)(*e*,*f*) = *J*(*y*∧*x*)(*f*,*e*).

(b) For two rays *x*, *x*′ of *C*, neither a multiple of the other, there is a shown rule that is zero at neither. Suppose not. Then each shown rule is zero at *x* or at *x*′. There are shown rules *f* with *f*(*x*) = 0 ≠ *f*(*x*′), for otherwise all would be zero at *x*′; and others the other way round. By (a) all these pairs have one and the same number *c*. So *J*(*x*∧*x*′)(*f*,*g*) is *c* *f*(*x*′)*g*(*x*) for the first kind, −*c* *f*(*x*)*g*(*x*′) for the second, and zero if *f* is zero at both. In each case it is −*c*(*x*∧*x*′)(*f*,*g*). As the shown rules span, *J*(*x*∧*x*′) = −*c* *x*∧*x*′. But a map *J* with *J J* = −1 has no real eigenvalue.

(c) Let *e* be shown, and *x*, *x*′ rays in *F*<sub>e</sub>. Take *f* from (b). A point that shows *f* is not in *F*<sub>e</sub>, for *e* is no multiple of *f*: *e*(*x*) = 0 and *f*(*x*) ≠ 0. It is a sum of rays at which *f* is zero; so at one of them, *y*, *e*(*y*) ≠ 0. By (a) both (*x*,*e*) and (*x*′,*e*) have the number of (*y*,*f*). So *c* hangs on *e* alone. For two different shown rules *e*, *f* there are, in the same way, rays *x* and *y* with *e*(*x*) = 0 ≠ *f*(*x*) and *f*(*y*) = 0 ≠ *e*(*y*), and (a) links them. ∎

Put *J*<sub>0</sub> = *J* + *c*, and *D*<sub>0</sub>(*y*,*f*) for the maps that belong to it. Then *J*<sub>0</sub>(*x*∧*y*)(*e*,*f*) = 0 for all *y*, *f* if *x* is a ray and *e* is shown and *e*(*x*) = 0. It holds even for all of *C* and *C*\*:

> (Z)  *J*<sub>0</sub>(*x*∧*y*)(*e*,*f*) = 0 for all *y* and *f*, whenever *x* is in *C*, *e* in *C*\*, and *e*(*x*) = 0.

*For all x:* each point of *F*<sub>e</sub> is a sum of rays in it. *For all e:* here a limit is needed, for a rule that is zero at *x* need not be a sum of shown rules that are zero at *x*. (If the rules with *g*(*ω*) = 1 form a running track and *x* is zero along one of its straight sides, no shown rule is zero at *x*.) Let *G* be the set of all rules *g* with *g*(*ω*) = 1 and *g*(*x*) = 0. It is compact and convex, so its points that are farthest from some point generate it. (Points are read as rules as in Step 1 (c).) If *g*<sub>0</sub> is farthest from *q*, it is the only one that is farthest from 2*q* − *g*<sub>0</sub>. So let *g*<sub>0</sub> be the only farthest point from some *q*. For small *s* > 0 let *g*<sub>s</sub> be a farthest point from *q* + *x*/(2*s*) among all rules *g* with *g*(*ω*) = 1. Put *x*<sub>s</sub> = *x* + 2*s*(*q* − *g*<sub>s</sub>) − *a ω*, with the number *a* for which *g*<sub>s</sub>(*x*<sub>s</sub>) = 0. As *g*<sub>s</sub> is farthest, *g*(*x*<sub>s</sub>) ≥ *s*|*g* − *g*<sub>s</sub>|² for all rules *g* with *g*(*ω*) = 1. So *x*<sub>s</sub> is in *C* and shows *g*<sub>s</sub>. And 0 ≤ *g*<sub>s</sub>(*x*) ≤ *s*(|*g*<sub>s</sub> − *q*|² − |*g*<sub>0</sub> − *q*|²) → 0. So each limit of *g*<sub>s</sub> is in *G* and no nearer to *q* than *g*<sub>0</sub>, so it is *g*<sub>0</sub>, and *x*<sub>s</sub> → *x*. So (Z) goes over from (*x*<sub>s</sub>,*g*<sub>s</sub>) to (*x*,*g*<sub>0</sub>).

Call a linear map *A* of *V* *tangent* if *e*(*Ax*) = 0 whenever *x* is in *C*, *e* in *C*\* and *e*(*x*) = 0. This is so just if exp(*sA*) keeps *C* for all real *s* (Schneider and Vidyasagar, Theorem 3 of [26], used for *A* and for −*A*). So tangent maps form a linear space, and with *A* and *B* also [*A*,*B*] is tangent. By (Z) all *D*<sub>0</sub>(*y*,*f*) are tangent.

**Lemma 3.** *c* = 0.

Let *f* be an inner rule, and *A* = *D*<sub>0</sub>(*y*,*f*). Then *f*(*Az*) = *J*<sub>0</sub>(*z*∧*y*)(*f*,*f*) = 0 for all *z*. So the motions exp(*sA*) keep the compact set of all *x* in *C* with *f*(*x*) = 1. This set spans, so they stay bounded, and tr *A* = 0. As the inner rules span, tr *D*<sub>0</sub>(*y*,*f*) = 0 for all *y* and *f*. With a basis *b*<sub>j</sub> and its dual basis *b*<sup>j</sup>, tr *J*<sub>0</sub> = ½ Σ<sub>j</sub> tr *D*<sub>0</sub>(*b*<sub>j</sub>,*b*<sup>j</sup>) = 0. And tr *J* = 0, as *J J* = −1 on a real space. So *c* *n*(*n* − 1)/2 = 0. ∎ (In Lean this is done otherwise, after Step 3.)

So from here on *J* = *J*<sub>0</sub>: **J J = −1, (Z) holds for J, and all D(y,f) are tangent.** All of this stays true if *C* and *C*\* change their roles. (Then *D*(*y*,*f*) acts on forms, as *h* ↦ *h*∘*D*(*y*,*f*). In Step 4 *x* and *e* trade, *K* becomes *n* ↦ *n*∘*K*, *A*<sub>t</sub> becomes *h* ↦ *h*∘*D*(*x*,*n*) for *n* in *E*′, and *G* the space of all forms that are zero on *T*<sub>x</sub>.)

**Step 3. Tangent directions.**

A point *x* of *C* is *good* if there are rules *f*<sub>0</sub> and *e*<sub>1</sub> with *f*<sub>0</sub>(*x*) > 0 and *e*<sub>1</sub>(*x*) = 0, and for each linear form *k* with *k*(*x*) = 0 a number *M*, such that *f*<sub>0</sub> + *sk* + *Ms*²*e*<sub>1</sub> is a rule for all real *s*. Let *h* be an inner rule. The points of the base {*h* = 1} of *C* that are farthest from some point *q* are good: take *f*<sub>0</sub> = *h*, *e*<sub>1</sub>(*y*) = ⟨*x* − *q*, *h*(*y*)*x* − *y*⟩ and *M* = |*k*|². For at a point *y* of the base *e*<sub>1</sub>(*y*) ≥ ½|*y* − *x*|², and with *r* = |*s*||*k*||*y* − *x*| the sum is at least 1 − *r* + ½*r*², which is above zero. So good points span *V*. If *A* is tangent, exp(*sA*) takes good points to good points.

**Lemma 4.** Let *x* be good and *A* tangent. Then *J*(*x*∧*Ax*)(*k*,*k*′) = 0 for all *k*, *k*′ that are zero at *x*.

(a) *J*(*Ax*∧*y*)(*e*,*f*) = *J*(*x*∧*y*)(*e*∘*A*,*f*) for *e* in *C*\* with *e*(*x*) = 0. (Take (Z) at exp(*sA*)*x* and *e*∘exp(−*sA*), and the derivative at *s* = 0.)

(b) For tangent *A* and *B* put *Q*(*A*,*B*) = *e*<sub>1</sub>(*ABx*). As *e*<sub>1</sub>([*A*,*B*]*x*) = 0, it is the same if *A* and *B* are traded. So it hangs only on *Ax* and *Bx*, and it is zero if one of the two is a multiple of *x*. And *Q*(*A*,*A*) > 0 if *Ax* is no multiple of *x*. For take *k* with *k*(*x*) = 0 ≠ *k*(*Ax*). At *y* = exp(*rA*)*x* the rules *f*<sub>0</sub> + *sk* + *Ms*²*e*<sub>1</sub> are not below zero for any *s*, so *k*(*y*)² ≤ 4*M* *f*<sub>0</sub>(*y*)*e*<sub>1</sub>(*y*); and with *r* → 0 it follows that *k*(*Ax*)² ≤ 2*M* *f*<sub>0</sub>(*x*)*Q*(*A*,*A*).

(c) For tangent *A*, *B*, *B*′ the number *t*(*A*;*B*,*B*′) = *J*(*x*∧*Ax*)(*e*<sub>1</sub>∘*B*,*e*<sub>1</sub>∘*B*′) changes its sign at each trade of two of the three. For *B* and *B*′ this is clear. For *A* and *B* put *k* = *e*<sub>1</sub>∘*B*′ and *E* = *D*(*x*,*k*). Then *Ex* = 0, *e*<sub>1</sub>∘*E* = 0 by (Z), and *t*(*A*;*B*,*B*′) = −*e*<sub>1</sub>(*BEAx*) = −*Q*([*B*,*E*],*A*), while *t*(*B*;*A*,*B*′) = −*e*<sub>1</sub>(*AEBx*) = *Q*(*A*,[*B*,*E*]).

(d) *The thought:* the numbers *t*<sub>ij</sub> below tell what *J*(*x*∧*Ax*) has besides a part *x*∧*a*. Do *J* once more, and by the changes of sign each of them comes back times itself. So a sum of squares has to be nought. Let *L* be the space of all *Ax* with *A* tangent; *x* is in it. For *k*′ with *k*′(*x*) = 0, *D*(*x*,*k*′)*Ax* = [*D*(*x*,*k*′),*A*]*x* is in *L*. So *J*(*x*∧*Ax*)(*k*,*k*′) = −*k*(*D*(*x*,*k*′)*Ax*) hangs only on what *k* is on *L*, and by the change of sign only on what *k*′ is on *L*. (So here it is seen why *t* in (c) hangs only on *Ax*, *Bx* and *B*′*x*.) By (b) there are tangent *A*<sub>1</sub>, …, *A*<sub>m</sub> such that the *A*<sub>i</sub>*x* with *x* are a basis of *L* and *Q*(*A*<sub>i</sub>,*A*<sub>j</sub>) is 1 for *i* = *j* and else 0; and each form on *L* that is zero at *x* is what some *e*<sub>1</sub>∘*B* is there. So with *t*<sub>ij</sub> = *t*(*A*;*A*<sub>i</sub>,*A*<sub>j</sub>) and some *a* in *V*

> *J*(*x*∧*Ax*) = *x*∧*a* + ½ Σ<sub>ij</sub> *t*<sub>ij</sub> *A*<sub>i</sub>*x*∧*A*<sub>j</sub>*x*.

Apply *J* once more and take the value at (*e*<sub>1</sub>,*e*<sub>1</sub>∘*A*). On the left stands −(*x*∧*Ax*)(*e*<sub>1</sub>,*e*<sub>1</sub>∘*A*) = 0. On the right *x*∧*a* gives nothing, by (Z). And by (a) *J*(*A*<sub>i</sub>*x*∧*A*<sub>j</sub>*x*)(*e*<sub>1</sub>,*e*<sub>1</sub>∘*A*) = *J*(*x*∧*A*<sub>j</sub>*x*)(*e*<sub>1</sub>∘*A*<sub>i</sub>,*e*<sub>1</sub>∘*A*) = *t*(*A*<sub>j</sub>;*A*<sub>i</sub>,*A*) = −*t*<sub>ij</sub>. So Σ *t*<sub>ij</sub>² = 0. ∎

**Step 4. A pair of good points.**

(Some letters get a new meaning here. *n* is now a linear form, *E* and *G* are spaces of points, *s*, *t*, *r* as subscripts of *A* are points of *E*, and in (f) *c* is a row of numbers. *T*<sub>x</sub> and *T*<sub>e</sub> are spaces and have nothing to do with the step *T*. The dimension of *V* is written dim *V*.)

Let *x* be good in *C* and *e* good in *C*\* with *e*(*x*) = 1. (There are such, for good rules span.) Put *K* = *D*(*x*,*e*). Let *T*<sub>x</sub> be the space of all *t* with *J*(*x*∧*t*)(*k*,*k*′) = 0 for all *k*, *k*′ that are zero at *x*, and *T*<sub>e</sub> the space of all linear forms *n* with *J*(*z*∧*z*′)(*e*,*n*) = 0 for all *z*, *z*′ with *e*(*z*) = *e*(*z*′) = 0. By Lemma 4 *Ax* is in *T*<sub>x</sub> and *e*∘*A* in *T*<sub>e</sub> for each tangent *A*. Let *E* be the part of *T*<sub>x</sub> on which *e* is zero, and *E*′ the part of *T*<sub>e</sub> that is zero at *x*.

(a) *Kx* = 0 and *e*∘*K* = 0, for *J*(*x*∧*x*) = 0 and *J*(*z*∧*x*)(*e*,*e*) = 0. For *t* in *T*<sub>x</sub>: *J*(*x*∧*t*) = *x*∧*Kt*. For this table is zero at all *k*, *k*′ that are zero at *x*, so it is *x*∧*a* for some *a*; put *e* in the second place, and *a* is *Kt* up to a multiple of *x*. So *K* takes *T*<sub>x</sub> into *E*, and since *J J* = −1, **K K = −1 on E.** For *n* in *T*<sub>e</sub> likewise *J*(*z*∧*z*′)(*e*,*n*) = (*z*∧*z*′)(*e*,*n*∘*K*).

(b) Each linear form on *E* comes from one and only one *n* in *E*′. For *h* in *V*\* the form *n* = *e*∘*D*(*x*,*h*) is in *E*′, and *n*(*t*) = −*J*(*x*∧*t*)(*e*,*h*) = −*h*(*Kt*) for *t* in *E*. So all forms on *E* come from *E*′, and with the roles changed all forms on *E*′ come from *E*.

(c) For *t* in *E* put *A*<sub>t</sub> = *D*(*t*,*e*), a tangent map. Then *A*<sub>t</sub>*x* = −*Kt* and *e*∘*A*<sub>t</sub> = 0. Let *G* be the space of all *z* at which all forms in *T*<sub>e</sub> are zero. For *n* in *T*<sub>e</sub>, by (a), *n*(*A*<sub>t</sub>*z*) = −*J*(*z*∧*t*)(*e*,*n*) = −*e*(*z*)*n*(*Kt*). So *A*<sub>t</sub> takes all *z* with *e*(*z*) = 0 into *G*. And *A*<sub>t</sub> is zero on *G*, for *f*(*A*<sub>t</sub>*z*) = −*J*(*z*∧*t*)(*e*,*f*) = −(*e*∘*D*(*t*,*f*))(*z*). *T*<sub>x</sub> and *G* have only 0 in common: a *z* in both has *e*(*z*) = 0, for *e* is in *T*<sub>e</sub>; so it is in *E*; all of *E*′ is zero at *z*, and by (b) all forms on *E* come from *E*′. For *s*, *t* in *E*, [*A*<sub>s</sub>,*A*<sub>t</sub>]*x* is in both. So *A*<sub>s</sub>*A*<sub>t</sub>*x* = *A*<sub>t</sub>*A*<sub>s</sub>*x*, and *A*<sub>r</sub>*A*<sub>s</sub>*A*<sub>t</sub>*x* = 0. So these points lie in *C*:

> *x*<sub>t</sub> = exp(*A*<sub>t</sub>)*x* = *x* − *Kt* + ½*A*<sub>t</sub>*A*<sub>t</sub>*x*.

(d) *The x<sub>t</sub> span V.* Let *g* be zero at all *x*<sub>t</sub>. Then *g*(*x*) = 0, *g*(*Kt*) = 0 and *g*(*A*<sub>s</sub>*A*<sub>t</sub>*x*) = 0 for all *s*, *t* in *E*. As *s* = *A*<sub>Ks</sub>*x*, this gives *J*(*s*∧*t*)(*g*,*e*) = *g*(*A*<sub>t</sub>*s*) = 0, for *s* and *t* in *E*. And *J*(*x*∧*t*)(*g*,*e*) = −*g*(*Kt*) = 0 by (a). So it holds for *s* and *t* in all of *T*<sub>x</sub>, which is *E* and the multiples of *x*. For any *y*, *J*(*x*∧*y*) is a sum of products *s*∧*t* with *s*, *t* in *T*<sub>x</sub>, since all *D*(*y*,*f*)*x* are there. So 0 = *J J*(*x*∧*y*)(*g*,*e*) = −(*x*∧*y*)(*g*,*e*) = *g*(*y*).

With the roles changed: for *n* in *E*′ and *B* = *D*(*x*,*n*) the rules *e*<sub>n</sub> = *e*∘exp(*B*) = *e* − *n*∘*K* + ½*e*∘*B*∘*B* span *V*\*.

(e) *e*<sub>n</sub>(*x*<sub>t</sub>) = (1 − ½*n*(*t*))² + (½*n*(*Kt*))². First, for tangent *A* and *k*, *k*′ zero at *x*,

> *J*(*x*∧*AAx*)(*k*,*k*′) = *k*(*Ax*)*k*′(*KAx*) − *k*(*KAx*)*k*′(*Ax*).

(Lemma 4 at the good point exp(λ*A*)*x*, with *k*∘exp(−λ*A*) and *k*′∘exp(−λ*A*); the derivative at λ = 0; and (a).) Now multiply out *e*<sub>n</sub>(*x*<sub>t</sub>). *A*<sub>t</sub>*A*<sub>t</sub>*x* is in *G*, so *e* and *n*∘*K* are zero there; *e*∘*B*∘*B* is zero on *T*<sub>x</sub>, by (c) with the roles changed. What is left is 1 − *n*(*t*) + ¼(*e*∘*B*∘*B*)(*A*<sub>t</sub>*A*<sub>t</sub>*x*), and (*e*∘*B*∘*B*)(*y*) = −(*n*∘*K*)(*D*(*x*,*n*)*y*) = *J*(*x*∧*y*)(*n*∘*K*,*n*). For *y* = *A*<sub>t</sub>*A*<sub>t</sub>*x* the formula gives *n*(*t*)² + *n*(*Kt*)².

(f) *Complex numbers.* By (a) *E* becomes a complex vector space if one reads −*K* as multiplication by i. Choose a basis, so that *t* in *E* is a row *z* of *m* complex numbers. By (b) *n* in *E*′ is a row *c* with −½*n*(*t*) = Re Σ *c*<sub>j</sub>*z*<sub>j</sub>. Then (e) says *e*<sub>n</sub>(*x*<sub>t</sub>) = |1 + Σ *c*<sub>j</sub>*z*<sub>j</sub>|². Let the matrix of a row *r* have the entries conj(*r*<sub>i</sub>) *r*<sub>j</sub>. Then this is the trace of the product of two such matrices with *N* = *m* + 1 rows, that of (1,*z*) and that of (1, conj *c*), where conj *c* holds the conjugate numbers. As *c* runs through all rows, so does conj *c*. The matrices of all (1,*z*) span the Hermitian ones. The *x*<sub>t</sub> span *V*, and the *e*<sub>n</sub> span *V*\*. So between the *x*<sub>t</sub> there are the same linear relations as between these matrices, and there is a linear bijection Φ of *V* onto the Hermitian *N* × *N* matrices with Φ(*x*<sub>t</sub>) = the matrix of (1,*z*).

(g) *The cone.* Φ(*C*) is closed and holds all these matrices and their multiples, so all of rank one, so all positive semidefinite ones. And all *e*<sub>n</sub> are not below zero on *C*, so Φ(*y*) is positive semidefinite for *y* in *C*. So Φ(*C*) is the cone of the positive semidefinite matrices. As *N*² = dim *V* ≥ 2, *N* ≥ 2. So there is such a *J* only if *V* has 4, 9, 16 and so on dimensions. (With 2 or 3 one sees it at once: then the odd part has one or three dimensions, and *J J* = −1 needs an even number.)

**Step 5. The step.**

Call the elements of the space *T*<sub>x</sub> of Step 4 the *tangent directions* at *x*, and *K*, taken up to multiples of *x*, the *quarter turn* at *x*. It is told by *J*(*x*∧*t*) = *x*∧*Kt*, so it does not hang on the rule *e* with which *K* was made. In the picture Φ the points −*Kt* are the derivatives at *s* = 0 of the matrices of (1,*sz*). So at the extreme ray of *vv*\* the tangent directions are the matrices *t* = *vw*\* + *wv*\*. What was done in Step 4 can be done at each extreme ray of the cone, and it gives a Φ′ for each. (All are good now: among the positive semidefinite matrices with trace one, those of rank one are the farthest from 1/*N*.) Φ′Φ<sup>−1</sup> takes the positive semidefinite cone onto itself, so it is *X* ↦ *MXM*\* or *X* ↦ *MX*<sup>T</sup>*M*\* (Schneider [25]). So up to multiples of *vv*\* the quarter turn there takes *w* to i*w* or to −i*w*. Which of the two is the same everywhere: *J* is one linear map, so the turn changes continuously with *v* and *w*, i*w* and −i*w* never meet, and one can go from each pair of independent *v*, *w* to each other one. At the *x* of Step 4 it is i*w*; that is what (f) says, with the matrix of a row as fixed there. So *J*(*x*∧*t*) is known for each *x* of rank one and each tangent direction *t* at *x*. Conjugation by *U* does the same: there *J*(*X*∧*Y*) = i(*X*∧*Y*)*S*, and for *X* = *vv*\*, *Y* = *vw*\* + *wv*\* this is *X*∧(*vw*′\* + *w*′*v*\*) with *w*′ = i*w*. These products span the odd part: with *x*(*s*) the matrix of *v* + *sw* and *x*′(*s*) its derivative, the terms of first order in *s* in *x*(*s*)∧*x*′(*s*) add up to 2 *vv*\*∧*ww*\*. So *J* is what conjugation by *U* does. ∎ (With the entries of the matrix of a row the other way round it would be *U*<sup>−1</sup>. So which of the two it is hangs on how one writes the matrices.)

(In Lean the last step is done by reckoning: *J*(*x*<sub>s</sub>∧*x*<sub>s+r</sub>) is written out in the points *x*<sub>t</sub> and compared with the matrices.)

*What a reader should look at first:* step 1 (c): that *q* tends to *p* and all *e*<sub>i</sub> to *e*, and the two signs of *A*; step 2 (b): that both kinds of shown rules are there; step 2, behind (Z): that *x*<sub>s</sub> shows *g*<sub>s</sub>, and that the two tend to *x* and *g*<sub>0</sub>; step 3 (c) and (d): the signs; step 4 (c): that *A*<sub>t</sub> is zero on *G*; step 4 (d) and (e): what goes over with the roles changed; step 4 (f): which matrix belongs to a row.

*What is not used:* that anything can be turned, that the cone looks the same from all its rays, that it is its own dual, that the motions form a certain group, or any list of algebras.

### A.5 The step

Now *V* is the space of the Hermitian *N* × *N* matrices, *C* the cone of the positive semidefinite ones, and on odd tables *T* is conjugation by *U*. The trade of the two places is *X* ↦ *SXS*, so a table is even just if its matrix commutes with *S*. (In this part *n* and *m* are vectors, and *D* is a new map.) Let *T*′ be conjugation by *U* on all tables. An even table commutes with *S*, so with *U*, and *T*′ leaves it as it is. Let *D* = *T* − *T*′. **We show that D = 0,** so that *T* is conjugation by *U* on all tables.

For a vector *p* let *X*<sub>p</sub> = *pp*\*, and for a vector *a* let *E*<sub>a</sub> be the rule *X* ↦ *a*\**Xa*. If *p* is not 0, *X*<sub>p</sub> is a ray of *C*: it is no sum of two elements of *C* but of multiples of itself.

(a) *D* is 0 on odd tables. So *D*(*X* ⊗ *Y*) = *D*(*Y* ⊗ *X*). By (E), (*e* ⊗ *u*)*D* = 0 for each linear form *e*.

(b) *D*(*X*<sub>p</sub> ⊗ *X*<sub>p</sub>) = 0 for each *p*. For *f* in *F* the matrix (1 ⊗ *f*)*T*(*X*<sub>p</sub> ⊗ *X*<sub>p</sub>) is in *C*, and so is the one with *u* − *f*. By (E) the two add up to *u*(*X*<sub>p</sub>)*X*<sub>p</sub>. So both are multiples of *X*<sub>p</sub>. As *F* spans *V*\*, *T*(*X*<sub>p</sub> ⊗ *X*<sub>p</sub>) = *X*<sub>p</sub> ⊗ *Z* for some *Z*. This is even, so *Z* is a multiple of *X*<sub>p</sub>, and by (E) it is *X*<sub>p</sub> itself. (That a way which is no toss is tied to nothing is old [27, 33].)

(c) *D*(*X*<sub>p</sub> ⊗ *X*<sub>q+cp</sub>) = *D*(*X*<sub>p</sub> ⊗ *X*<sub>q</sub>) for all vectors *p*, *q* and each complex number *c*. Put *p* + *tq* for *p* in (b), with *t* real. The part that goes with *t* gives, by (a), *D*(*X*<sub>p</sub> ⊗ (*pq*\* + *qp*\*)) = 0 for all *q*. And *X*<sub>q+cp</sub> = *X*<sub>q</sub> + |*c*|²*X*<sub>p</sub> + (*pq*′\* + *q*′*p*\*), where *q*′ is *q* times the conjugate number of *c*.

(d) *If a\*n = 0, then (E*<sub>a</sub> ⊗ *f)D(X*<sub>n</sub> ⊗ *X*<sub>m</sub>*) = 0 for all vectors m and all f in F.* Let *s* > 0, *p* = *n* + i*sm* and *r* = *n* + *sm*. Then

> √2 *U*(*p* ⊗ *r*) = *p* ⊗ *r* − i *r* ⊗ *p* = *n* ⊗ ((1 − i)*n* + 2*sm*) + (1 + i)*s*² *m* ⊗ *m*.

So (*E*<sub>a</sub> ⊗ 1)*T*′(*X*<sub>p</sub> ⊗ *X*<sub>r</sub>) = *s*⁴|*a*\**m*|²*X*<sub>m</sub>. And *r* = *p* + (1 − i)*sm*. So by (c), used twice, and (a), *D*(*X*<sub>p</sub> ⊗ *X*<sub>r</sub>) = 2*s*²*D*(*X*<sub>p</sub> ⊗ *X*<sub>m</sub>) = 2*s*²*D*(*X*<sub>n</sub> ⊗ *X*<sub>m</sub>). *E*<sub>a</sub> is a rule, so by the end of A.1

> 0 ≤ (*E*<sub>a</sub> ⊗ *f*)*T*(*X*<sub>p</sub> ⊗ *X*<sub>r</sub>) = *s*⁴|*a*\**m*|²*f*(*X*<sub>m</sub>) + 2*s*²(*E*<sub>a</sub> ⊗ *f*)*D*(*X*<sub>n</sub> ⊗ *X*<sub>m</sub>).

The same holds with *u* − *f*, and by (a) the last terms of the two add up to 0. So 2|(*E*<sub>a</sub> ⊗ *f*)*D*(*X*<sub>n</sub> ⊗ *X*<sub>m</sub>)| ≤ *s*²|*a*\**m*|²*u*(*X*<sub>m</sub>) for each *s* > 0, and the left side is 0. (In short: near *n* half the trade shows the rule *E*<sub>a</sub> something of the order *s*⁴ only, and *D* would show it something of the order *s*².)

(e) Let *p*, *q* and *a* be any vectors. If *a*\**q* = 0, then (*E*<sub>a</sub> ⊗ *f*)*D*(*X*<sub>p</sub> ⊗ *X*<sub>q</sub>) = 0 by (a) and (d). If not, there is a number *c* with *a*\*(*p* − *cq*) = 0. By (a) and (c) *D*(*X*<sub>p</sub> ⊗ *X*<sub>q</sub>) = *D*(*X*<sub>p−cq</sub> ⊗ *X*<sub>q</sub>), and (d) gives the same. The rules *E*<sub>a</sub> span *V*\*, so does *F*, and the *X*<sub>p</sub> span *V*. So *D* = 0. ∎

### A.6 Any number of things

*V* is the space of the Hermitian *N* × *N* matrices, *C*<sub>1</sub> the cone of the positive semidefinite ones, and *C*<sub>n</sub> a closed convex cone of Hermitian matrices with *N*<sup>n</sup> rows. (Products of *n* Hermitian matrices span all Hermitian matrices with *N*<sup>n</sup> rows: *N*² independent ones are a basis of all complex matrices as well, so their products are independent, and there are *N*<sup>2n</sup> of them, as many as there is room for. With real symmetric matrices this would fail.) (A form *f* in *F* is *X* ↦ tr(*AX*) with a matrix *A*, which we call an *answer*. The form *u* is above nought on *C* but at 0, so it is *X* ↦ tr(*PX*) with a positive definite matrix *P*. Put *X* ↦ √*P* *X* √*P* behind the bijection. *C* stays what it is, and so does *T*, for √*P* ⊗ √*P* commutes with *S*. The matrices of the answers and the *C*<sub>n</sub> from *n* = 2 on change with the bijection, and (C1) to (C3) stay true. So we may take *u* to be the trace.) With each answer *A* also 1 − *A* is one, all of them are positive semidefinite, and they span all Hermitian matrices. Let *A*<sup>+</sup> be the cone made of the answers. It has inner points, and 1 is one of them: 1 is a sum of all *A* and 1 − *A* with factors above nought, and each small change of it is made up for by small changes of these factors. By sums, (C2) holds for each *A* in *A*<sup>+</sup>.

**Theorem B.** Let *N* be two or more, let *C*<sub>1</sub> be the cone of the positive semidefinite *N* × *N* matrices, let the *C*<sub>n</sub> be closed convex cones for which (C1) to (C3) hold, and let *T* be conjugation by *U*. Then *C*<sub>n</sub> is the cone of all positive semidefinite matrices with *N*<sup>n</sup> rows, for each *n*.

*Part 1. Small turns of three.* Take three places. *S*<sub>a</sub> and *S*<sub>b</sub> trade the first with the second and with the third, and *H*<sub>a</sub>, *H*<sub>b</sub> are the half trades (*U* at these places). *H*⁴ is a number, so *H*<sup>−1</sup> is, up to a number, a product of three *H*. Put

> *R* = *H*<sub>a</sub>*H*<sub>b</sub><sup>−1</sup> and *B* = ½(*S*<sub>a</sub>*S*<sub>b</sub> − *S*<sub>b</sub>*S*<sub>a</sub>) − i(*S*<sub>a</sub> − *S*<sub>b</sub>).

*B* is anti-Hermitian. Let *Z* = *S*<sub>a</sub>*S*<sub>b</sub> + *S*<sub>b</sub>*S*<sub>a</sub>. As *S*<sub>a</sub>*S*<sub>b</sub> sends the three places round in a circle, *ZZ* = *Z* + 2. So the threefold product of ℂ<sup>N</sup> falls into a part where *Z* = 2 and a part where *Z* = −1. Multiplied out, (*S*<sub>a</sub> − *S*<sub>b</sub>)² = 2 − *Z*, *B*² = (5/4)(*Z* − 2) and *R* = ½ + ¼*Z* + ½*B*. So on the first part *B* = 0 and *R* = 1, and on the second *B*² = −15/4 and *R* = ¼ + ½*B*. So *R* = exp(*sB*) for some real *s*, and on the second part *R* has the eigenvalues e<sup>±iψ</sup> with cos ψ = 1/4. The angle ψ is no fraction of a full turn: the numbers *b*<sub>k</sub> = 2<sup>k</sup>·2 cos(*k*ψ) satisfy *b*<sub>0</sub> = 2, *b*<sub>1</sub> = 1 and *b*<sub>k+1</sub> = *b*<sub>k</sub> − 4*b*<sub>k−1</sub>, so all of them from *k* = 1 on are odd, and 2 cos(*k*ψ) is never 2. So the powers of *R* come as near as one likes to exp(*tB*) for each real *t*, and as the cones are closed, conjugation by exp(*tB*) takes *C*<sub>n</sub> into itself.

*Part 2. One small turn, and two answers.* Take *X* in *C*<sub>n</sub> and a place *i*. Put two fresh things beside it: the first in *cc*\*, with a unit vector *c*, the second in 1/*N*. Do exp(*tB*) at the place *i* and at these two. Then hear the second fresh thing with the answer 1, and the first with an *A* in *A*<sup>+</sup> for which *c*\**Ac* is not nought, and divide by *c*\**Ac*. This is a linear map *L*<sub>t</sub> that takes *C*<sub>n</sub> into itself. *L*<sub>0</sub> is the identity, and to first order in *t* the map *L*<sub>t</sub> is

> *X* ↦ *X* + *t*(*KX* + *XK*\*) with *K* = −i *cc*\**A*/(*c*\**Ac*) + i/*N*, at the place *i*.

(Two rules give this. If *S* trades two things and the second is heard with *A*, then *S*(*X* ⊗ *Y*) leaves *YAX*, and (*X* ⊗ *Y*)*S* leaves *XAY*. And *S*<sub>a</sub>*S*<sub>b</sub> and *S*<sub>b</sub>*S*<sub>a</sub> leave the same, so to first order the first half of *B* gives nothing.)

Do it *k* times with *t*/*k* and let *k* grow. What is left of the second order goes to nought, and the part i/*N* gives a number of size one. So for each real *s*

> conjugation by exp(−i*sM*), *M* = *cc*\**A*/(*c*\**Ac*) at the place *i*, takes *C*<sub>n</sub> into itself.

*Part 3. Adding a multiple of one row to another.* Let *v* be at right angles to *c*, and ε so small that *A* = 1 + ε(*vc*\* + *cv*\*) is in *A*<sup>+</sup>. Then *M* = *cc*\* + ε*cv*\*, and *MM* = *M*. For *A* = 1 one has *M*′ = *cc*\* in its place, and *MM*′ = *M*′. As exp(−iπ*M*) = 1 − 2*M*, take *s* = π for both:

> (1 − 2*M*)(1 − 2*M*′) = 1 − 2ε*cv*\*.

So conjugation by this matrix at the place *i* takes *C*<sub>n</sub> into itself, and doing it again and again, with *v* as one likes, one gets 1 + *cv*\* for each *v* at right angles to *c*. In particular a multiple of one row may be added to another at each place by itself.

*Part 4. From one place to all.* By conjugation by *W* we mean the map *X* ↦ *WXW*\*, also if *W* is not unitary. Let *G*<sub>m</sub> be the set of all matrices *W* with *N*<sup>m</sup> rows such that conjugation by *W*, at any *m* of *n* places and in any order, takes *C*<sub>n</sub> into itself, for each *n* from *m* on. It is closed, and products and multiples of its elements belong to it. The rows of a matrix with *N*<sup>m</sup> rows are numbered by rows of *m* letters, each letter a number from 1 to *N*. *E*<sub>pq</sub> is the matrix with a single 1, in the row *p* and the column *q*, and *e*<sub>p</sub> is the vector with 1 at *p* and nought elsewhere. **We show that 1 + zE<sub>pq</sub> is in G<sub>m</sub> for all numbers *z* and all *p* ≠ *q*.** For *m* = 1 this is Part 3.

*A fact on matrices.* Let *X* be a square matrix that is no multiple of 1, and let *L* be the span of all *WXW*<sup>−1</sup>, where *W* runs through the products of matrices 1 + *zE*<sub>rs</sub> with *r* ≠ *s*. **Then L holds all matrices with trace nought.** For with *Y* in *L* also *E*<sub>rs</sub>*YE*<sub>rs</sub> is in *L*, as it is ½[2*Y* − (1 + *E*<sub>rs</sub>)*Y*(1 − *E*<sub>rs</sub>) − (1 − *E*<sub>rs</sub>)*Y*(1 + *E*<sub>rs</sub>)], and it is *E*<sub>rs</sub> times the entry of *Y* in the row *s* and the column *r*. Some element of *L* has an entry off the diagonal that is not nought: if *X* itself is diagonal with *x*<sub>r</sub> ≠ *x*<sub>s</sub>, take (1 + *E*<sub>rs</sub>)*X*(1 − *E*<sub>rs</sub>). So some *E*<sub>rs</sub> with *r* ≠ *s* is in *L*. So is (1 + *E*<sub>sr</sub>)*E*<sub>rs</sub>(1 − *E*<sub>sr</sub>) = *E*<sub>rs</sub> + *E*<sub>ss</sub> − *E*<sub>rr</sub> − *E*<sub>sr</sub>, so *E*<sub>sr</sub> is, and *E*<sub>ss</sub> − *E*<sub>rr</sub>. By adding rows and columns one gets from *E*<sub>rs</sub> all other *E*<sub>tu</sub> with *t* ≠ *u*, and these with all *E*<sub>ss</sub> − *E*<sub>rr</sub> span the matrices with trace nought.

*Two places.* Let *E* = *E*<sub>ab</sub> with *a* ≠ *b*. Then *H*(1 + *yE* ⊗ 1)*H*<sup>−1</sup> = 1 + ½*y*[*E* ⊗ 1 + 1 ⊗ *E* + i(*E* ⊗ 1 − 1 ⊗ *E*)*S*]. Call this matrix *h*, and let *g* = 1 + *sE* ⊗ 1. The inverses of *g* and *h* are the same with −*s* and −*y*, so they are in *G*<sub>2</sub> as well. And *ghg*<sup>−1</sup>*h*<sup>−1</sup>, the *commutator* of *g* and *h*, is exactly 1 − i*syE* ⊗ *E*. So 1 + *zE* ⊗ *E* is in *G*<sub>2</sub> for each *z*. The set of all *X* with 1 + *X* ⊗ *E* in *G*<sub>2</sub> is closed under sums, as *EE* = 0, and under *X* ↦ *WXW*<sup>−1</sup> for products *W* of the matrices of Part 3. It holds all multiples of *E* and of 1. By the fact on matrices it holds all matrices. With the places changed the same holds for *E* ⊗ *X*. So 1 + *zE*<sub>ab</sub> ⊗ *E*<sub>cd</sub> is in *G*<sub>2</sub> whenever (*a*,*c*) ≠ (*b*,*d*).

*From m to m + 1, for m from two on.* If *XX* = 0, *YY* = 0 and *YX* = 0, the commutator of 1 + *X* and 1 + *Y* is 1 + *XY*. Let *p* = (*p*′,*a*) and *q* = (*q*′,*b*) be different rows of *m* + 1 letters. So *E*<sub>pq</sub> = *E*<sub>p′q′</sub> ⊗ *E*<sub>ab</sub>.

- *a* ≠ *b*. The set of all *X* with 1 + *X* ⊗ *E*<sub>ab</sub> in *G*<sub>m+1</sub> is again closed under sums, and under *X* ↦ *WXW*<sup>−1</sup> for products *W* of matrices 1 + *zE*<sub>rs</sub>, *r* ≠ *s*, of *m* places. It holds all multiples of 1 (one place) and of 1 ⊗ *E*<sub>cd</sub>, *c* ≠ *d* (the last two places). By the fact on matrices it holds all matrices.
- *a* = *b*. Then *p*′ ≠ *q*′. Take a letter *a*′ ≠ *a* and any row *r*′ of *m* letters. *X* = *E*<sub>p′r′</sub> ⊗ *E*<sub>aa′</sub> and *Y* = *E*<sub>r′q′</sub> ⊗ *E*<sub>a′a</sub> are of the kind just settled, *XX* = *YY* = 0, *YX* = 0 since *q*′ ≠ *p*′, and *XY* = *zE*<sub>pq</sub> with a fitting number in front of *X*.

These matrices make all matrices with determinant 1. As *G*<sub>m</sub> is closed and holds all multiples, it holds all matrices.

*Part 5. The end.* *All are there.* For *p* = (*a*,…,*a*) the matrix *E*<sub>pp</sub> is in *C*<sub>n</sub>, by (C1). Each vector is *We*<sub>p</sub> for some *W*, so each *vv*\* is in *C*<sub>n</sub>, and the positive semidefinite matrices are the sums of such. *No others.* Let *X* be in *C*<sub>n</sub> and *v* = *W*\**e*<sub>p</sub> a vector. Then *v*\**Xv* = *e*<sub>p</sub>\**X*′*e*<sub>p</sub> with *X*′ = *WXW*\* in *C*<sub>n</sub>. The matrix *E*<sub>pp</sub> is in *G*<sub>n</sub> as well, so *E*<sub>pp</sub>*X*′*E*<sub>pp</sub> = (*v*\**Xv*)*E*<sub>pp</sub> is in *C*<sub>n</sub>. Hear all places but one, each with an answer *A* for which *e*<sub>a</sub>\**Ae*<sub>a</sub> is not nought; *A* or 1 − *A* will do. What is left is a number above nought times (*v*\**Xv*)*e*<sub>a</sub>*e*<sub>a</sub>\*, and it lies in *C*<sub>1</sub>. So *v*\**Xv* ≥ 0. ∎

(In Lean the last part goes by the linear forms that are not below nought on the cones. There no projection is needed.)

### A.7 The theorems

**Theorem 1.** By A.1 to A.5 one thing is a quantum thing with *N* levels, on the space *V*′, and *T* is half the trade on *V*′ ⊗ *V*′, which is the space of all tables of Hermitian matrices. By Theorem B the closure of the multiples of *A*<sub>n</sub> is the cone of all positive semidefinite matrices. *u* ⊗ … ⊗ *u* is the trace there, and it is 1 on *A*<sub>n</sub>. So the closure of *A*<sub>n</sub> is the set of all density matrices with *N*<sup>n</sup> rows. The chance of a yes to *q* is a linear form on *V*′, so it is *X* ↦ tr(*E*<sub>q</sub>*X*) with a Hermitian matrix *E*<sub>q</sub>, and since it lies between 0 and 1 on all density matrices, neither *E*<sub>q</sub> nor 1 − *E*<sub>q</sub> is below nought. As the answers span *V*′\*, the *E*<sub>q</sub> with 1 span all Hermitian matrices. ∎

**Theorem 2.** Products of density matrices are density matrices. So are the matrices *URU*\* for a density matrix *R*, tosses between density matrices, and what is left of one if a part of it has been heard. So all that comes about is told by density matrices, and (1) holds. (As the list tells all, a table settles its matrix, so half the trade is a map of tables.) *UU* = −i*S*, and conjugation by it is the trade, so (2) holds. *E* ⊗ 1 + 1 ⊗ *E* commutes with *S*, so with *U*, and (3) holds. For the second half let all ways of quantum things be there at the beginning. For each *N* there is a list that tells all: take small multiples of *N*² − 1 Hermitian matrices that with 1 form a basis, and add ½ to each. A linear map on the tables of Hermitian matrices goes on to all tables. ∎

**Theorem 3.** *Without the first:* all chances for three questions as ways, and *T* the step of the quantum bit; (2) and (3) hold on all of *V* ⊗ *V*. (Of two that surely answer yes, yes, yes and yes, yes, no a step makes a table with the chance −1/2.) *Without the second:* the same ways, and *T* = 1. *Without the third:* the things with four faces, with the questions *is it face k?* for *k* = 1, 2, 3 and all odds as ways. These are no quantum things: with one level there is only one way. With three levels or more, three questions do not tell all. With two levels they do only if none of them is told by the others. Then no *E*<sub>q</sub> is 0 or 1, so *yes* to a question is sure in one way at most, and so is *no*. But where all chances are ways there are many in which *yes* to a question is sure, and for the things with four faces there are many in which *no* to *is it face 1?* is sure. ∎

**Theorem 4.** By (a) of A.1 each table in *A*<sub>n</sub>, looked at in the places *i* and *j* with all other answers fixed, lies in *V*′ ⊗ *V*′. There *T T* = *S* and (3′) holds. If the trade leaves the table as it is, its matrix commutes with *S*<sub>ij</sub>, so with *U* at these places. That is Theorem 4. (In Lean it says the other direction as well: where all answers come by chance and all this holds for any two in any group, the three demands are met. That is plain, for two things each on its own are a group that comes about.) *The count:* all else stays, and by (3′) what the two at *i* and *j* add to it stays as well. ∎

**Theorem 5.** But for (3′), which Lemma 0 does not need, A.1 and A.2 use only the first two demands, and they hold as well if a thing can be in one way only. So *T T* = *S* and *T S* = *S T*. If the third holds, (E) says that of two in the same way, each on its own, the first shows what it showed; and so does the second, for *T*(*x* ⊗ *x*) is even. The other way round, let this hold for all ways. Take it for *x*, for *y* and for a fair toss between them, and take away the first two: (*e* ⊗ *u*)*T*(*x* ⊗ *y* + *y* ⊗ *x*) = *e*(*x*) + *e*(*y*). And (*e* ⊗ *u*)*T*(*y* ⊗ *x*) = (*e* ⊗ *u*)*S T*(*x* ⊗ *y*) = (*u* ⊗ *e*)*T*(*x* ⊗ *y*). So (3) holds. ∎

**Theorem 6.** Let there be four questions. Let *e*<sub>0</sub> be at even odds on everything, and let *e*<sub>i</sub>, for *i* from 1 to 4, be what a full leaning to yes on question *i* adds to it. The ten products *e*<sub>i</sub>∧*e*<sub>j</sub> make five twos, for instance 01 and 23, 02 and 34, 03 and 14, 04 and 12, 13 and 24. Let *J* take the first of each two to the second, and the second to the opposite of the first, and let *T* be 1 on even tables and *J* on odd ones. So (2) and (3) hold. Measure tables as if the products of *e*<sub>0</sub>, …, *e*<sub>4</sub> had length 1 and stood at right angles to each other. Then *T* keeps lengths, and so do all *T*<sub>ij</sub>, and they leave *e*<sub>0</sub> ⊗ … ⊗ *e*<sub>0</sub> alone. At the beginning let there be only single things. Take as ways all whose leanings have the length *s* at most. A product of *n* of them is no farther than (1 + *s*)<sup>n</sup> − 1 from *e*<sub>0</sub> ⊗ … ⊗ *e*<sub>0</sub>, and so is each table that comes of it by steps. Each chance is 2<sup>−n</sup> times 1 plus a sum of 2<sup>n</sup> − 1 other entries with signs. Such a sum is at most 2<sup>n/2</sup> times the root of the sum of the squares. So the chance is at least 2<sup>−n</sup>(1 − 2<sup>n/2</sup>((1 + *s*)<sup>n</sup> − 1)). For *n* ≤ *m* and small *s* this is above nought. By tosses and answers nothing below nought can come up either, if no more than *m* things are used in all: what is left after answers is a slice of a table of all. They are no quantum things. For their ways span five dimensions, so *N*² would be 5 at least, and four questions with the matrix 1 span five at most, so *N*² would be 5 at most. But 5 is no square. ∎

(*Three are enough if they can be sure of an answer.* Keep this step, and let the ways at the beginning be those that surely say yes to one question and are at even odds on the rest. Take one thing that is sure of question 1, one that is sure of question 2 and one that is sure of question 3. Let the first take a step with the second and then with the third. Now some row of answers has the chance −5/32. This was reckoned by a program.)

**Theorem 7.** Let *A*<sub>1</sub> and *A*<sub>2</sub> now stand for what comes about in groups of two at most. A.1 to A.5 use nothing else: (a) and (C3) for two things, (C1) and (C2) for one thing and a second. No question is told by the others, so a thing can be in more than one way. So on the span *V*′ of *A*<sub>1</sub> one thing is a quantum thing, once *u* is made the trace as in A.6, and a step is half the trade. At the beginning there are only single things, and these are told by density matrices. So Theorem 2 gives the three demands for groups of any size. (It is enough that a thing can be in more than one way. The Lean proof uses that no question is told by the others.) ∎

**Theorem 8.** Take *T*<sup>k</sup> for the step, and let all that comes about with *T* be there at the beginning. With *T*<sup>k</sup> nothing more comes about. So (1) holds. Two such steps are 2*k* steps, so (2) holds. By (b) of A.1 *T* takes *V*′ ⊗ *V*′ into itself, and (3′) goes on from one step to the next, so (3) holds. Now use Theorem 1. ∎

**Theorem 9.** Take *n* quantum things with *N* levels as one. If the *E*<sub>q</sub> with 1 span the Hermitian *N* × *N* matrices, the products of *n* of these, each *E*<sub>q</sub> or 1, span those with *N*<sup>n</sup> rows. So the questions *does each one who is asked say yes?* tell all about a group. By Theorem 1 the ways that come about for *m* such groups are ways of *mn* quantum things, and these are the ways of *m* quantum things with *N*<sup>n</sup> levels, whether the groups are tied to each other or not. A group can be in more than one way: if *x* and *y* are two ways of one thing, *n* things on their own in *x* and *n* things on their own in *y* answer differently. Take half the trade of two groups as their step. Then Theorem 2 applies. ∎

*The step of groups of two.* Take four things, and let *e*<sub>1</sub> and *e*<sub>2</sub> again be vectors of ℂ<sup>N</sup>, as in A.6. Take their products with none, with one and with two *e*<sub>2</sub> among them: 1, 4 and 6 vectors. All trades keep these three spaces. Let *w* = (1 − i)/√2. Half a trade of two single things has the determinants *w*, *w*² and *w*² there. Half the trade of the first two with the last two has *w*, 1 and *w*². Say that *k* half trades of single things make *z* times the latter, with |*z*| = 1. Then *w*<sup>k</sup> = *zw*, *w*<sup>2k</sup> = *z*⁴ and *w*<sup>2k</sup> = *z*⁶*w*². The first two give *z*² = *w*² = −i, and the last two give *z*² = 1/*w*² = i. So it cannot be done. As *w*<sup>k</sup> has only eight values, it cannot nearly be done either. And tosses do not help. These doings and their limits form a compact set, so a limit of tosses is a toss between members of it. Half the trade of the groups takes each *vv*\* to a ray, and a ray is no toss between others. So each member on which the toss may fall would have to do the same. ∎ (With further things beside the four it can be done as near as one likes, if these give the answers that are wanted. For in Parts 1 to 4 of A.6 each map is, but for a number, a limit of such doings, and so one gets there to every matrix *W*.)

**Theorem 10.** For each density matrix *r* there is one, *r*′, that says yes to each question as often as *r* says no: by Theorem 1 the ways of one thing come as near as one likes to all density matrices, and these form a compact set. So tr((*r* + *r*′)*E*<sub>q</sub>) = 1 for each *q*, and tr(*r* + *r*′) = 2. As the list tells all, *r* + *r*′ = *M* is the same matrix for all *r*. *M* − *vv*\* is not below nought for any unit vector *v*, so no eigenvalue of *M* is below 1, and 2 = tr *M* ≥ *N*. ∎

## Appendix B. For readers from the field

**The theorem** stands in the words of the field at the end of the abstract. Two things more can be said of it. There are more tables than those of Hermitian operators, for instance tables that signal. On these *T* may do anything, and none of them is ever reached. And of all square roots of the swap only this one and its inverse will do, up to a phase: no other keeps the sum of the two marginals. (To keep it for all products *U* has to commute with all *E* ⊗ 1 + 1 ⊗ *E*, so *U* = *a* + *bS*, and *UU* is a multiple of *S* only for *b* = ±i*a*.)

**What is not assumed:** reversible transformations of a single system, that the step can be undone (it follows from the first two demands, A.2), transitivity on pure states, continuity in time, that all effects or all transformations are allowed that could be, purity, sharpness, self-duality, a rule for subspaces, or anything on joint states but tomographic locality, non-signalling, and that they arise as described.

| here | in the field |
| --- | --- |
| thing; way of a thing | system; state |
| question on the list | fiducial two-outcome measurement |
| all answers come by chance | non-negative, normalized, non-signalling |
| a step goes by fixed sums, the others left alone | *T* is linear and acts as *T* ⊗ 1 |
| side by side, each on its own | product state |
| of each group as many as one likes | closed under parallel composition |
| what one of the two shows | marginal |
| toss | mixture |
| one is asked, and the others are left as its answer tells | conditioning (steering) |
| the answers of single things, taken together, tell all | tomographic locality |
| what can come about; as near as one likes | the reachable states; their closure |
| the list tells all | informationally complete (its effects and 1 span) |
| half the trade | the square root (1 − i*S*)/√2 of the swap *S*, up to a phase |
| what the one gains the other loses | *T* keeps the sum of the two marginals |
| a step leaves two that are alike as they are | *T* keeps the marginals of *x* ⊗ *x*, for mixed *x* as well |
| yes and no are only names | the set of states is closed under changing over the two outcomes |

**How much freedom the two demands on the trade leave.** Read them in full: *TT* is the swap, and *T* is 1 on symmetric tables. Then *T* can still be any *J* with *JJ* = −1 on the antisymmetric ones. With three questions these have six dimensions, and the *J* form a family with 18 free numbers; with four questions there are ten dimensions and 50 free numbers. Read by the marginals only, as in this paper, the two demands leave more freedom still. All the rest is done by *no chance below nought, for any number of systems*.

**Where the sign of i sits.** Conjugation by (1 − i*S*)/√2 and by its inverse are both such steps. If one reads all matrices transposed, the one becomes the other. So let the tables be given, and the step, written as conjugation by the one and not by its inverse. Then the matrices of the questions are settled up to one unitary change of coordinates, and an antiunitary one does not come up (Lean: `just_one_list`).

**On tomographic locality.** It is put in, and the coins with a secret and the fermionic modes in section 3 show that something has to be. They show more: it is not enough to say that joint states which give the same chances whatever is done to them are one state. For the secret does show in what a later step does. Tomographic locality is not what shuts out quantum theory with real numbers here. Let a step there be conjugation by an orthogonal matrix *U*, and let it keep the sum of the two marginals. (To ask for a conjugation is no loss, if *T* is completely positive. Two steps trade products of pure states, and a completely positive map that leaves all of these as they are is the identity. So two steps trade in full, *T* has an inverse of the same kind, and a map that has one is a conjugation.) For a symmetric *E* put *H* = *E* ⊗ 1 + 1 ⊗ *E*. What the step adds to *H* shows nothing on products, so it is a sum of products of two antisymmetric matrices. Such a sum is at right angles to *H*, and the turned *H* is as long as *H*. So nothing is added, and *U* commutes with all these *H*. So *U* = *a* + *bS* with real numbers *a* and *b*. This is its own transpose, so *UU* = 1, and two steps do nothing. (Argued, not checked in Lean. For a gradual motion that leaves two alike as they are, the two together, it is in [15].) Which weaker demand could take the place of tomographic locality we do not know.

**On the number of levels.** *N* belongs to what comes about, and not to the list of questions. A list that is complete for *N*′ levels is complete for fewer as well, and one and the same *T* is half the trade for both. So one can begin with systems that are kept to *N* of the *N*′ levels, and all demands are met; let one system in all its *N*′ levels in, and they are still met. More generally, let more states be given at the beginning, with the same step and questions. Suppose a single system could already be in more than one state and the three demands still hold. Then either the closure of the reachable states stays the same for every group size, or there are more levels and the old systems are the new ones restricted to a subspace (Lean: `more_levels_can_be_let_in`, `only_more_levels`).

**On single steps and gates.** What is demanded here of *T* is weaker than universality: by itself *T* generates a group of order four on two systems. Everything beyond it comes from fresh systems and from conditioning.

**On whole groups.** The step in Theorem 9 is half the swap of two whole groups of *r* systems. Can it be made from half swaps of the single systems, with nothing else beside them? For two groups of two qubits, or of two systems with more levels, it cannot, not even nearly and with mixing (checked in Lean, and a short proof stands in A.7). For qubits in groups of *r* our own reckoning says that it can be made, as near as one likes, just if *r*(*r* − 1)/2 is even: so for groups of four and five, and not for groups of two and three. This is a count of determinants on the isotypic blocks. The half that says *can* rests on a theorem in a preprint [34], and none of it is in Lean. With a few further qubits it can always be done [35, 34].

**On the first demand.** It has infinitely many parts, and Theorem 6 says that no finite number of systems replaces it. Mixing and conditioning add nothing to it, for both can be put off to the end: it is enough to ask it of what parallel composition and *T* make of the given states. For theories in general, whether all chances stay non-negative cannot be decided by one program [36, 37]. Theorems 1 and 2 give a criterion for a *T* that meets the two other demands, provided a thing can be in more than one way. The first demand holds if and only if for some *N* ≥ 2 the questions stand for a list of quantum questions that tells all, *T* is half the trade, and all the given states of single systems and groups are quantum states for that list. We claim no program for deciding this.

### Other works, one by one

(Section 7 names the nearest ones and says how the search was done.)

**In each step what the one gains the other loses.** Inside quantum theory this is known as the mark of the partial swap. Scarani and others show in 2002, for quantum bits, that a step which can be undone and leaves two equally warm things as they are keeps the sum of their two energies. And they report, after Ziman and others, that of such steps only the partial swap does so in whichever direction the energy points [18, 19]. (A toss between doing nothing and the whole trade keeps the sum as well.) For any number of levels this follows at once from a known form of all steps that can be undone and are the same seen from every side [20]. That by partial swaps the average over a whole group stays as it was is in Ziman and Bužek [38]. As a demand on things we know it in its other form: a step leaves two that are alike as they are (Theorem 5). Ziman and others asked this of one step and of each of the two by itself, inside quantum theory and for quantum bits [19]. Again, of the steps that can be undone, only the partial swap is left. Giannelli and Chiribella ask it of things in general, Katerinochkin of those on the list of Jordan and others (section 7). That a thing which turns a quantum bit, the sum of one quantity being kept, is no ordinary thing is in Di Pietra and Marletto [39].

**Two equal steps.** Aaronson asked in 2004 that whatever can be done can be done in two equal halves, and showed that an exchange of yes and no has no half if the numbers of quantum theory are real, unless one level more is lent [40]. That quantum things can do half of such an exchange, and coins cannot, is told by Deutsch and others [41]. Hardy asks that ways which can be told apart can be traded in two steps, neither of which does nothing [12]. This is what parts quantum things from dice there. Those are the ways of one thing, and the steps need not be equal. Nett asks for two equal steps, and that equal ones stay as they are, of waves that can be added [9] (section 7). Dakić and Brukner have the law of our step as a motion that goes on evenly, for things whose odds fill a ball, and they find that only the ball of a quantum bit allows it [21]. If single answers tell all, and if each ball can be turned in every way, the same is known for any gradual joint action that can be undone, for two of them [42] and for many [43].

**Whatever else there is.** That what two can do to each other settles how any number can be together is known in several forms. De la Torre and others show it for quantum bits that can be turned in every direction, if two of them can act on each other in some gradual way that can be undone [22]. They guess that it holds for quantum things of any kind and for every action of two that can be undone, gradual or not. For half a trade this guess is right by a known theorem on gates [44], for there the single things can be turned in every way. In Theorem 1 no turning is given. The last part of our proof is like theirs and like that of Masanes and Müller, who get any number of things with any number of levels from demands on single things and on pairs [5]. (They ask for nothing gradual. Then coins meet their list as well.) So do Masanes, Müller, Augusiak and Pérez-García, with a gradual action of two units [13]. For two quantum things with any number of levels, all turns of the two being given, it is in Arai and Hayashi [45].

**That single answers tell all** is an old item on such lists, and much hangs on it. Barnum and Wilce show that it leaves only the usual quantum theory, once the single things come from the list of Jordan and others and one of them is a quantum bit [46].

**Preprints of 2026, not refereed as far as we know.** In several of them any number of things with any number of levels come out. Nakahira needs two principles, on top of a common frame, and nothing gradual [23]. Dmello and others begin with a finite list of chances for pairs, read off quantum theory, that stay the same under repeated teleportation [47]. Li has several theorems of December. One begins with what can be done to two copies and undone, if that can bring one sure pair to every other and to endlessly many ways, and can tie any two questions [48]; one does without *endlessly many* for things with three questions, if two of the ways that are reached are tied with different strength [49]; others begin with one gradual interaction [50], with energies [51], once with the demand that a sum of two energies, one of each thing, is kept on average [52], and with a clock, a swap and a test, or a finite list of doings in the place of the clock [53]. The end of these proofs is much the same as here. Half a trade is not among the cases treated. By itself it makes only four different changes of two things.

Other works of the last weeks come to complex quantum theory from other sides: from Bayes' rule read backwards [54, 55], from records and symmetry [56], from the chances in one network [57], from entropies [58], and from the list of Jordan and others [59]. In the last one a bound on what two copies can signal leaves the real and the complex things, and one gradual motion of a single thing, which leaves the answers to one full question as they are, leaves only the complex ones. Of these six the AI readers saw the abstracts, and of four of them parts of the text.

**From half a trade to everything.** That parts of the trade alone are enough for every quantum computation, if each bit is written into several bits, was known by 2000. DiVincenzo and others tell so, name Bacon and others for it, and find short exact ways with three bits for one [60, 61]. That partial swaps with fresh quantum bits are enough is known in several forms [62, 34]. Rudolph and Virmani do it with a question to two at once in the place of the swap [63]. Burkat and others do it with the square root of the swap alone, again for bits that are written into several, and they show that with two further bits it comes as near as one likes to any part of a swap. That many like things can turn one thing in any way is from Lloyd and others [64]. What steps of single quantum bits can do to whole groups is in Marvian and others [35]: nearly no part of a trade of two groups can be made of them, whatever the size of the groups. Exactly half a trade is an exception for some sizes (*On whole groups*, above).

**The complex numbers.** That a turn which gives minus one when it is done twice brings in the complex numbers is an old thought. Stueckelberg had it in 1960 for quantum theory with real numbers [65], and it is known for sets of ways that look the same from all sides [24, 66].

**Whatever happens.** There is no program that can tell, for every finite list of doings on one thing, whether no chance falls below nought, whatever is done [36]. By a second paper the same goes for finite lists of ways and questions of one or two things, even if there are only three things that are used again and again [37]. For the one step treated here, Theorems 1 and 2 give a criterion under the conditions in *On the first demand* above. We claim no program for deciding whether the criterion is met.

**Near in spirit** is the work of Carette and others [67]. They get quantum computing out of ordinary computing that can be undone, by adding a square root for an exchange of yes and no, and a root of one. Belenchia and others ask that one joint step, together with all turnings of single things, makes everything that can be undone [68]. Quantum theory with real numbers meets this as well, with one thing to spare.

**A wider question.** Problem 42 of the Vienna list takes for granted that single answers tell all and that each sharpest way of one thing can be turned into each other one. It asks whether two things that can do something to each other at all, something that can be undone, must then fit into quantum theory, as coins do [69]. Counterexamples were put forward in November and December 2026, not refereed [70]. In the first, which builds on Al-Safi and Richens [71], an ordinary bit decides whether a thing that is not quantum is turned. In the others that were looked at, the part that is not quantum is left alone. So it would not be enough that a step ties two things. Here its special form carries the weight. This bears on the question and does not answer it.

## Appendix C. The words in Lean

This is the first half of the file `Statement.lean`: all definitions that are needed for Theorem 1 and Theorem 2, and the two claims. Only the line `import Mathlib` and the opening remark are left out. *Q* is the list of questions, `true` stands for yes, and `Fin n` for the numbers from 0 to *n* − 1. The other claims are in the second half of the file, and the proofs in the files beside it.

```
namespace TradingPlaces

open Matrix
open scoped Kronecker ComplexOrder

variable {Q : Type*}

/-! ## Things and their ways -/

/-- **A way of one thing** (a state): how likely it gives each answer to each question of the list `Q`.
`true` stands for yes and `false` for no. -/
abbrev Way (Q : Type*) := Q → Bool → ℝ

/-- **A way of two things:** how likely it is that the first, asked `p`, says `a`, and the second, asked
`q`, says `b`. -/
abbrev Both (Q : Type*) := Q → Bool → Q → Bool → ℝ

/-- **A way of `n` things:** each is asked one question, and this is how likely each row of answers is. -/
abbrev Row (Q : Type*) (n : ℕ) := (Fin n → Q) → (Fin n → Bool) → ℝ

/-- **All answers come by chance.** No row of answers has a chance below nought; the chances of all rows
of answers to a row of questions add up to one; and how likely the answers of the others are does not hang
on what the one at `i` is asked. -/
structure ByChance {n : ℕ} (w : Row Q n) : Prop where
  not_below : ∀ x a, 0 ≤ w x a
  add_up : ∀ x, ∑ a, w x a = 1
  whatever_one_is_asked : ∀ i x a q,
    ∑ b, w (Function.update x i q) (Function.update a i b) = ∑ b, w x (Function.update a i b)

/-- **Two things, each on its own** (a product state): what the one answers tells nothing of the other. -/
def onTheirOwn (x y : Way Q) : Both Q := fun p a q b => x p a * y q b

/-- What the first of two things shows by itself: how likely it says `b` if it is asked `q`. (The other
is asked the same, and nobody listens to it.) -/
def firstAlone (s : Both Q) : Way Q := fun q b => s q b q true + s q b q false

/-- What the second of two things shows by itself. -/
def secondAlone (s : Both Q) : Way Q := fun q b => s q true q b + s q false q b

/-- The way of a single thing, read off from a group of one. -/
def byItself (w : Row Q 1) : Way Q := fun q b => w (fun _ => q) (fun _ => b)

/-! ## What can come about -/

/-- **What is given:** `groups n` holds the ways in which `n` things can be there together at the
beginning, whichever they are, as many or as few as one likes. `step` says what a step makes of two
things: how likely each pair of answers is afterwards, from how likely each pair was before, by sums with
fixed numbers. -/
structure Beginning (Q : Type*) where
  groups : (n : ℕ) → Set (Row Q n)
  step : Both Q →ₗ[ℝ] Both Q

/-- **Two groups side by side:** what the one answers tells nothing of the other. -/
def sideBySide {n m : ℕ} (w : Row Q n) (v : Row Q m) : Row Q (n + m) := fun x a =>
  w (fun i => x (Fin.castAdd m i)) (fun i => a (Fin.castAdd m i)) *
    v (fun j => x (Fin.natAdd n j)) (fun j => a (Fin.natAdd n j))

/-- The two at `i` and `j` are asked `p` and `q` and say `b` and `d`; the others are asked and answer as
in `x` and `a`. This is how likely that is. -/
def theTwoAt {n : ℕ} (w : Row Q n) (i j : Fin n) (x : Fin n → Q) (a : Fin n → Bool) : Both Q :=
  fun p b q d => w (Function.update (Function.update x i p) j q)
    (Function.update (Function.update a i b) j d)

/-- **A step of two among others.** Whatever the others are asked and answer, the two at `i` and `j` do
what the step does, by the same sums. The others do nothing. -/
def stepAmong {n : ℕ} (step : Both Q →ₗ[ℝ] Both Q) (i j : Fin n) (w : Row Q n) : Row Q n :=
  fun x a => step (theTwoAt w i j x a) (x i) (a i) (x j) (a j)

/-- **A toss** decides between two ways: `w` with the chance `c`, else `v`. -/
def toss {n : ℕ} (c : ℝ) (w v : Row Q n) : Row Q n := fun x a => c * w x a + (1 - c) * v x a

/-- How likely it is that the one at `i`, asked `q`, says `b`, and that the others, asked `x`, say `a`. -/
def andTheOneAt {n : ℕ} (i : Fin (n + 1)) (w : Row Q (n + 1)) (q : Q) (b : Bool) : Row Q n :=
  fun x a => w (Fin.insertNth (α := fun _ => Q) i q x) (Fin.insertNth (α := fun _ => Bool) i b a)

/-- **What can come about** (the reached states). A group is there from the beginning; two groups are put
side by side; any two of the things take a step, whatever else there is; a toss decides between two ways
that can come about; one of the things is asked `q` and says `b`, which has the chance `m`, not nought,
and the others are left as this answer tells. All this in any order and as often as one likes. -/
inductive CanComeAbout (W : Beginning Q) : (n : ℕ) → Row Q n → Prop
  | there {n : ℕ} {w : Row Q n} (h : w ∈ W.groups n) : CanComeAbout W n w
  | beside {n m : ℕ} {w : Row Q n} {v : Row Q m} (hw : CanComeAbout W n w) (hv : CanComeAbout W m v) :
      CanComeAbout W (n + m) (sideBySide w v)
  | step {n : ℕ} {w : Row Q n} (i j : Fin n) (hij : i ≠ j) (h : CanComeAbout W n w) :
      CanComeAbout W n (stepAmong W.step i j w)
  | toss {n : ℕ} {w v : Row Q n} (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hw : CanComeAbout W n w)
      (hv : CanComeAbout W n v) : CanComeAbout W n (toss c w v)
  | asked {n : ℕ} {w : Row Q (n + 1)} (i : Fin (n + 1)) (q : Q) (b : Bool) (m : ℝ) (hm : m ≠ 0)
      (h : CanComeAbout W (n + 1) w) (hs : ∀ x, ∑ a, andTheOneAt i w q b x a = m) :
      CanComeAbout W n fun x a => andTheOneAt i w q b x a / m

/-! ## The sentence, in three parts -/

/-- ***Can*, and *whatever else there is*:** whatever comes about, all answers come by chance. -/
def Can (W : Beginning Q) : Prop :=
  ∀ (n : ℕ) (w : Row Q n), CanComeAbout W n w → ByChance w

/-- ***Trade places in two equal steps*:** take two things that are each on their own. After two steps
each of them, looked at by itself, shows what the other showed before. -/
def TradeInTwoSteps (W : Beginning Q) : Prop :=
  ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w →
    firstAlone (W.step (W.step (onTheirOwn (byItself v) (byItself w)))) = byItself w ∧
      secondAlone (W.step (W.step (onTheirOwn (byItself v) (byItself w)))) = byItself v

/-- ***In each step what the one gains the other loses*:** take two things that are each on their own. For
each question, how likely the one is to give an answer and how likely the other is to give it add up to as
much after a step as before. -/
def GainIsLoss (W : Beginning Q) : Prop :=
  ∀ v w, CanComeAbout W 1 v → CanComeAbout W 1 w → ∀ q b,
    firstAlone (W.step (onTheirOwn (byItself v) (byItself w))) q b +
        secondAlone (W.step (onTheirOwn (byItself v) (byItself w))) q b =
      byItself v q b + byItself w q b

/-- **The sentence.** -/
def TheSentence (W : Beginning Q) : Prop := Can W ∧ TradeInTwoSteps W ∧ GainIsLoss W

/-- **There is something to tell:** a thing can be in more than one way. -/
def MoreThanOneWay (W : Beginning Q) : Prop :=
  ∃ v w, CanComeAbout W 1 v ∧ CanComeAbout W 1 w ∧ v ≠ w

/-! ## Quantum things -/

/-- **A density matrix:** not below nought, and with trace one. -/
structure Density {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) : Prop where
  not_below : R.PosSemidef
  trace_one : R.trace = 1

/-- The matrix of an answer: that of the question for yes, and what is missing to one for no. -/
def answer {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (q : Q) : Bool → Matrix (Fin N) (Fin N) ℂ
  | true => E q
  | false => 1 - E q

/-- **A list of questions to a quantum thing with `N` levels that tells all** (an informationally complete
list of two-outcome measurements). Neither the matrix of a yes nor that of a no is below nought, and every
matrix is a sum of the matrix one and the matrices of the questions, each times a number. -/
structure TellsAll {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) : Prop where
  not_below : ∀ q a, (answer E q a).PosSemidef
  enough : ⊤ ≤ Submodule.span ℂ (Set.range fun o : Option Q => o.elim 1 E)

/-- The matrix of a row of answers: the tensor product of those of the single answers. -/
def answers {N n : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (x : Fin n → Q) (a : Fin n → Bool) :
    Matrix (Fin n → Fin N) (Fin n → Fin N) ℂ :=
  Matrix.of fun k l => ∏ i, answer E (x i) (a i) (k i) (l i)

/-- **The ways of `n` quantum things** with `N` levels that are asked the questions `E`: how likely each
row of answers is, for each density matrix. -/
def quantumWays {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (n : ℕ) : Set (Row Q n) :=
  {w | ∃ R, Density R ∧ (fun x a => (R * answers E x a).trace.re) = w}

/-- The matrix that trades two things with `N` levels (the swap). -/
def swap (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun k l => if k.1 = l.2 ∧ k.2 = l.1 then 1 else 0

/-- **Half the trade:** the square root `(1 - i S) / √2` of the swap `S`, but for a number of size one. Done
twice, it is the swap. -/
noncomputable def halfSwap (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  ((1 + Complex.I) / 2) • 1 + ((1 - Complex.I) / 2) • swap N

/-- What two quantum things answer that are in the matrix `R`. -/
def table {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    Both Q :=
  fun p a q b => (R * (answer E p a ⊗ₖ answer E q b)).trace.re

/-- **A step is half the trade:** it does to the tables of all Hermitian matrices what conjugation by
`halfSwap` does to these matrices. (Nothing is said of tables that no Hermitian matrix has. By Theorem 1
no such table comes about.) -/
def StepIsHalfTheTrade {N : ℕ} (E : Q → Matrix (Fin N) (Fin N) ℂ) (T : Both Q →ₗ[ℝ] Both Q) : Prop :=
  ∀ R : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ, R.IsHermitian →
    T (table E R) = table E (halfSwap N * R * (halfSwap N)ᴴ)

/-! ## The claims -/

/-! ### The sentence is enough, and no part of it can go -/

/-- **Theorem 1 (just the quantum things).** Let the list of questions be finite, let the sentence hold,
and let a thing be in more than one way. Then there are a number `N`, two or more, and a list of questions
to quantum things with `N` levels, one for each question to the things, that tells all, such that for these
a step is half the trade, and for each `n` this holds: what can come about for `n` of the things comes as
near as one likes to each way in which `n` such quantum things can be together, and to no other. -/
def JustTheQuantumThings : Prop :=
  ∀ (Q : Type) [Fintype Q] (W : Beginning Q), TheSentence W → MoreThanOneWay W →
    ∃ N, 2 ≤ N ∧ ∃ E : Q → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧ StepIsHalfTheTrade E W.step ∧
      ∀ n, closure {w | CanComeAbout W n w} = quantumWays E n

/-- **Theorem 2 (each of them).** The other way round: take a number `N` from two on, a list of questions
to quantum things with `N` levels that tells all, any groups of such things at the beginning, in any ways
in which so many of them can be together, and half the trade as the step. If a thing can be in more than
one way, the sentence holds. And for each `N` from two on there is a beginning with a list of `N * N - 1`
questions that tells all, for which the sentence holds, a thing can be in more than one way, a step is half
the trade, and just the ways of `n` such quantum things can come about for `n` things. -/
def EachOfThem : Prop :=
  (∀ (Q : Type) [Fintype Q] (W : Beginning Q) (N : ℕ) (E : Q → Matrix (Fin N) (Fin N) ℂ), 2 ≤ N →
    TellsAll E → StepIsHalfTheTrade E W.step → (∀ n, W.groups n ⊆ quantumWays E n) → MoreThanOneWay W →
      TheSentence W) ∧
  ∀ N, 2 ≤ N → ∃ E : Fin (N * N - 1) → Matrix (Fin N) (Fin N) ℂ, TellsAll E ∧
    ∃ W : Beginning (Fin (N * N - 1)), TheSentence W ∧ MoreThanOneWay W ∧
      StepIsHalfTheTrade E W.step ∧ ∀ n, {w | CanComeAbout W n w} = quantumWays E n
```

## References

1. D. Loss, D. P. DiVincenzo, Quantum computation with quantum dots, Phys. Rev. A 57, 120–126 (1998); arXiv:cond-mat/9701055. [link](https://arxiv.org/abs/cond-mat/9701055)
2. G. Birkhoff, J. von Neumann, The logic of quantum mechanics, Ann. Math. 37, 823–843 (1936). [link](https://doi.org/10.2307/1968621)
3. L. Hardy, Quantum theory from five reasonable axioms, arXiv:quant-ph/0101012 (2001). [link](https://arxiv.org/abs/quant-ph/0101012)
4. B. Dakić, Č. Brukner, Quantum theory and beyond: is entanglement special?, in: H. Halvorson (ed.), Deep Beauty, Cambridge University Press (2011), pp. 365–392; arXiv:0911.0695. [link](https://arxiv.org/abs/0911.0695)
5. Ll. Masanes, M. P. Müller, A derivation of quantum theory from physical requirements, New J. Phys. 13, 063001 (2011); arXiv:1004.1483. [link](https://arxiv.org/abs/1004.1483)
6. G. Chiribella, G. M. D'Ariano, P. Perinotti, Informational derivation of quantum theory, Phys. Rev. A 84, 012311 (2011); arXiv:1011.6451. [link](https://arxiv.org/abs/1011.6451)
7. J. Barrett, Information processing in generalized probabilistic theories, Phys. Rev. A 75, 032304 (2007); arXiv:quant-ph/0508211. [link](https://arxiv.org/abs/quant-ph/0508211)
8. G. M. D'Ariano, F. Manessi, P. Perinotti, A. Tosini, Fermionic computation is non-local tomographic and violates monogamy of entanglement, EPL 107, 20009 (2014); arXiv:1307.7902. [link](https://arxiv.org/abs/1307.7902)
9. A. Nett, The Born rule and the physics of quantum events: from reversible exchange to outcome probabilities and registration times, version 3.0, Zenodo preprint, 26 November 2026, not refereed. [link](https://doi.org/10.5281/zenodo.24562342)
10. W. Heisenberg, Zur Theorie des Ferromagnetismus, Z. Phys. 49, 619–636 (1928). [link](https://doi.org/10.1007/BF01328601)
11. P. A. M. Dirac, Quantum mechanics of many-electron systems, Proc. R. Soc. Lond. A 123, 714–733 (1929). [link](https://doi.org/10.1098/rspa.1929.0094)
12. L. Hardy, Reformulating and reconstructing quantum theory, arXiv:1104.2066 (2011). [link](https://arxiv.org/abs/1104.2066)
13. Ll. Masanes, M. P. Müller, R. Augusiak, D. Pérez-García, Existence of an information unit as a postulate of quantum theory, Proc. Natl. Acad. Sci. USA 110, 16373–16377 (2013); arXiv:1208.0493. [link](https://arxiv.org/abs/1208.0493)
14. P. A. Höhn, C. S. P. Wever, Quantum theory from questions, Phys. Rev. A 95, 012102 (2017); arXiv:1511.01130. [link](https://arxiv.org/abs/1511.01130)
15. L. Giannelli, G. Chiribella, Information-theoretic derivation of energy, speed bounds, and quantum theory, Phys. Rev. Lett. 136, 060202 (2026); arXiv:2403.13223 (first posted in March 2024; quantum theory is derived from the version of August 2025 on). [link](https://arxiv.org/abs/2403.13223)
16. B. Katerinochkin, Stationary collisions select complex type among Euclidean Jordan systems, Zenodo preprint, 12 September 2026, not refereed. [link](https://doi.org/10.5281/zenodo.22722160)
17. P. Jordan, J. von Neumann, E. Wigner, On an algebraic generalization of the quantum mechanical formalism, Ann. Math. 35, 29–64 (1934). [link](https://doi.org/10.2307/1968117)
18. V. Scarani, M. Ziman, P. Štelmachovič, N. Gisin, V. Bužek, Thermalizing quantum machines: dissipation and entanglement, Phys. Rev. Lett. 88, 097905 (2002); arXiv:quant-ph/0110088. [link](https://arxiv.org/abs/quant-ph/0110088)
19. M. Ziman, P. Štelmachovič, V. Bužek, M. Hillery, V. Scarani, N. Gisin, Diluting quantum information: an analysis of information transfer in system-reservoir interactions, Phys. Rev. A 65, 042105 (2002); on arXiv under the title Quantum homogenization, quant-ph/0110164. [link](https://arxiv.org/abs/quant-ph/0110164)
20. I. Marvian, H. Liu, A. Hulse, Qudit circuits with SU(d) symmetry: locality imposes additional conservation laws, arXiv:2105.12877 (2021). [link](https://arxiv.org/abs/2105.12877)
21. B. Dakić, Č. Brukner, The classical limit of a physical theory and the dimensionality of space, in: G. Chiribella, R. W. Spekkens (eds.), Quantum Theory: Informational Foundations and Foils, Springer (2016), pp. 249–282; arXiv:1307.3984. [link](https://arxiv.org/abs/1307.3984)
22. G. de la Torre, Ll. Masanes, A. J. Short, M. P. Müller, Deriving quantum theory from its local structure and reversibility, Phys. Rev. Lett. 109, 090403 (2012); arXiv:1110.5482. [link](https://arxiv.org/abs/1110.5482)
23. K. Nakahira, Two operational principles single out quantum theory, arXiv:2605.23217 (2026). [link](https://arxiv.org/abs/2605.23217)
24. A. Connes, Caractérisation des espaces vectoriels ordonnés sous-jacents aux algèbres de von Neumann, Ann. Inst. Fourier 24, 121–155 (1974). [link](https://doi.org/10.5802/aif.534)
25. H. Schneider, Positive operators and an inertia theorem, Numer. Math. 7, 11–17 (1965). [link](https://doi.org/10.1007/BF01397969)
26. H. Schneider, M. Vidyasagar, Cross-positive matrices, SIAM J. Numer. Anal. 7, 508–519 (1970). [link](https://doi.org/10.1137/0707041)
27. I. Namioka, R. R. Phelps, Tensor products of compact convex sets, Pacific J. Math. 31, 469–480 (1969), Lemma 1.1. [link](https://doi.org/10.2140/pjm.1969.31.469)
28. L. de Moura, S. Ullrich, The Lean 4 theorem prover and programming language, in: CADE 28, LNCS 12699, 625–635 (2021). [link](https://doi.org/10.1007/978-3-030-79876-5_37)
29. The mathlib Community, The Lean mathematical library, in: CPP 2020, 367–381 (2020); arXiv:1910.09336. [link](https://arxiv.org/abs/1910.09336)
30. R. T. Rockafellar, Convex analysis, Princeton University Press (1970), § 18. [link](https://doi.org/10.1515/9781400873173)
31. S. Straszewicz, Über exponierte Punkte abgeschlossener Punktmengen, Fund. Math. 24, 139–143 (1935). [link](https://doi.org/10.4064/fm-24-1-139-143)
32. J.-J. Moreau, Décomposition orthogonale d'un espace hilbertien selon deux cônes mutuellement polaires, C. R. Acad. Sci. Paris 255, 238–240 (1962); told again by J.-B. Hiriart-Urruty and P. Plazanet, Moreau's decomposition theorem revisited, Ann. Inst. H. Poincaré C, Anal. Non Linéaire S6, 325–338 (1989). [link](https://www.numdam.org/item/AIHPC_1989__S6__325_0/)
33. H. Barnum, J. Barrett, M. Leifer, A. Wilce, Cloning and broadcasting in generic probabilistic theories, arXiv:quant-ph/0611295 (2006), Lemma 3. [link](https://arxiv.org/abs/quant-ph/0611295)
34. J. Burkat, S. Strelchuk, M. Studziński, The power of Power-of-SWAP: postselected quantum computation with the exchange interaction, arXiv:2603.28527 (2026), second version. [link](https://arxiv.org/abs/2603.28527)
35. I. Marvian, H. Liu, A. Hulse, Rotationally invariant circuits: universality with the exchange interaction and two ancilla qubits, Phys. Rev. Lett. 132, 130201 (2024); arXiv:2202.01963. [link](https://arxiv.org/abs/2202.01963)
36. S. Massar, Undecidability of consistency of generalized probabilistic theories, Phys. Rev. A 114, 042201 (2026); arXiv:2603.07002. [link](https://arxiv.org/abs/2603.07002)
37. S. Massar, Undecidability of consistency of generalised probabilistic theories with a finite number of systems, arXiv:2612.38829 (23 December 2026). [link](https://arxiv.org/abs/2612.38829)
38. M. Ziman, V. Bužek, Open system dynamics of simple collision models, in: Quantum Dynamics and Information, World Scientific (2010), pp. 199–227; arXiv:1006.2794. [link](https://arxiv.org/abs/1006.2794)
39. G. Di Pietra, C. Marletto, Temporal witnesses of non-classicality and conservation laws, J. Phys. A: Math. Theor. 56, 265305 (2023); arXiv:2205.00198. [link](https://arxiv.org/abs/2205.00198)
40. S. Aaronson, Is quantum mechanics an island in theoryspace?, arXiv:quant-ph/0401062 (2004). [link](https://arxiv.org/abs/quant-ph/0401062)
41. D. Deutsch, A. Ekert, R. Lupacchini, Machines, logic and quantum physics, Bull. Symb. Logic 6, 265–283 (2000); arXiv:math/9911150. [link](https://arxiv.org/abs/math/9911150)
42. Ll. Masanes, M. P. Müller, D. Pérez-García, R. Augusiak, Entanglement and the three-dimensionality of the Bloch ball, J. Math. Phys. 55, 122203 (2014); arXiv:1111.4060. [link](https://arxiv.org/abs/1111.4060)
43. M. Krumm, M. P. Müller, Quantum computation is the unique reversible circuit model for which bits are balls, npj Quantum Inf. 5, 7 (2019); arXiv:1804.05736. [link](https://arxiv.org/abs/1804.05736)
44. J.-L. Brylinski, R. Brylinski, Universal quantum gates, in: R. K. Brylinski, G. Chen (eds.), Mathematics of Quantum Computation, Chapman & Hall/CRC (2002), chapter 4; arXiv:quant-ph/0108062. [link](https://arxiv.org/abs/quant-ph/0108062)
45. H. Arai, M. Hayashi, Pseudo standard entanglement structure cannot be distinguished from standard entanglement structure, New J. Phys. 25, 023009 (2023); arXiv:2203.07968. [link](https://arxiv.org/abs/2203.07968)
46. H. Barnum, A. Wilce, Local tomography and the Jordan structure of quantum theory, Found. Phys. 44, 192–212 (2014); arXiv:1202.4513. [link](https://arxiv.org/abs/1202.4513)
47. L. J. Dmello, X. Xu, M.-O. Renou, D. Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694 (2026). [link](https://arxiv.org/abs/2610.03694)
48. Y. Li, Quantum state spaces from a single reversible orbit on two copies, Zenodo preprint, 18 December 2026. [link](https://doi.org/10.5281/zenodo.25387475)
49. Y. Li, Quantum reconstruction without assuming an infinite orbit – a sharp boundary in real dimension seven, Zenodo preprint, 21 December 2026. [link](https://doi.org/10.5281/zenodo.25475318)
50. Y. Li, Quantum reconstruction from one elementary interaction, Zenodo preprint, 21 December 2026. [link](https://doi.org/10.5281/zenodo.25473599)
51. Y. Li, Energy conservation on overlapping bonds and the complex quantum state space, Zenodo preprint, 21 December 2026. [link](https://doi.org/10.5281/zenodo.25474975)
52. Y. Li, Quantum reconstruction from energy conservation and physical replacement, Zenodo preprint, 21 December 2026. [link](https://doi.org/10.5281/zenodo.25474251)
53. Y. Li, Quantum reconstruction from a clock, a swap and a replay test, Zenodo preprint, 21 December 2026. [link](https://doi.org/10.5281/zenodo.25472774)
54. K. Ono, S. Umekawa, Bayesian retrodiction singles out quantum theory, arXiv:2612.22818 (14 December 2026). [link](https://arxiv.org/abs/2612.22818)
55. J. Surace, Correlation without causation: quantum state spaces from Bayesian retrodiction, arXiv:2612.23175 (14 December 2026). [link](https://arxiv.org/abs/2612.23175)
56. X. Zhou, Reconstructing finite-dimensional quantum statistics from natural probabilistic postulates, arXiv:2612.32878 (20 December 2026). [link](https://arxiv.org/abs/2612.32878)
57. A. Streltsov, Quantum theory from correlations, arXiv:2612.41279 (24 December 2026). [link](https://arxiv.org/abs/2612.41279)
58. H. Arai, K. Ono, S. Umekawa, Entropic derivations of composition rule, spectrality, and quantum theory from intersubjective observables, arXiv:2612.11629 (7 December 2026). [link](https://arxiv.org/abs/2612.11629)
59. G. Marcellin, FCD-QM 1-D: Two-copy selection of complex quantum theory in Euclidean Jordan models, Zenodo preprint, 24 November 2026. [link](https://doi.org/10.5281/zenodo.24503810)
60. D. Bacon, J. Kempe, D. A. Lidar, K. B. Whaley, Universal fault-tolerant quantum computation on decoherence-free subspaces, Phys. Rev. Lett. 85, 1758–1761 (2000); arXiv:quant-ph/9909058. [link](https://arxiv.org/abs/quant-ph/9909058)
61. D. P. DiVincenzo, D. Bacon, J. Kempe, G. Burkard, K. B. Whaley, Universal quantum computation with the exchange interaction, Nature 408, 339–342 (2000); arXiv:quant-ph/0005116. [link](https://arxiv.org/abs/quant-ph/0005116)
62. S. Kimmel, C. Y.-Y. Lin, G. H. Low, M. Ozols, T. J. Yoder, Hamiltonian simulation with optimal sample complexity, npj Quantum Inf. 3, 13 (2017); arXiv:1608.00281. [link](https://arxiv.org/abs/1608.00281)
63. T. Rudolph, S. S. Virmani, A relational quantum computer using only two-qubit total spin measurement and an initial supply of highly mixed single-qubit states, New J. Phys. 7, 228 (2005); arXiv:quant-ph/0503151. [link](https://arxiv.org/abs/quant-ph/0503151)
64. S. Lloyd, M. Mohseni, P. Rebentrost, Quantum principal component analysis, Nature Phys. 10, 631–633 (2014); arXiv:1307.0401. [link](https://arxiv.org/abs/1307.0401)
65. E. C. G. Stueckelberg, Quantum theory in real Hilbert space, Helv. Phys. Acta 33, 727–752 (1960). [link](https://doi.org/10.5169/seals-113093)
66. E. M. Alfsen, F. W. Shultz, Orientation in operator algebras, Proc. Natl. Acad. Sci. USA 95, 6596–6601 (1998). [link](https://pmc.ncbi.nlm.nih.gov/articles/PMC22571/)
67. J. Carette, C. Heunen, R. Kaarsgaard, N. J. Ross, A. Sabry, Free quantum computing, Proc. Natl. Acad. Sci. USA 123(8), e2510881123 (2026); arXiv:2602.16927. [link](https://arxiv.org/abs/2602.16927)
68. A. Belenchia, G. M. D'Ariano, P. Perinotti, Universality of computation in real quantum theory, EPL 104, 20006 (2013); arXiv:1212.2648. [link](https://arxiv.org/abs/1212.2648)
69. Open Quantum Problems, no. 42: Reversible dynamics on composite systems (contacts: B. Dakić and M. Müller; 20 May 2017), IQOQI Vienna; the list was closed on 14 December 2026. [link](https://oqp.iqoqi.oeaw.ac.at/reversible-dynamics-on-composite-systems)
70. Counterexamples to Problem 42 (there called F12) by X. Wang (29 November 2026, issue 37), J.-H. Han (2 December, doi:10.5281/zenodo.24749553), J. Nistal (4 and 9 December, github.com/n1stal/conjecture-lab) and B. Liu (10 December, issue 117), on GitHub and Zenodo, not refereed. The page openquantumproblems.com/p/F12 lists these, but for Han's, and further notes. [link](https://github.com/jpbruneton/open_quantum_problems/issues/117)
71. S. W. Al-Safi, J. Richens, Reversibility and the structure of the local state space, New J. Phys. 17, 123001 (2015); arXiv:1508.03491. [link](https://arxiv.org/abs/1508.03491)
