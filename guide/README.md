# Where does the difference go?

Two coins sit on a table, heads on the left and tails on the right. Press a button twice and they must trade places. The button has no memory. It follows the same rule each time, whichever way the coins start.

**What should happen on the first press?**

Slide each coin halfway across the table? Then you could use the direction each coin is moving as a clue. In this puzzle the rule can use only the two faces. Each press must also keep the average number of heads unchanged.

Leave the coins alone twice and nothing happens. Swap them twice and you’re back where you started. Give them a fifty-fifty chance of swapping and you get the same mix of possibilities whichever coin started on the left. How could the next press tell which way to finish?

## Two different kinds of halfway

Try it with two quantum bits, or *qubits*. Prepare a fresh pair the same way each time. Stop after a chosen number of presses.

You have three yes-or-no tests called A, B and C. On some runs, try A on both sides. On separate runs, try B on the left and C on the right and record whether the two answers agree.

| Presses | Left says yes to A | Right says yes to A | B and C agree |
| ---: | ---: | ---: | ---: |
| 0 | 100% | 50% | 50% |
| 1 | 75% | 75% | 75% |
| 2 | 50% | 100% | 50% |
| 3 | 75% | 75% | 25% |
| 4 | 100% | 50% | 50% |

Compare presses **1 and 3**. Every test on either qubit alone gives the same odds at those two moments.

Now look at the last column. After one press the answers agree three times in four, on average. After three presses they agree only once in four. **The difference survives in the relationship between the answers.** The same button has two different situations to act on.

## What does the paper show?

Quantum physicists call this familiar operation the *square root of SWAP*. The paper turns the question around. If a system can do this trick, how much of quantum theory follows?

The button must work for any two independently prepared systems of the same kind. For each test, what one side gains in its chance of saying yes, the other must lose. The rule must give valid probabilities even in large groups.

Other assumptions matter too. Recording the answers together for every combination of individual tests must tell us everything about the group. We can prepare as many independent copies as we need. If a coin toss picks the starting point, the predictions must mix in the same proportions.

Under the paper’s assumptions, the possible states of one system and of groups match those of quantum systems with a finite number of levels. Every such quantum state can be approached as closely as desired.

Why nature would follow these rules is still open.

[Read the paper](https://chasefranz.com/projects/trading-places/) · [Try the button](https://chasefranz.com/projects/trading-places/guide/#trade-demo)

*This guide was written by Codex. Lean checked the formal proofs. The paper is a draft awaiting peer review.*
