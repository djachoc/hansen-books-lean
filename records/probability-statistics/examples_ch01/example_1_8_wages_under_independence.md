[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.8 wages under independence)

**Depends on:** Definition 1.4, Example (1.6 joint wages and education), Example (1.7 wages given education)

**Statement.**
For example consider wage rates and college degrees. We have already shown that the conditional probability of a high wage is affected by a college degree, which demonstrates that the two events are dependent. What we now do is see what happens when we calculate the joint probabilities from the individual probabilities under the (false) assumption of independence. The results are shown in the following chart.

Joint Probabilities: Wages and Education

| &nbsp; | $C$ | $N$ | Any Education |
| :--- | :--- | :--- | :--- |
| $H$ | 0.11 | 0.20 | 0.31 |
| $L$ | 0.25 | 0.44 | 0.69 |
| Any Wage | 0.36 | 0.64 | 1.00 |

The entries in the central box are obtained by multiplication of the individual probabilities, i.e. $ℙ[H \cap C]=$ $0.31 \times 0.36=0.11$. What we see is that the diagonal entries are much smaller, and the off-diagonal entries are much larger, then the corresponding correct joint probabilities. In this example the joint events $H \cap C$ and $L \cap N$ occur more frequently than that predicted if wages and education were independent.

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 243-253; manuscript p. 8.
