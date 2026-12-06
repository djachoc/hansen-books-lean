[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.3 hourly wages)

**Depends on:** Definition 1.2

**Statement.**
The second example concerns wage rates in the United States. Take a randomly selected wage earner. Let $H$ be the event that their wage rate exceeds &#8203;\$25/hour and $L$ be the event that their wage rate is less than &#8203;\$25/hour. Again the structure is similar to a coin flip. We $\text{calculate}{ }^{3}$ that $ℙ[H]=0.31$ and $ℙ[L]=0.69$. To interpret this as a probability we can imagine surveying a random individual. Before the survey we know nothing about the individual. Their wage rate is uncertain and random.

**Note (addendum).** Mathematical completion: Defining $H = \lbrace\mathit{wage} \gt 25\rbrace$ and $L = \lbrace\mathit{wage} \lt 25\rbrace$ omits the boundary event $\lbrace\mathit{wage} = 25\rbrace$; for $\lbrace H, L\rbrace$ to partition $S$ so that $ℙ[H] + ℙ[L] = 1$, either the wage distribution has no point mass at ${25}$ ($ℙ[\mathit{wage} = 25] = 0$, as under a continuous wage density in companion `hansen_2022_econometrics :: Definition (2.2 probability distribution)`) or $L$ must be defined as the weak-inequality complement $H^{c} = \lbrace\mathit{wage} \le 25\rbrace$.

**Note.** Manuscript footnote 3 reads “Calculated from a sample of 50,742 U.S. wage earners in 2009.” Section 1.3 Probability Function. Source passage: Ch_01/Ch_01.md, lines 90-90; manuscript p. 4.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
