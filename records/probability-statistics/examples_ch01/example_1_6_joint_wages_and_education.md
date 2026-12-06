[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.6 joint wages and education)

**Depends on:** Example (1.3 hourly wages), Theorem 1.2

**Statement.**
Take two events $H$ and $C$. For concreteness, let $H$ be the event that an individual's wage exceeds &#8203;\$25/hour and let $C$ be the event that the individual has a college degree. We are interested in the probability of the joint event $H \cap C$. This is " $H$ and $C$ " or in words that the individual's wage exceeds &#8203;\$25/hour and they have a college degree. Previously we reported that $ℙ[H]=0.31$. We can similarly calculate that $ℙ[C]=0.36$. What about the joint event $H \cap C$ ?

From Theorem 1.2 we can deduce that $0 \leq ℙ[H \cap C] \leq 0.31$. (The upper bound is Bonferroni's inequality.) Thus from the knowledge of $ℙ[H]$ and $ℙ[C]$ alone we can bound the joint probability but not determine its value. It turns out that the $\text{actual}{ }^{4}$ probability is $ℙ[H \cap C]=0.19$.

From the three known probabilities and the properties of Theorem 1.2 we can calculate the probabilities of the various intersections. We display the results in the following chart. The four numbers in the central box are the probabilities of the joint events; for example 0.19 is the probability of both a high wage and a college degree. The largest of the four probabilities is 0.52: the joint event of a low wage and no college degree. The four probabilities sum to one as the events are a partition of the sample space. The sum of the probabilities in each column are reported in the bottom row: the probabilities of a college degree and no degree, respectively. The sums by row are reported in the right-most column: the probabilities of a high and low wage, respectively.

Joint Probabilities: Wages and Education

| &nbsp; | $C$ | $N$ | Any Education |
| :--- | :--- | :--- | :--- |
| $H$ | 0.19 | 0.12 | 0.31 |
| $L$ | 0.17 | 0.52 | 0.69 |
| Any Wage | 0.36 | 0.64 | 1.00 |

**Note (printed slip).** The text says of the bound $ℙ[H \cap C] \leq 0.31$ that “The upper bound is Bonferroni’s inequality.” Read the Monotone Probability Inequality (part 4 of Theorem 1.2): $H \cap C \subset H$ gives $ℙ[H \cap C] \leq ℙ[H]=0.31$. Bonferroni’s inequality (part 7) is a lower bound, which here is negative (${0.31}+0.36-1$) and so adds nothing to $ℙ[H \cap C] \geq 0$.

**Note (addendum).** Mathematical completion: Taking $L = H^{c}$ and $N = C^{c}$ on $(S, ℬ, ℙ)$ (for the companion continuous conditional-expectation analysis on the same 2009 CPS sample, see `hansen_2022_econometrics :: Example (2.5 education and wages)`), the sharp Fréchet–Hoeffding bounds on $ℙ[H \cap C]$ from $ℙ[H] = 0.31$ and $ℙ[C] = 0.36$ via axiom 1 of Definition 1.2 and parts 4 and 7 of Theorem 1.2 (cf. `hansen_2022_econometrics :: Result (Monotone Probability Inequality B.22)` and `hansen_2022_econometrics :: Result (Bonferroni's Inequality B.25)`) are $\max(0, ℙ[H] + ℙ[C] - 1) \le ℙ[H \cap C] \le \min(ℙ[H], ℙ[C])$, giving $[0, 0.31]$. Once $ℙ[H \cap C] = 0.19$ is observed, Theorem 1.1 and finite additivity uniquely determine the remaining table entries: $ℙ[L] = 1 - 0.31 = 0.69$, $ℙ[N] = 1 - 0.36 = 0.64$, $ℙ[H \cap N] = ℙ[H] - ℙ[H \cap C] = 0.31 - 0.19 = 0.12$, $ℙ[L \cap C] = ℙ[C] - ℙ[H \cap C] = 0.36 - 0.19 = 0.17$, and $ℙ[L \cap N] = ℙ[N] - ℙ[H \cap N] = 0.64 - 0.12 = 0.52$.

**Note.** The table uses L for low wage and N for no college degree, as described in its preceding paragraph. Manuscript footnote 4 reads “Calculated from the same sample of 50,742 U.S. wage earners in 2009.” Section 1.6 Joint Events. Source passage: Ch_01/Ch_01.md, lines 137-149; manuscript p. 5-6.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
