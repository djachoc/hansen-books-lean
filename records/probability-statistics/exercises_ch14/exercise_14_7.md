[Probability and Statistics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.7

**Depends on:** Definition 14.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.7** A friend suggests the following confidence interval for $\theta$. They draw a random number $U \sim U[0,1]$ and set

$$
    C=\left\lbrace\begin{array}{lll}
    ℝ & \text { if } & \mathrm{U} \leq 0.95 \cr
    \varnothing & \text { if } & U\gt0.05
    \end{array}\right\rbrace
$$

(a) What is the coverage probability of $C$?

(b) Is $C$ a good choice for a confidence interval? Explain.

**Note (printed slip).** The second case of the display is printed as $U\gt0.05$, which overlaps the first case $U\leq 0.95$, so that both sets are assigned when $0.05 \lt U \leq 0.95$. Read $U\gt0.95$, the complement of the first case.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the printed-slip correction ($U \gt 0.95$ in the second branch), assume $\theta \in ℝ$ and $U \sim \mathop{\mathrm{Uniform}}\nolimits[0, 1]$ is an auxiliary random variable defined on the underlying probability space (`hansen_2022_econometrics :: Example (5.10 uninformative confidence interval)`); note that $C$ takes values in $\lbrace ℝ, \varnothing\rbrace$ rather than finite closed intervals $[L, U]$ as in `Definition 14.1`, so $C$ is formally a randomized confidence set evaluated via $ℙ[\theta \in C]$ in `Definition 14.2`.

**Note.** Section 14.11 Exercises. Source passage: Ch_14/Ch_14.md, lines 370-381; manuscript p. 303-304.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
