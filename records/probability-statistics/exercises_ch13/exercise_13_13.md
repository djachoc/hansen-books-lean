[Probability and Statistics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.13

**Depends on:** Definition 13.9, Definition 13.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.13** You design a statistical test of some hypothesis $ℍ _ {0}$ which has asymptotic size 5\% but you are unsure of the approximation in finite samples. You run a simulation experiment on your computer to check if the asymptotic distribution is a good approximation. You generate data which satisfies $ℍ _ {0}$. On each simulated sample, you compute the test. Out of $B=50$ independent trials you find 5 rejections and 45 acceptances.

(a) Based on the $B=50$ simulation trials, what is your estimate $\widehat{p}$ of $p$, the probability of rejection?

(b) Find the asymptotic distribution for $\sqrt{B}(\widehat{p}-p)$ as $B \rightarrow \infty$.

(c) Test the hypothesis that $p=0.05$ against $p \neq 0.05$. Does the simulation evidence support or reject the hypothesis that the size is $5 {\char"25}$?

**Hint (unverified, from source exercise, not a proof):**
Hint: $ℙ[\vert N(0,1)\vert \geq 1.96]=0.05$.

Hint: There may be more than one method to implement a test. That is okay. It is sufficient to describe one method.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume all $B$ Monte Carlo trials are independent **and identically distributed** replications generated from a single fixed null distribution $F _ {0}$ at a fixed finite sample size $n$ (so the rejection indicators are i.i.d. $\mathrm{Bernoulli}(p)$ with $p = ℙ _ {F _ {0}}[\text{Reject at sample size } n]$; compare `hansen_2022_econometrics :: Procedure (9.18 Monte Carlo simulation)` and `hansen_2022_econometrics :: Result (9.18 precision of simulated rejection probabilities)`), assume $p \in (0, 1)$ in part (b) so the asymptotic normal variance $p(1 - p)$ is strictly positive, and adopt significance level ${0.05}$ (using the asymptotic normal approximation suggested by the first hint) in part (c).

**Note.** Section 13.19 Exercises. Source passage: Ch_13/Ch_13.md, lines 828-834; manuscript p. 295.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
