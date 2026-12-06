[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.2 Bernoulli distribution)

**Depends on:** none

**Statement.**
A **Bernoulli** random variable is a two-point distribution. It is typically parameterized as

$$
    \begin{aligned}
    & ℙ[X=0]=1-p \cr
    & ℙ[X=1]=p .
    \end{aligned}
$$

The probability mass function is

$$
    \begin{aligned}
    \pi(x \mid p) & =p^{x}(1-p)^{1-x} \cr
    0 & \lt p\lt1 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: The probability mass function formula $\pi(x \mid p) = p^{x}(1-p)^{1-x}$ applies on the support $x \in \lbrace0, 1\rbrace$, extended by $\pi(x \mid p) = 0$ for $x \in ℝ \setminus \lbrace0, 1\rbrace$ (`ProbabilityTheory.bernoulliMeasure` in `Mathlib`, which replaces the deprecated `PMF.bernoulli`; Johnson, Kemp, and Kotz (2005, Chapter 3)). For $0 \lt p \lt 1$, $\pi(0 \mid p) = 1 - p \gt 0$, $\pi(1 \mid p) = p \gt 0$, and $\sum _ {x=0}^{1} \pi(x \mid p) = (1 - p) + p = 1$, with step-function CDF $F(x \mid p) = 0$ for $x \lt 0$, ${1} - p$ for $0 \le x \lt 1$, and ${1}$ for $x \ge 1$; under the convention $0^{0} = 1$, the formula also extends to the degenerate Dirac boundary cases $p = 0$ ($ℙ[X = 0] = 1$) and $p = 1$ ($ℙ[X = 1] = 1$). Conditional on covariates, this law underpins binary response econometrics in companion `hansen_2022_econometrics :: Definition (25.2 response probability)` and `hansen_2022_econometrics :: Result (25.2 regression representation of binary choice)`.

**Note.** Section 3.2 Bernoulli Distribution. Source passage: Ch_03/Ch_03.md, lines 18-34; manuscript p. 56.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Johnson, Norman L., Adrienne W. Kemp, and Samuel Kotz (2005): *Univariate Discrete Distributions*, Third Edition, Wiley. · [DOI 10.1002/0471715816](https://doi.org/10.1002/0471715816)
