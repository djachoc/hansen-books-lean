[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.12 uncorrelated random variables)

**Depends on:** Definition 4.12, Definition 4.13

**Statement.**
If $\mathop{\mathrm{cov}}\nolimits(X, Y)=0$ then $\mathop{\mathrm{corr}}\nolimits(X, Y)=0$ and it is typical to say that $X$ and $Y$ are **uncorrelated**.

**Note (addendum).** Mathematical completion: The primary definition of uncorrelatedness (for $X, Y$ with finite variances, or more generally $𝔼\vert X\vert, 𝔼\vert Y\vert, 𝔼\vert XY\vert \lt \infty$) is $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$; the implication $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0 \implies \mathop{\mathrm{corr}}\nolimits(X, Y) = 0$ holds when $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ and $\mathop{\mathrm{var}}\nolimits[Y] \gt 0$, whereas if $\mathop{\mathrm{var}}\nolimits[X] = 0$ or $\mathop{\mathrm{var}}\nolimits[Y] = 0$ (for example, when one variable is a constant as in `Exercise 4.10`), $X$ and $Y$ are still uncorrelated via $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ even though $\mathop{\mathrm{corr}}\nolimits(X, Y)$ is undefined. In econometric regression theory (`hansen_2022_econometrics :: Definition (2.8 mean independence)` and `hansen_2022_econometrics :: Result (2.18 projection error orthogonality)`), statistical independence ($X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$) strictly implies mean independence ($𝔼[Y \mid X] = 𝔼[Y]$ $ℙ$-a.s.; Davidson (1994, Corollary 10.23)), which strictly implies $\mathop{\mathrm{cov}}\nolimits(X, Y) = 0$ (Davidson (1994, Theorem 10.11)).

**Note.** Section 4.12 Covariance and Correlation. Source passage: Ch_04/Ch_04.md, lines 645-645; manuscript p. 92.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
