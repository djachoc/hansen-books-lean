[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.12

**Depends on:** Definition (6.18 normal sampling model), Theorem 6.11, Result (6.19 independence of residuals and sample mean), Definition (6.7 plug-in variance and standard deviation), Definition (6.13 bias-corrected variance estimator), Result (6.13 decomposition of the sample variance), Theorem 4.6, Theorem 3.2

**Regime.** i.i.d. univariate normal observations.

**Delivers.** Exact normal and chi-square laws for the sample mean and scaled sample variance, with independence.

**Statement.**
**Theorem 6.12** If $X _ {i}$ are i.i.d. $\mathrm{N}\left(\mu, \sigma^{2}\right)$ then

1. $\bar{X} _ {n} \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2} / n\right)$.
2. $\frac{n \widehat{\sigma}^{2}}{\sigma^{2}}=\frac{(n-1) s^{2}}{\sigma^{2}} \sim \chi _ {n-1}^{2}$.
3. The above two statistics are independent.

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\sigma}^{2} & =\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2}-\left(\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)\right)^{2} \cr
    & =\widetilde{\sigma}^{2}-\left(\bar{X} _ {n}-\mu\right)^{2}
    \end{aligned}
    \qquad (6.1)
$$

**Proof.**
Recall the variance estimator $s^{2}=(n-1)^{-1} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}$. We can write it (6.1) as

$$
    s^{2}=(n-1)^{-1} \sum _ {i-1}^{n}\left(X _ {i}-\mu\right)^{2}-\left(\bar{X} _ {n}-\mu\right)^{2} .
$$

Let $Z _ {i}=\left(X _ {i}-\mu\right) / \sigma$. Then

$$
    Q=\frac{(n-1) s^{2}}{\sigma^{2}}=\sum _ {i-1}^{n} Z _ {i}^{2}-n \bar{Z} _ {n}^{2}=Q _ {n}-Q _ {1},
$$

say, or $Q _ {n}=Q+Q _ {1}$. Since $Z _ {i}$ are i.i.d. $\mathrm{N}(0,1)$ then the sum of their squares $Q _ {n}$ is distributed $\chi _ {n}^{2}$, the chi-square distribution with $n$ degrees of freedom. Since $\sqrt{n} \bar{Z} _ {n} \sim \mathrm{\nobreakspace N}(0,1)$ then $n \bar{Z} _ {n}^{2} \sim \chi _ {1}^{2}$. The random variables $Q$ and $Q _ {1}$ are independent because $Q$ is a function only of the normal residuals while $Q _ {1}$ is a function only of $\bar{X} _ {n}$ and the two are independent.

We compute the MGF of $Q _ {n}=Q+Q _ {1}$ using Theorem 4.6 given the independence of $Q$ and $Q _ {1}$ to find

$$
    𝔼\left[\exp \left(t Q _ {n}\right)\right]=𝔼[\exp (t Q)] 𝔼\left[\exp \left(t Q _ {1}\right)\right] .
$$

This implies

$$
    𝔼[\exp (t Q)]=\frac{𝔼\left[\exp \left(t Q _ {n}\right)\right]}{𝔼\left[\exp \left(t Q _ {1}\right)\right]}=\frac{(1-2 t)^{-n / 2}}{(1-2 t)^{-1 / 2}}=(1-2 t)^{-(n-1) / 2} .
$$

The second equality uses the expression for the chi-square MGF from Theorem 3.2. The final term is the MGF of $\chi _ {n-1}^{2}$. This establishes that $Q$ is distributed as $\chi _ {n-1}^{2}$. Recall that $Q$ is independent of $\bar{X} _ {n}$ since $Q$ is a function only of the normal residuals.

**Note (printed slip).** In the derivation, the sums in the displays for s² and for Q are printed with the lower limit i−1; read i = 1.

**Note (printed slip).** The first display of the derivation prints s² = (n − 1)⁻¹ Σ (Xᵢ − μ)² − (X̄ₙ − μ)²; the last term needs the factor n/(n − 1), which is what equation (6.1) gives after multiplication by n/(n − 1) and what the next display, with n Z̄ₙ², uses.

**Note (addendum).** Mathematical completion: Omitted hypotheses: requires $n \ge 2$ and $\sigma^{2} \gt 0$ (at $n = 1$, $s^{2} = 0/0$ is undefined, $n\widehat{\sigma}^{2}/\sigma^{2} = 0$ identically, and $\chi _ {0}^{2}$ has zero degrees of freedom; when $\sigma^{2} = 0$, dividing by $\sigma^{2}$ is undefined; companion `hansen_2022_econometrics :: Theorem 5.7` at $k = 1$). In the MGF proof of part 2, note first that $Q _ {n} = \sum _ {i=1}^{n}Z _ {i}^{2} \sim \chi _ {n}^{2}$ and $Q _ {1} = (\sqrt{n}\bar{Z} _ {n})^{2} \sim \chi _ {1}^{2}$ follow from Theorem 5.18, and second that the chi-square MGF formula $(1 - 2t)^{-r/2}$ of Theorem 3.2 is finite only on $t \in (-\infty, \frac{1}{2})$ (for $t \ge \frac{1}{2}$ both numerator and denominator equal $+\infty$, making $\infty/\infty$ indeterminate). Restricting to $t \in (-\infty, \frac{1}{2})$, $0 \lt 𝔼[\exp(tQ _ {1})] = (1 - 2t)^{-1/2} \lt \infty$ and $𝔼[\exp(tQ _ {n})] = (1 - 2t)^{-n/2} \lt \infty$; since $Q \ge 0$ and $Q _ {1} \ge 0$ are independent by `Result (6.19 independence of residuals and sample mean)`, Theorem 4.6 shows $𝔼[\exp(tQ)]$ is finite on $(-\infty, \frac{1}{2})$ and equals $(1 - 2t)^{-(n-1)/2}$ on the open neighborhood $(-\frac{1}{2}, \frac{1}{2})$ of ${0}$, uniquely identifying $Q \sim \chi _ {n-1}^{2}$ by `Result (2.23 MGF characterizes the distribution)`. (Alternatively, without MGFs, choosing an $(n - 1) \times n$ Helmert block $𝑯 _ {2}$ with $𝑯 _ {2}𝟏 _ {n} = 𝟎$ and $𝑯 _ {2}𝑯 _ {2}^{\prime} = 𝑰 _ {n-1}$ via Horn and Johnson (2012, Theorem 4.1.5) and Gupta and Nagar (1999, Theorem 3.3.6) gives $U _ {(2)} = 𝑯 _ {2}Z \sim \mathrm{N}(𝟎, 𝑰 _ {n-1})$ independent of $\bar{Z} _ {n}$, and $Q = Z^{\prime}(𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}^{\prime})Z = Z^{\prime}𝑯 _ {2}^{\prime}𝑯 _ {2}Z = U _ {(2)}^{\prime}U _ {(2)} \sim \chi _ {n-1}^{2}$ directly by Theorem 5.18.)

**Note.** The section decomposes the sum of squared standardized observations and identifies the residual sum’s law by its moment generating function. The decomposition in (6.1) is referred to Exercise 6.8, which is UNVERIFIED as a posed exercise. Section 6.20 Normal Variance Estimation. Source passage: Ch_06/Ch_06.md, lines 808-812; proof lines 778-804; manuscript p. 145.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L1204-L1370)
