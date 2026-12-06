[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.22

**Depends on:** Definition 5.5, Theorem 5.15, Theorem 5.13, Theorem 5.18

**Regime.** r-dimensional normal vector with mean μ and identity covariance. No additional moment condition is stated.

**Delivers.** Noncentral chi-square law for the squared norm, with noncentrality equal to the squared norm of μ.

**Statement.**
**Theorem 5.22** If $X \sim \mathrm{\nobreakspace N}\left(\mu, 𝑰 _ {r}\right)$ then $X^{\prime} X \sim \chi _ {r}^{2}(\lambda)$ where $\lambda=\mu^{\prime} \mu$.

**Referenced equations:**

$$
    f(x)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {r+2 i}(x), \quad x\gt0 \qquad (3.4)
$$

$$
    \begin{aligned}
    \int _ {0}^{\infty} \exp (t q) f(q) d q & =\int _ {0}^{\infty} \exp (t q) \frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}} q^{r / 2-1} \exp (-q / 2) d q \cr
    & =\int _ {0}^{\infty} \frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}} q^{r / 2-1} \exp (-q(1 / 2-t)) d q \cr
    & =\frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}}(1 / 2-t)^{-r / 2} \Gamma\left(\frac{r}{2}\right) \cr
    & =(1-2 t)^{-r / 2}, \qquad (3.6)
    \end{aligned}
$$

**Proof.**
As in the proof of Theorem 5.18 we verify that the MGF of $Q=X^{\prime} X$ when $X \sim\mathrm{N}\left(\mu, 𝑰 _ {r}\right)$ is equal to the MGF of the density function (3.4).

First, we calculate the MGF of $Q=X^{\prime} X$ when $X \sim \mathrm{\nobreakspace N}\left(\mu, 𝑰 _ {r}\right)$. Construct an orthonormal $r \times r$ matrix $𝑯=\left[𝒉 _ {1}, 𝑯 _ {2}\right]$ whose first column equals $𝒉 _ {1}=\mu\left(\mu^{\prime} \mu\right)^{-1 / 2}$. Note that $𝒉 _ {1}^{\prime} \mu=\lambda^{1 / 2}$ and $𝑯 _ {2}^{\prime} \mu=𝟎$. Define $Z=𝑯^{\prime} X \sim \mathrm{\nobreakspace N}\left(\mu^{\ast}, 𝑰 _ {q}\right)$ where

$$
    \boldsymbol{\mu}^{\ast}=𝑯^{\prime} \boldsymbol{\mu}=\binom{𝒉 _ {1}^{\prime} \mu}{𝑯 _ {2}^{\prime} \mu}=\binom{\lambda^{1 / 2}}{0} \begin{gathered}
    1 \cr
    r-1
    \end{gathered} .
$$

It follows that $Q=X^{\prime} X=Z^{\prime} Z=Z _ {1}^{2}+Z _ {2}^{\prime} Z _ {2}$ where $Z _ {1} \sim \mathrm{\nobreakspace N}\left(\lambda^{1 / 2}, 1\right)$ and $Z _ {2} \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {r-1}\right)$ are independent. Notice that $Z _ {2}^{\prime} Z _ {2} \sim \chi _ {r-1}^{2}$ so has MGF $(1-2 t)^{-(r-1) / 2}$ by (3.6). The MGF of $Z _ {1}^{2}$ is

$$
    \begin{aligned}
    𝔼\left[\exp \left(t Z _ {1}^{2}\right)\right] & =\int _ {-\infty}^{\infty} \exp \left(t x^{2}\right) \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{1}{2}(x-\sqrt{\lambda})^{2}\right) d x \cr
    & =\int _ {-\infty}^{\infty} \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{1}{2}\left(x^{2}(1-2 t)-2 x \sqrt{\lambda}+\lambda\right)\right) d x \cr
    & =(1-2 t)^{-1 / 2} \exp \left(-\frac{\lambda}{2}\right) \int _ {-\infty}^{\infty} \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{1}{2}\left(u^{2}-2 u \sqrt{\frac{\lambda}{1-2 t}}\right)\right) d u \cr
    & =(1-2 t)^{-1 / 2} \exp \left(-\frac{\lambda t}{1-2 t}\right) \int _ {-\infty}^{\infty} \frac{1}{\sqrt{2 \pi}} \exp \left(-\frac{1}{2}\left(u-\sqrt{\frac{\lambda}{1-2 t}}\right)^{2}\right) d u \cr
    & =(1-2 t)^{-1 / 2} \exp \left(-\frac{\lambda t}{1-2 t}\right)
    \end{aligned}
$$

where the third equality uses the change of variables $u=(1-2 t)^{1 / 2} x$. Thus the MGF of $Q=Z _ {1}^{2}+Z _ {2}^{\prime} Z _ {2}$ is

$$
    \begin{aligned}
    𝔼[\exp (t Q)] & =𝔼\left[\exp \left(t\left(Z _ {1}^{2}+Z _ {2}^{\prime} Z _ {2}\right)\right)\right] \cr
    & =𝔼\left[\exp \left(t Z _ {1}^{2}\right)\right] 𝔼\left[\exp \left(t Z _ {2}^{\prime} Z _ {2}\right)\right] \cr
    & =(1-2 t)^{-r / 2} \exp \left(-\frac{\lambda t}{1-2 t}\right) . \qquad (5.3)
    \end{aligned}
$$

Second, we calculate the MGF of (3.4). It equals

$$
    \begin{aligned}
    & \int _ {0}^{\infty} \exp (t x) \sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {r+2 i}(x) d x \cr
    & =\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} \int _ {0}^{\infty} \exp (t x) f _ {r+2 i}(x) d x \cr
    & =\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i}(1-2 t)^{-(r+2 i) / 2} \cr
    & =e^{-\lambda / 2}(1-2 t)^{-r / 2} \sum _ {i=0}^{\infty} \frac{1}{i!}\left(\frac{\lambda}{2(1-2 t)}\right)^{i} \cr
    & =e^{-\lambda / 2}(1-2 t)^{-r / 2} \exp \left(\frac{\lambda}{2(1-2 t)}\right) \cr
    & =(1-2 t)^{-r / 2} \exp \left(\frac{\lambda t}{1-2 t}\right) \qquad (5.4)
    \end{aligned}
$$

where the second equality uses (3.6), and the fourth uses the definition of the exponential function. We can see that (5.3) equals (5.4), verifying that (3.4) is the density of $Q$ as stated.

**Note (printed slip).** The proof defines $Z=𝑯^{\prime}X \sim \mathrm{N}(\mu^{\ast},𝑰 _ {q})$. Read $𝑰 _ {r}$: $𝑯$ is an orthonormal $r \times r$ matrix, and no $q$ appears in the theorem.

**Note (printed slip).** In the calculation of the MGF of $Z _ {1}^{2}$ the fourth and fifth lines print the factor $\exp\left(-\frac{\lambda t}{1-2t}\right)$, and (5.3) prints the same factor. The minus sign is wrong: completing the square gives $\exp\left(-\frac{\lambda}{2}\right)\exp\left(\frac{\lambda}{2(1-2t)}\right)=\exp\left(\frac{\lambda t}{1-2t}\right)$. Read $\exp\left(\frac{\lambda t}{1-2t}\right)$ in all three places. Then (5.3) is $(1-2t)^{-r/2}\exp\left(\frac{\lambda t}{1-2t}\right)$, which is what (5.4) prints, and the closing claim that (5.3) equals (5.4) holds; as printed the two expressions differ in the sign of the exponent.

**Note (addendum).** Mathematical completion: With the printed slips in the proof corrected ($\mathrm{N}(\mu^{\ast}, 𝑰 _ {q}) \mapsto \mathrm{N}(\mu^{\ast}, 𝑰 _ {r})$, and $\exp\bigl(-\frac{\lambda t}{1 - 2t}\bigr) \mapsto \exp\bigl(\frac{\lambda t}{1 - 2t}\bigr)$ in the fourth and fifth lines of the $𝔼[\exp(tZ _ {1}^{2})]$ display and in (5.3), since completing the square gives $-\frac{\lambda}{2} + \frac{\lambda}{2(1 - 2t)} = +\frac{\lambda t}{1 - 2t}$ matching (5.4)), four analytical steps and edge cases complete the proof for every integer $r \ge 1$ (`Definition (3.19 non-central chi-square distribution)`; Gupta and Nagar (1999, Theorem 7.8.1); Lütkepohl (2005, Definition (the noncentral chi-square and F distributions))): (1) *Case* $\mu = 𝟎$ ($\lambda = 0$): Forming $𝒉 _ {1} = \mu(\mu'\mu)^{-1/2}$ divides by zero when $\mu = 𝟎$; at $\mu = 𝟎$, `Theorem 5.18` directly gives $X'X \sim \chi _ {r}^{2} = \chi _ {r}^{2}(0)$ (matching (3.4) at $\lambda = 0$ under $0^{0} = 1$, where only $i = 0$ survives; `Result (3.19 central chi-square special case)`). (2) *Case* $r = 1$ *vs.* $r \ge 2$: When $r = 1$ and $\mu _ {1} \ne 0$, the $(r - 1)$-dimensional block $Z _ {2}$ is empty, and setting $Z _ {1} = \mathop{\mathrm{sgn}}\nolimits(\mu _ {1})X _ {1} \sim \mathrm{N}(\sqrt{\lambda}, 1)$ directly gives $Q = Z _ {1}^{2}$ with MGF $(1 - 2t)^{-1/2}\exp\bigl(\frac{\lambda t}{1 - 2t}\bigr)$; for $r \ge 2$ and $\mu \ne 𝟎$, extending $𝒉 _ {1} = \mu/\Vert\mu\Vert$ to an orthogonal matrix $𝑯 = [𝒉 _ {1}, 𝑯 _ {2}] \in ℝ^{r \times r}$ yields $Z = 𝑯'X \sim \mathrm{N}(\mu^{\ast}, 𝑰 _ {r})$ by `Theorem 5.15` with $Z _ {1} \perp Z _ {2}$ by `Theorem 5.13`. (3) *MGF domain* $t \lt 1/2$: Both the substitution $u = (1 - 2t)^{1/2}x$ and the series evaluation $\sum _ {i=0}^{\infty}\frac{1}{i!}\bigl(\frac{\lambda}{2(1 - 2t)}\bigr)^{i} = \exp\bigl(\frac{\lambda}{2(1 - 2t)}\bigr)$ require $t \lt 1/2$ ($1 - 2t \gt 0$; for $t \ge 1/2$ the MGF is $+\infty$). (4) *Tonelli interchange and Poisson-mixture structure*: Interchanging $\int _ {0}^{\infty}$ and $\sum _ {i=0}^{\infty}$ in (5.4) is justified by Tonelli's theorem for series of nonnegative measurable functions (Bass (2024, Theorem 11.3); equivalently `Theorem A.25` applied to the increasing partial sums), and equality of finite MGFs on $(-1/2, 1/2)$ yields $Q \sim \chi _ {r}^{2}(\lambda)$ by `Result (2.23 MGF characterizes the distribution)`. Conceptually, (3.4) represents $\chi _ {r}^{2}(\lambda)$ as a hierarchical **Poisson mixture of central chi-squares**: drawing $N \sim \mathrm{Poisson}(\lambda/2)$ with $ℙ(N = i) = e^{-\lambda/2}\frac{(\lambda/2)^{i}}{i!}$ and $Q \mid N = i \sim \chi _ {r + 2i}^{2}$ gives $𝔼[e^{tQ}] = 𝔼[(1 - 2t)^{-(r + 2N)/2}] = (1 - 2t)^{-r/2}\exp\bigl(\frac{\lambda t}{1 - 2t}\bigr)$, $𝔼[Q] = 𝔼[r + 2N] = r + \lambda$, and $\mathop{\mathrm{var}}\nolimits[Q] = 𝔼[2(r + 2N)] + \mathop{\mathrm{var}}\nolimits[r + 2N] = 2r + 4\lambda$ (`hansen_2022_econometrics :: Definition (28.32 non-central chi-square density expansion)`, `hansen_2022_econometrics :: Theorem 28.10`, `hansen_2022_econometrics :: Theorem 28.12`, `hansen_2022_econometrics :: Theorem 28.16`).

**Note.** Section 5.9 Chi-Square, t, F, and Cauchy Distributions. Source passage: Ch_05/Ch_05.md, lines 313-313; proof lines 639-685; manuscript p. 119.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L150-L168). Also: [`theorem_5_22_density`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L170-L181), [`theorem_5_22_part_a`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L128-L134), [`theorem_5_22_part_b`](../../../lean/Hansen_PSE/Ch05/QuadraticFormsAndRatios.lean#L136-L148)
