[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Result (17.4 expected kernel density estimate)

**Depends on:** Definition (17.3 kernel density estimator), Definition 17.1

**Regime.** i.i.d. observations with density f and a second-order kernel.

**Delivers.** Weighted-average representation of the mean and unbiasedness for a linear density over the smoothing window.

**Statement.**
Expression (17.3) shows that the expected value of $\widehat{f}(x)$ is a weighted average of the function $f(u)$ about the point $u=x$. When $f(x)$ is linear then $\widehat{f}(x)$ wil be unbiased for $f(x)$. In general, however, $\widehat{f}(x)$ is a biased estimator.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

**Proof.**
Since the kernel density estimator (17.2) is an average of i.i.d. observations its expectation is

$$
    𝔼[\widehat{f}(x)]=𝔼\left[\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\right]=𝔼\left[\frac{1}{h} K\left(\frac{X-x}{h}\right)\right] .
$$

At this point we may feel unsure if we can proceed further, as $K\left(\left(X _ {i}-x\right) / h\right)$ is a nonlinear function of the random variable $X _ {i}$. To make progress, we write the expectation as an explicit integral

$$
    =\int _ {-\infty}^{\infty} \frac{1}{h} K\left(\frac{v-x}{h}\right) f(v) d v .
$$

The next step is a trick. Make the change-of-variables $u=(v-x) / h$ so that the expression equals

$$
    \begin{aligned}
    & =\int _ {-\infty}^{\infty} K(u) f(x+h u) d u \cr
    & =f(x)+\int _ {-\infty}^{\infty} K(u)(f(x+h u)-f(x)) d u \qquad (17.3)
    \end{aligned}
$$

where the final equality uses Definition 17.1.3.

**Note (addendum).** Mathematical completion: Derivation of (17.3) requires $X _ 1, \dots, X _ n$ ($n \ge 1$) to share common marginal density $f$ (mutual independence is not needed for the finite-sum linearity of expectation in `Theorem A.17` and Bass (2024, Theorem 7.4)), $h \gt 0$, and $K$ satisfying items 1 and 3 of `Definition 17.1`: since $0 \le h^{-1}K((v - x)/h)f(v) \le (\bar{K}/h)f(v) \in L^1(ℝ)$, $𝔼[\widehat{f}(x)]$ is finite for every $x \in ℝ$ by `Definition 2.12`, and substituting $u = (v - x)/h$ ($dv = h\thinspace du$) yields $𝔼[\widehat{f}(x)] = (K _ h \ast f)(x) = \int _ {-\infty}^\infty K(u)f(x + hu)\thinspace du$ (cf. Tsybakov (2009, Definition 1.1)). Moreover, no valid probability density on $ℝ$ can be globally affine $f(v) = a + b v$ (since $f \ge 0$ everywhere on $ℝ$ forces $b = 0$ and $a \ge 0$, for which $\int _ {-\infty}^\infty a\thinspace dv \in \lbrace0, \infty\rbrace \ne 1$), so the statement \"When $f(x)$ is linear then $\widehat{f}(x)$ will be unbiased for $f(x)$\" must be understood locally: if $K$ has compact support $[-a _ K, a _ K]$ and $f(v) = a + b v$ throughout $[x - h a _ K, x + h a _ K]$, then $f(x + h u) - f(x) = b h u$ on $\mathop{\mathrm{supp}}\nolimits(K)$, and items 2 and 4 of `Definition 17.1` (`Theorem 2.16`) give $𝔼[\widehat{f}(x)] - f(x) = bh\int _ {-\infty}^\infty u K(u)\thinspace du = 0$ because $u K(u)$ is integrable and odd.

**Note.** The preceding argument writes the expectation as an integral and changes variables to obtain (17.3). Section 17.4 Bias of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 133-133; proof lines 110-131; manuscript p. 341.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L414-L451). Also: [`result_17_4_expected_kernel_density_estimate_kdeMeanAt_of_hasLaw`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L829-L860), [`result_17_4_expected_kernel_density_estimate_of_hasLaw`](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L862-L903)
