[Econometrics: records](../README.md) / [`ch19`](README.md)

### Theorem 19.7

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.11 nonparametric residuals and leave-one-out prediction errors), Definition (19.12 integrated mean-squared error), Definition (19.12 cross-validation criterion)

**Regime.** i.i.d. sample of size n with finite weighted error second moment sigma-bar^2 = E[e^2 w(X)] and integrable IMSE; inherited: Definition (19.1 nonparametric regression model), Definition (19.12 cross-validation criterion)

**Delivers.** exact finite-sample identity E[CV(h)] = sigma-bar^2 + IMSE\_{n-1}(h)

**Statement.**
**Theorem 19.7**

$$
    𝔼[\mathrm{CV}(h)]=\bar{\sigma}^{2}+\mathop{\mathrm{IMSE}}\nolimits _ {n-1}(h) \qquad (19.12)
$$

where $\bar{\sigma}^{2}=𝔼\left[e^{2} w(X)\right]$.

**Referenced equations:**

$$
    \mathop{\mathrm{CV}}\nolimits(h)=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}(h)^{2} w\left(X _ {i}\right) . \qquad (19.11)
$$

**Proof.**
Observe that $m\left(X _ {i}\right)-\widetilde{m} _ {-i}\left(X _ {i}, h\right)$ is a function only of $\left(X _ {1}, \ldots, X _ {n}\right)$ and $\left(e _ {1}, \ldots, e _ {n}\right)$ excluding $e _ {i}$, and is thus uncorrelated with $e _ {i}$. Since $\widetilde{e} _ {i}(h)=m\left(X _ {i}\right)-\widetilde{m} _ {-i}\left(X _ {i}, h\right)+e _ {i}$, then

$$
    \begin{aligned}
    𝔼[\mathop{\mathrm{CV}}\nolimits(h)] & =𝔼\left(\widetilde{e} _ {i}(h)^{2} w\left(X _ {i}\right)\right) \cr
    & =𝔼\left[e _ {i}^{2} w\left(X _ {i}\right)\right]+𝔼\left[\left(\widetilde{m} _ {-i}\left(X _ {i}, h\right)-m\left(X _ {i}\right)\right)^{2} w\left(X _ {i}\right)\right] \cr
    & +2 𝔼\left[\left(\widetilde{m} _ {-i}\left(X _ {i}, h\right)-m\left(X _ {i}\right)\right) w\left(X _ {i}\right) e _ {i}\right] \cr
    & =\bar{\sigma}^{2}+𝔼\left[\left(\widetilde{m} _ {-i}\left(X _ {i}, h\right)-m\left(X _ {i}\right)\right)^{2} w\left(X _ {i}\right)\right] .
    \end{aligned} \qquad (19.35)
$$

The second term is an expectation over the random variables $X _ {i}$ and $\widetilde{m} _ {-i}(x, h)$, which are independent as the second is not a function of the $i^{t h}$ observation. Thus taking the conditional expectation given the sample excluding the $i^{t h}$ observation, this is the expectation over $X _ {i}$ only, which is the integral with respect to its density

$$
    𝔼 _ {-i}\left[\left(\widetilde{m} _ {-i}\left(X _ {i}, h\right)-m\left(X _ {i}\right)\right)^{2} w\left(X _ {i}\right)\right]=\int\left(\widetilde{m} _ {-i}(x, h)-m(x)\right)^{2} f(x) w(x) d x .
$$

Taking the unconditional expecation yields

$$
    \begin{aligned}
    𝔼\left[\left(\widetilde{m} _ {-i}\left(X _ {i}, h\right)-m\left(X _ {i}\right)\right)^{2} w\left(X _ {i}\right)\right] & =𝔼\left[\int\left(\widetilde{m} _ {-i}(x, h)-m(x)\right)^{2} f(x) w(x) d x\right] \cr
    & =\mathop{\mathrm{IMSE}}\nolimits _ {n-1}(h)
    \end{aligned}
$$

where this is the IMSE of a sample of size $n-1$ as the estimator $\widetilde{m} _ {-i}$ uses $n-1$ observations. Combined with (19.35) we obtain (19.12), as desired.

**Note (addendum).** Mathematical completion (exact hypotheses and conditional-orthogonality step): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. ($n \ge 2$) with marginal density $f$ of $X _ {i}$, $𝔼[e _ {i} \mid X _ {i}] = 0$ a.s., $w : ℝ \to [0, \infty)$ is Borel measurable with $\bar{\sigma}^{2} = 𝔼[e^{2}w(X)] \lt \infty$, $\widetilde{m} _ {-i}(x, h) = T _ {n-1}(x, h; 𝒟 _ {-i})$ is a measurable estimator constructed symmetrically from the $(n - 1)$-observation subsample $𝒟 _ {-i} := ((Y _ {j}, X _ {j})) _ {j \ne i}$ (with a fixed measurable fallback on zero-denominator events), and $\mathop{\mathrm{IMSE}}\nolimits _ {n-1}(h) = \int _ {S}𝔼[(\widetilde{m} _ {-i}(x, h) - m(x))^{2}]f(x)w(x)\thinspace dx \lt \infty$. In (19.35), note that vanishing of the cross-term $2𝔼[(\widetilde{m} _ {-i}(X _ {i}, h) - m(X _ {i}))w(X _ {i})e _ {i}] = 0$ requires *more* than $e _ {i}$ being omitted from $\widetilde{m} _ {-i}$, because $(\widetilde{m} _ {-i}(X _ {i}, h) - m(X _ {i}))w(X _ {i})$ is a nonlinear function of $X _ {i}$ and $e _ {i}$ can depend on $X _ {i}$ (for instance via heteroskedasticity): if $𝔼[e _ {i}] = 0$ held unconditionally while $𝔼[e _ {i} \mid X _ {i}] \ne 0$, or if observations were dependent across $i$ as in clustered data (`Section 19.20`), this cross-term would fail to vanish and (19.12) would fail! Under mutual independence of $(Y _ {i}, X _ {i})$ and $𝒟 _ {-i}$ plus $𝔼[e _ {i} \mid X _ {i}] = 0$, we have $𝔼[e _ {i} \mid X _ {i}, 𝒟 _ {-i}] = 𝔼[e _ {i} \mid X _ {i}] = 0$ a.s.; since $w \ge 0$ and Cauchy–Schwarz give $𝔼\vert(\widetilde{m} _ {-i}(X _ {i}, h) - m(X _ {i}))w(X _ {i})e _ {i}\vert \le (𝔼[(\widetilde{m} _ {-i}(X _ {i}, h) - m(X _ {i}))^{2}w(X _ {i})])^{1/2}(𝔼[e _ {i}^{2}w(X _ {i})])^{1/2} = (\mathop{\mathrm{IMSE}}\nolimits _ {n-1}(h)\bar{\sigma}^{2})^{1/2} \lt \infty$, the Law of Iterated Expectations rigorously yields $𝔼[(\widetilde{m} _ {-i}(X _ {i}, h) - m(X _ {i}))w(X _ {i})𝔼[e _ {i} \mid X _ {i}, 𝒟 _ {-i}]] = 0$. Finally, because $X _ {i} \perp 𝒟 _ {-i}$ and $𝒟 _ {-i} \stackrel{d}{=} ((Y _ {1}, X _ {1}), \dots, (Y _ {n-1}, X _ {n-1}))$, Fubini–Tonelli on $ℙ _ {𝒟 _ {-i}} \otimes (f(x)\thinspace dx)$ gives $𝔼[(\widetilde{m} _ {-i}(X _ {i}, h) - m(X _ {i}))^{2}w(X _ {i})] = \int _ {S}𝔼[(\widehat{m} _ {n-1}(x, h) - m(x))^{2}]f(x)w(x)\thinspace dx = \mathop{\mathrm{IMSE}}\nolimits _ {n-1}(h)$ for each $i = 1, \dots, n$, and averaging over $i = 1, \dots, n$ proves (19.12).

**Note.** Section 19.12 Cross-Validation Bandwidth Selection. Source passage: Ch_19/Ch_19.md, lines 503-509; proof lines 1083-1109; manuscript p. 686.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/CrossValidation.lean#L35-L107)
