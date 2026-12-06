[Econometrics: records](../README.md) / [`ch19`](../ch19.md) / part 4 of 6

### Definition (19.12 integrated mean-squared error)

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.8 AMSE and AIMSE)

**Statement.**
To be explicit about the dependence of the estimator on the bandwidth let us write an estimator of $m(x)$ with a given bandwidth $h$ as $\widehat{m}(x, h)$.

Ideally, we would like to select $h$ to minimize the **integrated mean-squared error (IMSE)** of $\widehat{m}(x, h)$ as a estimator of $m(x)$ :

$$
    \mathop{\mathrm{IMSE}}\nolimits _ {n}(h)=\int _ {S} 𝔼\left[(\widehat{m}(x, h)-m(x))^{2}\right] f(x) w(x) d x
$$

where $f(x)$ is the marginal density of $X$ and $w(x)$ is an integrable weight function. The weight $w(x)$ is the same as used in (19.5) and can be omitted when $X$ has bounded support.

**Referenced equations:**

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

**Note (addendum).** Mathematical completion: Assuming $(x, \omega) \mapsto \widehat{m}(x, h)(\omega)$ is jointly $ℬ(ℝ) \otimes ℱ$-measurable (with a deterministic fallback on zero-denominator events) and $w : S \to [0, \infty)$ is Borel measurable, Tonelli's theorem implies $\mathop{\mathrm{IMSE}}\nolimits _ {n}(h) = 𝔼\bigl[\int _ {S}(\widehat{m}(x, h) - m(x))^{2}f(x)w(x)\thinspace dx\bigr] \in [0, \infty]$. Note the finite-sample integrability distinction between Nadaraya–Watson and local linear regression (Härdle and Marron (1985); Seifert and Gasser (1996)): for Nadaraya–Watson with a strictly positive kernel ($K \gt 0$ on $ℝ$, e.g. Gaussian), convex-weight boundedness $\vert\widehat{m} _ {\mathrm{nw}}(x, h)\vert \le \max _ {1 \le i \le n}\vert Y _ {i}\vert$ ensures $𝔼[\widehat{m} _ {\mathrm{nw}}(x, h)^{2}] \le n𝔼[Y^{2}] \lt \infty$ whenever $𝔼[Y^{2}] \lt \infty$, so $\mathop{\mathrm{IMSE}}\nolimits _ {n}(h) \lt \infty$ holds for every $n \ge 1$ and $h \gt 0$ when $\Vert w\Vert _ {\infty} \lt \infty$; by contrast, for compactly supported $K$ (where $ℙ(\widehat{f}(x) = 0) \gt 0$) or unregularized local linear regression at very small sample sizes (where near-collinear local designs produce heavy inverse-determinant tails), exact finite-sample $𝔼[\widehat{m} _ {\mathrm{LL}}(x, h)^{2}]$ can be infinite unless small denominators/determinants are trimmed or regularized, which is why asymptotic theory analyzes conditional MSE given $𝑿$ or density-trimmed risk.

**Note.** Section 19.12 Cross-Validation Bandwidth Selection. Source passage: Ch_19/Ch_19.md, lines 477-485; manuscript p. 685.

**Note (references).** (1) Härdle, W. and J. S. Marron (1985), "Optimal bandwidth selection in nonparametric regression function estimation," The Annals of Statistics, 13(4), 1465-1481. · [DOI 10.1214/aos/1176349748](https://doi.org/10.1214/aos/1176349748) (2) Seifert, Burkhardt and Theo Gasser (1996): “Finite-sample variance of local polynomials: analysis and solutions,” *Journal of the American Statistical Association*, 91, 267-275. · [DOI 10.1080/01621459.1996.10476685](https://doi.org/10.1080/01621459.1996.10476685)

---

### Definition (19.12 cross-validation criterion)

**Depends on:** Definition (19.11 nonparametric residuals and leave-one-out prediction errors), Definition (19.12 integrated mean-squared error)

**Statement.**
The difference $\widehat{m}(x, h)-m(x)$ at $x=X _ {i}$ can be estimated by the leave-one-out prediction errors (19.10)

$$
    \widetilde{e} _ {i}(h)=Y _ {i}-\widetilde{m} _ {-i}\left(X _ {i}, h\right)
$$

where we are being explicit about the dependence on the bandwidth $h$. A reasonable estimator of $\mathop{\mathrm{IMSE}}\nolimits _ {n}(h)$ is the weighted average mean squared prediction errors

$$
    \mathop{\mathrm{CV}}\nolimits(h)=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}(h)^{2} w\left(X _ {i}\right) . \qquad (19.11)
$$

This function of $h$ is known as the **cross-validation criterion**. Once again, if $X$ has bounded support then the weights $w\left(X _ {i}\right)$ can be omitted and this is typically done in practice.

**Referenced equations:**

$$
    \widetilde{e} _ {i}=Y _ {i}-\widetilde{Y} _ {i} . \qquad (19.10)
$$

**Note (addendum).** Mathematical completion: By the rank-one leverage shortcut from `Definition (19.11 nonparametric residuals and leave-one-out prediction errors)`, whenever every observation satisfies $w _ {ii}(h) \lt 1$ (and $𝑴 _ {i}(h) \gt 0$), (19.11) admits the single-pass closed form $\mathrm{CV}(h) = \frac{1}{n}\sum _ {i=1}^{n}\frac{(Y _ {i} - \widehat{m}(X _ {i}, h))^{2}}{(1 - w _ {ii}(h))^{2}}w(X _ {i})$. For compactly supported kernels on $[-a, a]$ (such as Epanechnikov or Rectangular), if $h \le a^{-1}\min _ {j \ne i}\vert X _ {j} - X _ {i}\vert$ for some $i$ with $w(X _ {i}) \gt 0$, then $\sum _ {j \ne i} K((X _ {j} - X _ {i})/h) = 0$ ($w _ {i i}(h) = 1$) leaves $\widetilde{m} _ {-i}(X _ {i}, h)$ undefined unless $h$ is restricted above the isolation threshold $h _ {\ell} \gt a^{-1}\max _ {i : w(X _ {i}) \gt 0}\min _ {j \ne i}\vert X _ {j} - X _ {i}\vert$ (or a trimming weight $w(x) = \mathbb{1}\lbrace\xi _ {1} \le x \le \xi _ {2}\rbrace$ is used on a region where observations are dense and $\inf _ {x \in [\xi _ {1}, \xi _ {2}]} f(x) \gt 0$).

**Note.** Section 19.12 Cross-Validation Bandwidth Selection. Source passage: Ch_19/Ch_19.md, lines 487-499; manuscript p. 685-686.

---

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

---

### Definition (19.12 cross-validation bandwidth)

**Depends on:** Definition (19.12 cross-validation criterion)

**Statement.**
The cross-validation bandwidth $h _ {\mathrm{cv}}$ is the value which minimizes $\mathrm{CV}(h)$

$$
    h _ {\mathrm{cv}}=\underset{h \geq h _ {\ell}}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(h) \qquad (19.13)
$$

for some $h _ {\ell}\gt0$. The restriction $h \geq h _ {\ell}$ can be imposed so that $\mathop{\mathrm{CV}}\nolimits(h)$ is not evaluated over unreasonably small bandwidths.

There is not an explicit solution to the minimization problem (19.13), so it must be solved numerically. One method is grid search. Create a grid of values for $h$, e.g. $\left[h _ {1}, h _ {2}, \ldots, h _ {J}\right]$, evaluate $\mathrm{CV}\left(h _ {j}\right)$ for $j=1, \ldots, J$, and set

$$
    h _ {\mathrm{cv}}=\underset{h \in\left[h _ {1}, h _ {2}, \ldots, h _ {J}\right]}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(h) .
$$

**Note (addendum).** Mathematical completion (attainment and asymptotic optimality of $h _ {\mathrm{cv}}$): When $K$ is continuous with $K(0) \gt 0$ (e.g., Gaussian or Epanechnikov) and $w _ {ii}(h) \lt 1$ for all $h \ge h _ {\ell} \gt 0$, $h \mapsto \mathrm{CV}(h)$ is continuous on $[h _ {\ell}, \infty)$ and converges as $h \to \infty$ to the finite leave-one-out parametric limit ($n^{-1}\sum _ {i=1}^{n}(Y _ {i} - \bar{Y} _ {-i})^{2}w(X _ {i})$ for NW, or the linear OLS PRESS statistic for LL), so $\mathrm{CV}(h)$ extends continuously to the compactified interval $[h _ {\ell}, \infty]$ and always attains at least one global minimum $h _ {\mathrm{cv}} \in [h _ {\ell}, \infty]$ (note $\mathrm{CV}(h)$ is generally non-convex and can have multiple local minima, so golden-section search requires unimodality verification on a diagnostic grid). Beyond unbiased expectation (`Theorem 19.7`), Härdle and Marron (1985, Theorem 1) prove strong asymptotic optimality: if $w \ge 0$ is bounded and compactly supported with $\inf _ {x \in \mathop{\mathrm{supp}}\nolimits(w)} f(x) \gt 0$, $m$ and $f$ are Hölder continuous, $\sup _ {x}𝔼[\vert Y\vert^{k} \mid X = x] \lt \infty$ ($k \ge 1$), $K$ is Hölder continuous, and $h$ is searched over $H _ {n} = [\underline{h} _ {n}, \overline{h} _ {n}]$ with $C^{-1}n^{\delta - 1/d} \le \underline{h} _ {n} \lt \overline{h} _ {n} \le C n^{-\delta}$ (${\delta \gt 0}$), then $\frac{\int(\widehat{m}(x, h _ {\mathrm{cv}}) - m(x))^{2}f(x)w(x)\thinspace dx}{\inf _ {h \in H _ {n}}\int(\widehat{m}(x, h) - m(x))^{2}f(x)w(x)\thinspace dx} \overset{\mathrm{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} 1$ (and likewise for averaged and conditional MISE). Under $C^{2}$ smoothness with $\bar{B} \gt 0$ (`Li and Racine (2007, Theorem 2.3)`; `Härdle, Hall, and Marron (1988, Theorem 1)`), $n^{1/5}h _ {\mathrm{cv}} \xrightarrow{p} (R _ {K}\bar{\sigma}^{2}/(4\bar{B}))^{1/5}$ at $d = 1$, with slow relative convergence rate $(h _ {\mathrm{cv}} - h _ {0})/h _ {0} = O _ {p}(n^{-1/10})$ explaining the notable sample-to-sample variability of $h _ {\mathrm{cv}}$.

**Note.** When $\mathrm{CV}(h)$ is decreasing for large $h$ so that $h _ {\mathrm{cv}} = \infty$, the nonparametric estimator simplifies to its full-sample limit ($\bar{Y}$ for Nadaraya-Watson and full-sample linear OLS $\widehat{\alpha} + \widehat{\beta} x$ for local linear regression). Section 19.12 Cross-Validation Bandwidth Selection. Source passage: Ch_19/Ch_19.md, lines 515-527; manuscript p. 686.

**Note (references).** (1) Härdle, W. and J. S. Marron (1985), "Optimal bandwidth selection in nonparametric regression function estimation," The Annals of Statistics, 13(4), 1465-1481. · [DOI 10.1214/aos/1176349748](https://doi.org/10.1214/aos/1176349748) (2) Härdle, W., P. Hall and J. S. Marron (1988), "How far are automatically chosen regression smoothing parameters from their optimum?" Journal of the American Statistical Association, 83(401), 86-95. · [DOI 10.1080/01621459.1988.10478568](https://doi.org/10.1080/01621459.1988.10478568) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

---

### Theorem 19.8

**Depends on:** Assumption 19.1, Definition 19.1, Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Theorem 19.2, Definition (19.16 variance estimators and standard errors for kernel regression), hansen_2022_probabilitystatistics :: Theorem 17.6

**Regime.** i.i.d. sample; bounded second-order kernel K; inherited: Assumption 19.1, Definition 19.1

**Delivers.** pointwise consistency in probability of m_nw(x) and m_LL(x) for m(x)

**Statement.**
**Theorem 19.8** Under Assumption 19.1, $\widehat{m} _ {\mathrm{nw}}(x) \underset{p}{\longrightarrow} m(x)$ and $\widehat{m} _ {\mathrm{LL}}(x) \underset{p}{\longrightarrow} m(x)$.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{1}{n b} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{b}\right) \qquad (19.19)
$$

$$
    \widehat{b}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)\left(m\left(x _ {i}\right)-m(x)\right) . \qquad (19.28)
$$

$$
    \begin{aligned}
    𝔼[\widehat{b}(x)] & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)(m(X)-m(x))\right] \cr
    & =\int _ {-\infty}^{\infty} \frac{1}{h} K\left(\frac{v-x}{h}\right)(m(v)-m(x)) f(v) d v \cr
    & =\int _ {-\infty}^{\infty} K(u)(m(x+h u)-m(x)) f(x+h u) d u .
    \end{aligned} \qquad (19.29)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[\widehat{b}(x)] & =\frac{1}{n h^{2}} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)(m(X)-m(x))\right] \cr
    & \leq \frac{1}{n h^{2}} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2}(m(X)-m(x))^{2}\right] \cr
    & =\frac{1}{n h} \int _ {-\infty}^{\infty} K(u)^{2}(m(x+h u)-m(x))^{2} f(x+h u) d u \cr
    & =\frac{1}{n h} \int _ {-\infty}^{\infty} u^{2} K(u)^{2} d u\left(m^{\prime}(x)\right)^{2} f(x)\left(h^{2}+o(1)\right) \cr
    & \leq \frac{h}{n} \bar{K}\left(m^{\prime}(x)\right)^{2} f(x)+o\left(\frac{h}{n}\right) .
    \end{aligned} \qquad (19.33)
$$

**Proof.**
We can write the Nadaraya-Watson estimator as

$$
    \widehat{m} _ {\mathrm{nw}}(x)=m(x)+\frac{\widehat{b}(x)}{\widehat{f}(x)}+\frac{\widehat{g}(x)}{\widehat{f}(x)} \qquad (19.36)
$$

where $\widehat{f}(x)$ is the estimator (19.19), $\widehat{b}(x)$ is defined in (19.28), and

$$
    \widehat{g}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) e _ {i} . \qquad (19.37)
$$

Since $\widehat{f}(x) \underset{p}{\longrightarrow} f(x)\gt0$ by Theorem 17.6 of *Probability and Statistics for Economists*, the proof is completed by showing $\widehat{b}(x) \underset{p}{\longrightarrow} 0$ and $\widehat{g}(x) \underset{p}{\longrightarrow} 0$.

Take $\widehat{b}(x)$. From (19.29) and the continuity of $m(x)$ and $f(x)$

$$
    𝔼[\widehat{b}(x)]=\int _ {-\infty}^{\infty} K(u)(m(x+h u)-m(x)) f(x+h u) d u=o(1)
$$

as $h \rightarrow \infty$. From (19.33),

$$
    n h \mathop{\mathrm{var}}\nolimits[\widehat{b}(x)] \leq \int _ {-\infty}^{\infty} K(u)^{2}(m(x+h u)-m(x))^{2} f(x+h u) d u=o(1)
$$

as $h \rightarrow \infty$. Thus $\mathop{\mathrm{var}}\nolimits[\widehat{b}(x)] \longrightarrow 0$. By Markov's inequality we conclude $\widehat{b}(x) \xrightarrow{p} 0$.

Take $\widehat{g}(x)$. Since $\widehat{g}(x)$ is linear in $e _ {i}$ and $𝔼[e \mid X]=0$, we find $𝔼[\widehat{g}(x)]=0$. Since $\widehat{g}(x)$ is an average of independent random variables, the variance is smaller than the second moment, and the definition $\sigma^{2}(X)=𝔼\left[e^{2} \mid X\right]$

$$
    \begin{aligned}
    n h \mathop{\mathrm{var}}\nolimits[\widehat{g}(x)] & =\frac{1}{h} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right) e\right] \cr
    & \leq \frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} e^{2}\right] \cr
    & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} \sigma^{2}(X)\right] \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} \sigma^{2}(x+h u) f(x+h u) d u \cr
    & =R _ {K} \sigma^{2}(x) f(x)+o(1)
    \end{aligned} \qquad (19.38)
$$

because $\sigma^{2}(x)$ and $f(x)$ are continuous in $x$. Thus $\mathop{\mathrm{var}}\nolimits[\widehat{g}(x)] \longrightarrow 0$. By Markov's inequality we conclude $\widehat{g}(x) \underset{p}{\longrightarrow} 0$, completing the proof.

**Note (printed slip).** In the proof, the passages bounding $𝔼[\widehat{b}(x)]$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{b}(x)]$ both print 'as $h \rightarrow \infty$'; read 'as $h \rightarrow 0$'.

**Note (addendum).** Mathematical completion (unbounded-kernel tail hypothesis and omitted proof for $\widehat{m} _ {\mathrm{LL}}(x){}$): Under bounded kernel support $K(u) = 0$ for $\vert u\vert \gt a$ (Section 19.26), `Assumption 19.1` alone suffices with no global moment condition on $Y$, because for $h \le \delta/a$ only observations in $[x - \delta, x + \delta] \subset 𝒩$ receive nonzero weight, where $m$, $f$, and $\sigma^{2}$ are continuous and hence bounded (with $o(1)$ in $𝔼[\widehat{b}(x)]$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{b}(x)]$ as $h \to 0$, repairing the printed $h \to \infty$). However, if $K$ has unbounded support (such as the Gaussian kernel $K = \phi$), `Assumption 19.1` alone *without* global integrability $𝔼\vert Y\vert \lt \infty$ is false: take $X _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $e _ {i} \equiv 0$, $x = 0$, $h = n^{-1/5}$, $K = \phi$, and $m \in C^{\infty}(ℝ)$ vanishing on $[-1, 1]$ ($m(0) = 0$) with $m(v) = \exp(e^{v^{2}})$ for $\vert v\vert \ge 2$; on $\lbrace\sqrt{\log n} \le \max _ {1 \le i \le n}\vert X _ {i}\vert \le 2\sqrt{\log n}\rbrace$ (an event of probability ${1} - o(1){}$), the extreme observation contributes $\ge (2\pi)^{-1/2}n^{-4/5}\exp(n - 2(\log n)n^{2/5}) \to +\infty$ to the numerator while $\widehat{f}(0) \xrightarrow{p} (2\pi)^{-1/2}$, so $\widehat{m} _ {\mathrm{nw}}(0) \xrightarrow{p} +\infty \ne 0$. Conversely, once $𝔼\vert Y\vert \lt \infty$ (`Integrable Y`, already implicit in $m(X) = 𝔼[Y \mid X]$) and $\lim _ {\vert u\vert\to\infty}\vert u\vert^{r+1}K(u) = 0$ ($r = 0$ for NW; $r = 0, 1, 2$ for LL, which holds for $K = \phi$), fixing ${\delta \gt 0}$ with $[x - \delta, x + \delta] \subset 𝒩$ bounds every outer tail sum by $\bigl\vert(nh)^{-1}\sum _ {\vert X _ {i}-x\vert \gt \delta} U _ {i}^{r}K(U _ {i})Y _ {i}\bigr\vert \le \delta^{-(r+1)}(\sup _ {\vert u\vert \gt \delta/h}\vert u\vert^{r+1}K(u))\bigl(n^{-1}\sum _ {i=1}^{n}\vert Y _ {i}\vert\bigr) = o(1)O _ {p}(1) = o _ {p}(1)$ via `Theorem 6.1`, reducing unbounded kernels directly to the $[x - \delta, x + \delta]$ case! *Omitted derivative-free proof of* $\widehat{m} _ {\mathrm{LL}}(x) \xrightarrow{p} m(x)$: Set $𝑨 _ {h} = \mathop{\mathrm{diag}}\nolimits(1, h)$ and $U _ {i} = (X _ {i} - x)/h$. As proved in `Theorem 19.2`, under `Assumption 19.1` and `Definition 19.1` alone, $𝑺 _ {n} = (nh)^{-1}𝑨 _ {h}^{-1}𝒁^{\prime}𝑲𝒁𝑨 _ {h}^{-1} \xrightarrow{p} f(x)\mathop{\mathrm{diag}}\nolimits(1, \kappa _ {2}(K)) \gt 0$ ($\kappa _ {2}(K) = \int u^{2}K(u)\thinspace du \gt 0$), so $ℙ(\det 𝑺 _ {n} \gt 0) \to 1$. On $\lbrace\det 𝑺 _ {n} \gt 0\rbrace$, since $(𝒁^{\prime}𝑲𝒁)^{-1}𝒁^{\prime}𝑲𝒁(m(x)e _ {1}) = m(x)e _ {1}$, we have $\widehat{m} _ {\mathrm{LL}}(x) - m(x) = e _ {1}^{\prime}𝑺 _ {n}^{-1}(\widehat{𝒃} _ {\mathrm{LL}}(x) + \widehat{𝒈} _ {\mathrm{LL}}(x))$ where $\widehat{b} _ {\mathrm{LL},j}(x) := (nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{j}K(U _ {i})(m(X _ {i}) - m(x))$ and $\widehat{g} _ {\mathrm{LL},j}(x) := (nh)^{-1}\sum _ {i=1}^{n} U _ {i}^{j}K(U _ {i})e _ {i}$ ($j = 0, 1$). Truncating to $\vert X _ {i} - x\vert \le \delta$ if needed, continuity of $m$ and $f$ at $x$ gives $\vert 𝔼[\widehat{b} _ {\mathrm{LL},j}(x)]\vert \le \int \vert u\vert^{j}K(u)\vert m(x + hu) - m(x)\vert f(x + hu)\thinspace du \to 0$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{b} _ {\mathrm{LL},j}(x)] \le \int u^{2j}K(u)^{2}(m(x + hu) - m(x))^{2}f(x + hu)\thinspace du \to 0$, while $𝔼[\widehat{g} _ {\mathrm{LL},j}(x)] = 0$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{g} _ {\mathrm{LL},j}(x)] \le \int u^{2j}K(u)^{2}\sigma^{2}(x + hu)f(x + hu)\thinspace du = O(1)$, whence $\mathop{\mathrm{var}}\nolimits[\widehat{g} _ {\mathrm{LL},j}(x)] = O((nh)^{-1}) \to 0$. Markov's inequality yields $\widehat{𝒃} _ {\mathrm{LL}}(x) \xrightarrow{p} 𝟎$ and $\widehat{𝒈} _ {\mathrm{LL}}(x) \xrightarrow{p} 𝟎$, and `Theorem 6.6` gives $\widehat{m} _ {\mathrm{LL}}(x) - m(x) \xrightarrow{p} 0$ with no differentiability beyond continuity of $m$, $f$, and $\sigma^{2}$ near $x$.

**Note.** Section 19.26 proves consistency for the Nadaraya-Watson estimator under the bounded-support kernel assumption stated at the start of Section 19.26. For the local linear estimator, the text after the theorem refers to Fan and Gijbels (1996). Section 19.13 Asymptotic Distribution. Source passage: Ch_19/Ch_19.md, lines 548-548; proof lines 1111-1151; manuscript p. 687.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/InteriorLimits.lean#L95-L163)

---

### Theorem 19.9

**Depends on:** Assumption 19.1, Definition 19.1, Definition 19.2, Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Theorem 19.1, Theorem 19.2, Theorem 19.8, hansen_2022_probabilitystatistics :: Theorem 17.6, Theorem 6.4

**Regime.** i.i.d. sample; normalized bounded-support kernel K; m''(x) and f'(x) continuous in neighborhood of x; E[&#124;e&#124;^r &#124; X = x] <= sigma-bar < infinity for some r > 2; n h^5 = O(1); inherited: Assumption 19.1, Definition 19.1, Definition 19.2

**Delivers.** asymptotic normality sqrt(nh)(m-hat(x) - m(x) - h^2 B(x)) ->\_d N(0, R_K sigma^2(x) / f(x)) for Nadaraya-Watson and local linear estimators

**Statement.**
**Theorem 19.9** Suppose Assumption 19.1 holds. Assume in addition that $m^{\prime \prime}(x)$ and $f^{\prime}(x)$ are continuous in $𝒩$, that for some $r\gt2$ and $x \in 𝒩$,

$$
    𝔼\left[\vert e\vert^{r} \mid X=x\right] \leq \bar{\sigma}\lt\infty, \qquad (19.14)
$$

and

$$
    n h^{5}=O(1) . \qquad (19.15)
$$

Then

$$
    \sqrt{n h}\left(\widehat{m} _ {\mathrm{nw}}(x)-m(x)-h^{2} B _ {\mathrm{nw}}(x)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{R _ {K} \sigma^{2}(x)}{f(x)}\right) . \qquad (19.16)
$$

Similarly,

$$
    \sqrt{n h}\left(\widehat{m} _ {\mathrm{LL}}(x)-m(x)-h^{2} B _ {\mathrm{LL}}(x)\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, \frac{R _ {K} \sigma^{2}(x)}{f(x)}\right) .
$$

**Referenced equations:**

$$
    \frac{\widehat{b}(x)}{\widehat{f}(x)}=h^{2} B _ {\mathrm{nw}}(x)+o _ {p}\left(h^{2}\right)+O _ {p}\left(\sqrt{\frac{h}{n}}\right) . \qquad (19.34)
$$

$$
    \widehat{m} _ {\mathrm{nw}}(x)=m(x)+\frac{\widehat{b}(x)}{\widehat{f}(x)}+\frac{\widehat{g}(x)}{\widehat{f}(x)} \qquad (19.36)
$$

$$
    \begin{aligned}
    n h \mathop{\mathrm{var}}\nolimits[\widehat{g}(x)] & =\frac{1}{h} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right) e\right] \cr
    & \leq \frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} e^{2}\right] \cr
    & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} \sigma^{2}(X)\right] \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} \sigma^{2}(x+h u) f(x+h u) d u \cr
    & =R _ {K} \sigma^{2}(x) f(x)+o(1)
    \end{aligned} \qquad (19.38)
$$

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\nu _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[\left\Vert Y _ {n i}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert Y _ {n i}\right\Vert^{2} \geq \epsilon \nu _ {n}^{2}\right\rbrace\right]=0 . \qquad (6.2)
$$

**Proof.**
From (19.36), Theorem 17.6 of *Probability and Statistics for Economists*, and (19.34) we have

$$
    \begin{aligned}
    \sqrt{n h}\left(\widehat{m} _ {\mathrm{nw}}(x)-m(x)-h^{2} B _ {\mathrm{nw}}(x)\right) & =\sqrt{n h}\left(\frac{\widehat{g}(x)}{\widehat{f}(x)}\right)+\sqrt{n h}\left(\frac{\widehat{b}(x)}{\widehat{f}(x)}-h^{2} B _ {\mathrm{nw}}(x)\right) \cr
    & =\sqrt{n h}\left(\frac{\widehat{g}(x)}{f(x)}\right)\left(1+o _ {p}(1)\right)+\sqrt{n h}\left(o _ {p}\left(h^{2}\right)+O _ {p}\left(\sqrt{\frac{h}{n}}\right)\right) \cr
    & =\sqrt{n h}\left(\frac{\widehat{g}(x)}{f(x)}\right)\left(1+o _ {p}(1)\right)+\left(o _ {p}\left(\sqrt{n h^{5}}\right)+O _ {p}(h)\right) \cr
    & =\sqrt{n h}\left(\frac{\widehat{g}(x)}{f(x)}\right)+o _ {p}(1)
    \end{aligned}
$$

where the final equality holds because $\sqrt{n h} \widehat{g}(x)=O _ {p}(1)$ by (19.38) and the assumption $n h^{5}=O(1)$. The proof is completed by showing $\sqrt{n h} \widehat{g}(x) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, R _ {K} \sigma^{2}(x) f(x)\right)$.

Define $Y _ {n i}=h^{-1 / 2} K\left(\frac{X _ {i}-x}{h}\right) e _ {i}$ which are independent and mean zero. We can write $\sqrt{n h} \widehat{g}(x)=\sqrt{n} \bar{Y}$ as a standardized sample average. We verify the conditions for the Lindeberg CLT (Theorem 6.4). In the notation of Theorem 6.4, set $\bar{\sigma} _ {n}^{2}=\mathop{\mathrm{var}}\nolimits[\sqrt{n} \bar{Y}] \rightarrow R _ {K} f(x) \sigma^{2}(x)$ as $h \rightarrow 0$. The CLT holds if we can verify the Lindeberg condition.

This is an advanced calculation and will not interest most readers. It is provided for those interested in a complete derivation.

Fix ${\epsilon\gt0}$ and ${\delta\gt0}$. Since $K(u)$ is bounded we can write $K(u) \leq \bar{K}$. Let $n h$ be sufficiently large so that

$$
    \left(\frac{\epsilon n h}{\bar{K}^{2}}\right)^{(r-2) / 2} \geq \frac{\bar{\sigma}}{\delta} .
$$

The conditional moment bound (19.14) implies that for $x \in 𝒩$,

$$
    \begin{aligned}
    𝔼\left[\left.e^{2} \mathbb{1}\left\lbrace e^{2}\gt\frac{\epsilon n h}{\bar{K}^{2}}\right\rbrace \right\rvert\thinspace X=x\right] & =𝔼\left[\left.\frac{\vert e\vert^{r}}{\vert e\vert^{r-2}} \mathbb{1}\left\lbrace e^{2}\gt\frac{\epsilon n h}{\bar{K}^{2}}\right\rbrace \right\rvert\thinspace X=x\right] \cr
    & \leq 𝔼\left[\left.\frac{\vert e\vert^{r}}{\left(\epsilon n h / \bar{K}^{2}\right)^{(r-2) / 2}} \right\rvert\thinspace X=x\right] \cr
    & \leq \delta .
    \end{aligned}
$$

Since $Y _ {n i}^{2} \leq h^{-1} \bar{K}^{2} e _ {i}^{2}$ we find

$$
    \begin{aligned}
    𝔼\left[Y _ {n i}^{2} \mathbb{1}\left\lbrace Y _ {n i}^{2}\gt\epsilon n\right\rbrace\right] & \leq \frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} e^{2} \mathbb{1}\left\lbrace e^{2}\gt\frac{\epsilon n h}{\bar{K}^{2}}\right\rbrace\right] \cr
    & =\frac{1}{h} 𝔼\left[K\left(\frac{X-x}{h}\right)^{2} 𝔼\left(\left.e^{2} \mathbb{1}\left\lbrace e^{2}\gt\frac{\epsilon n h}{\bar{K}^{2}}\right\rbrace \right\rvert\thinspace X\right)\right] \cr
    & =\int _ {-\infty}^{\infty} K(u)^{2} 𝔼\left[e^{2} \mathbb{1}\left\lbrace e^{2}\gt\epsilon n h / \bar{K}^{2}\right\rbrace \mid X=x+h u\right] f(x+h u) d u \cr
    & \leq \delta \int _ {-\infty}^{\infty} K(u)^{2} f(x+h u) d u \cr
    & =\delta R _ {K} f(x)+o(1) \cr
    & =o(1)
    \end{aligned}
$$

because $\delta$ is arbitrary. This is the Lindeberg condition (6.2). The Lindeberg CLT (Theorem 6.4) shows that

$$
    \sqrt{n h} \widehat{g}(x)=\sqrt{n} \bar{Y} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, R _ {K} \sigma^{2}(x) f(x)\right) .
$$

This completes the proof.

**Note (addendum).** Mathematical completion (uniform moment quantifier, Lindeberg/Lyapunov normalization, and omitted proof for $\widehat{m} _ {\mathrm{LL}}(x){}$): Three points make the statement and proof fully rigorous, followed by the omitted local linear derivation: (1) *Uniformity of (19.14) on* $𝒩$: Read "for some $r \gt 2$ and $x \in 𝒩$" as the uniform neighborhood bound $\sup _ {v \in 𝒩}𝔼[\vert e\vert^{r} \mid X = v] \le \bar{\sigma} \lt \infty$ for some $r \gt 2$ (which the proof invokes at $v = x + hu \in 𝒩$); boundedness at the single point $x$ (or even $\sigma^{2}(v) \equiv 1$ everywhere) does not suffice—for $X \sim U[-1, 1]$, $m \equiv 0$, $x = 0$, $h = n^{-1/5}$, compactly supported $K$, and $e \mid X = v$ equal to $\pm \vert v\vert^{-3}$ with probability $\vert v\vert^{6}/2$ each and ${0}$ otherwise ($0 \lt \vert v\vert \lt 1$), $\sigma^{2}(v) \equiv 1$ is $C^{\infty}$, yet $ℙ(e _ {i} = 0 \text{ for all } \vert X _ {i}\vert \le ah) = 1 - O(nh^{7}) \to 1$, so $\sqrt{nh}\widehat{m}(0) \xrightarrow{p} 0 \ne \mathrm{N}(0, R _ {K}/f(0))$ (Li and Racine (2007, Chapter 2)). (2) *Exact Lindeberg/Lyapunov normalization in `Theorem 6.4`*: In `Theorem 6.4`, $\nu _ {n}^{2} = \sum _ {i=1}^{n}\mathop{\mathrm{var}}\nolimits[Y _ {ni}] = n(R _ {K}\sigma^{2}(x)f(x) + o(1))$ requires $\sigma^{2}(x) \gt 0$ so that $\nu _ {n}^{2} \gt 0$ for large $n$; for any ${\epsilon \gt 0}$, setting $\epsilon' := \frac{1}{2}\epsilon R _ {K}\sigma^{2}(x)f(x) \gt 0$ gives $\epsilon\nu _ {n}^{2} \ge \epsilon' n$ eventually, so $\nu _ {n}^{-2}\sum _ {i=1}^{n}𝔼[Y _ {ni}^{2}\mathbb{1}\lbrace Y _ {ni}^{2} \ge \epsilon\nu _ {n}^{2}\rbrace] \le (R _ {K}\sigma^{2}(x)f(x)/2)^{-1}𝔼[Y _ {n1}^{2}\mathbb{1}\lbrace Y _ {n1}^{2} \gt \epsilon' n\rbrace] \to 0$ (alternatively, under (19.14) the Lyapunov ratio satisfies $\nu _ {n}^{-r}\sum _ {i=1}^{n}𝔼\vert Y _ {ni}\vert^{r} = O((nh)^{-(r-2)/2}) \to 0$ directly), and `Theorem 6.4` plus `Theorem 6.7` yield $\sqrt{nh}\widehat{g}(x) = (n^{-1}\nu _ {n}^{2})^{1/2}(\nu _ {n}^{-1}\sum _ {i=1}^{n} Y _ {ni}) \xrightarrow{d} \mathrm{N}(0, R _ {K}\sigma^{2}(x)f(x))$; if $\sigma^{2}(x) = 0$, (19.38) gives $\mathop{\mathrm{var}}\nolimits[\sqrt{nh}\widehat{g}(x)] \to 0$, so $\sqrt{nh}\widehat{g}(x) \xrightarrow{p} 0$, matching the degenerate $\mathrm{N}(0, 0)$ limit. (For unbounded kernels like $K = \phi$, assume $𝔼\vert Y\vert \lt \infty$ and $\lim _ {\vert u\vert\to\infty}\vert u\vert^{4}K(u) = 0$.) (3) *Omitted proof for* $\widehat{m} _ {\mathrm{LL}}(x)$ (Fan and Gijbels (1996); Li and Racine (2007, Theorem 2.7)): Using the notation of `Theorem 19.1` and `Theorem 19.8` on $\lbrace\det 𝑺 _ {n} \gt 0\rbrace$ ($ℙ \to 1$), write $\sqrt{nh}(\widehat{m} _ {\mathrm{LL}}(x) - m(x) - h^{2}B _ {\mathrm{LL}}(x)) = \sqrt{nh}(𝔼[\widehat{m} _ {\mathrm{LL}}(x) \mid 𝑿] - m(x) - h^{2}B _ {\mathrm{LL}}(x)) + \sqrt{nh}\thinspace e _ {1}^{\prime}𝑺 _ {n}^{-1}\widehat{𝒈} _ {\mathrm{LL}}(x)$. By Part 2 of `Theorem 19.1` and $n h^{5} = O(1)$, the first term is $\sqrt{nh}(o _ {p}(h^{2}) + O _ {p}(h^{3/2}/\sqrt{n})) = o _ {p}(\sqrt{nh^{5}}) + O _ {p}(h^{2}) = o _ {p}(1)$. In the second term, $\widehat{𝒈} _ {\mathrm{LL}}(x) = (\widehat{g}(x), \widehat{g} _ {1}(x))^{\prime}$ where $\widehat{g} _ {1}(x) = (nh)^{-1}\sum _ {i=1}^{n} U _ {i}K(U _ {i})e _ {i}$ has mean ${0}$ and $nh\mathop{\mathrm{var}}\nolimits[\widehat{g} _ {1}(x)] = \sigma^{2}(x)f(x)\int u^{2}K(u)^{2}\thinspace du + o(1)$, so $\sqrt{nh}\widehat{g} _ {1}(x) = O _ {p}(1)$; meanwhile $𝑺 _ {n} \xrightarrow{p} f(x)𝑰 _ {2}$ implies $e _ {1}^{\prime}𝑺 _ {n}^{-1} = (f(x)^{-1} + o _ {p}(1),\thinspace o _ {p}(1))$. Hence $\sqrt{nh}\thinspace e _ {1}^{\prime}𝑺 _ {n}^{-1}\widehat{𝒈} _ {\mathrm{LL}}(x) = f(x)^{-1}\sqrt{nh}\widehat{g}(x) + o _ {p}(1)\sqrt{nh}\widehat{g}(x) + o _ {p}(1)\sqrt{nh}\widehat{g} _ {1}(x) = f(x)^{-1}\sqrt{nh}\widehat{g}(x) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, R _ {K}\sigma^{2}(x)/f(x))$ by the NW CLT for $\sqrt{nh}\widehat{g}(x)$ and `Theorem 6.7`. Footnote 6's weakened bandwidth condition should read $n h^{9} = o(1)$, not $n h^{9} = O(1)$: with $m^{(4)}$ and $f^{(3)}$ continuous and $K$ symmetric, the bias remainder after $h^{2}B(x)$ is $O(h^{4})$, so $\sqrt{nh}\thinspace O(h^{4}) = O(\sqrt{nh^{9}})$ vanishes only when $nh^{9} \to 0$; under $n h^{9} = O(1)$ alone the centring must also include the $h^{4}$ bias term.

**Note.** Section 19.26 proves asymptotic normality for the Nadaraya-Watson estimator under the bounded-support kernel assumption stated at the start of Section 19.26. For the local linear estimator, the text after the theorem refers to Fan and Gijbels (1996). Footnote 6 remarks that the bandwidth rate condition $n h^5 = O(1)$ can be weakened if higher-order smoothness conditions are imposed (for example, to $n h^9 = O(1)$ when $m^{(4)}(x)$ and $f^{(3)}(x)$ are continuous). Section 19.13 Asymptotic Distribution. Source passage: Ch_19/Ch_19.md, lines 556-578; proof lines 1153-1205; manuscript p. 688.

**Note (references).** (1) Fan, Jianqing and Irene Gijbels (1996): *Local Polynomial Modelling and Its Applications*, Chapman-Hall. · [Digital reprint DOI 10.1201/9780203748725](https://doi.org/10.1201/9780203748725) · [Print ISBN 0-412-98321-4](https://openlibrary.org/isbn/0412983214) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/NormalLimits.lean#L113-L273)

---

[Previous part](part_03.md) · [Next part](part_05.md)
