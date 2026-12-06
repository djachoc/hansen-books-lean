[Econometrics: records](../README.md) / [`ch20`](README.md)

### Theorem 20.7

**Depends on:** Definition (20.2 polynomial regression model), Definition (20.5 spline regression model and sieve basis), Definition 20.1, Theorem 20.2, Assumption 20.1, Definition (20.11 integrated squared error), Theorem 20.6

**Regime.** i.i.d. sample; conditional variance bounded sigma^2(x) <= sigma_bar^2 < infinity; for (20.25), m''(x) uniformly continuous (with compact support S as in Theorem 20.2) and polynomial or spline basis; n, K -> infinity; inherited: Assumption 20.1

**Delivers.** ISE convergence rate ISE(K) <= O_p(delta_K^2 + K / n), specializing to O_p(K^{-4} + K / n) under uniformly continuous m''

**Statement.**
**Theorem 20.7** Under Assumption 20.1 and $\sigma^{2}(x) \leq \bar{\sigma}^{2}\lt\infty$, then as $n, K \rightarrow \infty$,

$$
    \mathop{\mathrm{ISE}}\nolimits(K) \leq O _ {p}\left(\delta _ {K}^{2}+\frac{K}{n}\right) \qquad (20.24)
$$

where $\delta _ {K}^{2}$ is the expected squared prediction error (20.13). Furthermore, if $m^{\prime \prime}(x)$ is uniformly continuous then for polynomial or spline basis functions

$$
    \mathop{\mathrm{ISE}}\nolimits(K) \leq O _ {p}\left(K^{-4}+\frac{K}{n}\right) . \qquad (20.25)
$$

**Referenced equations:**

$$
    \delta _ {K}^{2}=𝔼\left[r _ {K}^{2}\right] . \qquad (20.13)
$$

$$
    \begin{aligned}
    \mathop{\mathrm{ISE}}\nolimits(K) & =\int\left(X _ {K}(x)^{\prime}\left(\widehat{\beta} _ {K}-\beta _ {K}\right)-r _ {K}(x)\right)^{2} d F(x) \cr
    & =\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime}\left(\int X _ {K}(x) X _ {K}(x)^{\prime} d F(x)\right)\left(\widehat{\beta} _ {K}-\beta _ {K}\right) \cr
    & -2\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime}\left(\int X _ {K}(x) r _ {K}(x) d F(x)\right)+\int r _ {K}(x)^{2} d F(x) \cr
    & =\left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\widehat{\beta} _ {K}-\beta _ {K}\right)+\delta _ {K}^{2} .
    \end{aligned}
    \qquad (20.44)
$$

$$
    \begin{aligned}
    \left(\widehat{\beta} _ {K}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\widehat{\beta} _ {K}-\beta _ {K}\right) & =\left(𝒆 _ {K}^{\prime} 𝑿 _ {K}\right)\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} 𝑸 _ {K}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(𝑿 _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & =\left(𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)\left(\widetilde{𝑿} _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} \widetilde{𝑿} _ {K}\right)^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & =n^{-2}\left(𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K}\right) \widetilde{𝑸} _ {K}^{-1} \widetilde{𝑸} _ {K}^{-1}\left(\widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & \leq\left(\lambda _ {\max }\left(\widetilde{𝑸} _ {K}^{-1}\right)\right)^{2}\left(n^{-2} 𝒆 _ {K}^{\prime} \widetilde{𝑿} _ {K} \widetilde{𝑿} _ {K}^{\prime} 𝒆 _ {K}\right) \cr
    & \leq O _ {p}(1)\left(n^{-2} 𝒆 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} \mkern0mu 𝑿 _ {K}^{\prime} 𝒆 _ {K}\right)
    \end{aligned}
    \qquad (20.45)
$$

$$
    \begin{aligned}
    𝔼\left[n^{-2} 𝒆 _ {K}^{\prime} 𝑿 _ {K} 𝑸 _ {K}^{-1} \mkern0mu 𝑿 _ {K}^{\prime} 𝒆 _ {K}\right] & =n^{-1} 𝔼\left[X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K} e _ {K}^{2}\right] \cr
    & \leq \frac{\zeta _ {K}^{2}}{n} 𝔼\left[e _ {K}^{2}\right] \leq o(1) .
    \end{aligned}
    \qquad (20.46)
$$

**Proof.**
The assumption $\sigma^{2}(x) \leq \bar{\sigma}^{2}$ implies that

$$
    𝔼\left[e _ {K}^{2} \mid X\right]=𝔼\left[\left(r _ {K}+e\right)^{2} \mid X\right]=r _ {K}^{2}+\sigma^{2}(X) \leq r _ {K}^{2}+\bar{\sigma}^{2} .
$$

Thus (20.46) is bounded by

$$
    \begin{aligned}
    n^{-1} 𝔼\left[X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K} r _ {K}^{2}\right]+n^{-1} 𝔼\left[X _ {K}^{\prime} \mkern0mu 𝑸 _ {K}^{-1} X _ {K}\right] \bar{\sigma}^{2} & \leq \frac{\zeta _ {K}^{2}}{n} 𝔼\left[r _ {K}^{2}\right]+n^{-1} 𝔼\left[\mathop{\mathrm{tr}}\nolimits\left(𝑸 _ {K}^{-1} X _ {K} X _ {K}^{\prime}\right)\right] \bar{\sigma}^{2} \cr
    & =\frac{\zeta _ {K}^{2}}{n} \delta _ {K}^{2}+n^{-1} \mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {K}\right) \bar{\sigma}^{2} \cr
    & \leq o\left(\delta _ {K}^{2}\right)+\frac{K}{n} \bar{\sigma}^{2}
    \end{aligned}
$$

where the inequality is Assumption 20.1.2. This implies (20.45) is $o _ {p}\left(\delta _ {K}^{2}\right)+O _ {p}(K / n)$. Combined with (20.44) we find $\mathop{\mathrm{ISE}}\nolimits(K)=O _ {p}\left(\delta _ {K}^{2}+K / n\right)$ as claimed.

**Note (addendum).** Mathematical completion: Retains the i.i.d. sampling and $K = K _ {n} \to \infty$ premises of `Theorem 20.6` with $\sup _ {x \in S}\sigma^{2}(x) \le \bar{\sigma}^{2} \lt \infty$ (or $P _ {X}$-essential supremum $\sigma^{2}(X) \le \bar{\sigma}^{2}$ a.s., since $𝔼[\widetilde{X} _ {Ki}^{\prime}\widetilde{X} _ {Ki}\sigma^{2}(X _ {i})] \le \bar{\sigma}^{2}𝔼[\zeta _ {K}(X _ {i})^{2}] = \bar{\sigma}^{2}K$), while (20.25) additionally inherits from `Theorem 20.2` that $S = [a, b]$ is a compact interval and—for splines—that knots are uniform or quasi-uniform ($\max _ {k}(\tau _ {k+1} - \tau _ {k}) = O(K^{-1}){}$); note also that if $\alpha \in ℤ _ {\ge 1}$ with $m \in C^{\alpha}([a, b])$ and $s \ge \alpha$, `Theorem 20.2` actually gives the slightly sharper $o(K^{-2\alpha}) + O _ {p}(K/n)$, whereas $O(K^{-2\alpha}) + O _ {p}(K/n)$ covers both the linear-spline case ($s = 1, \alpha = 2$) and Hölder smoothness $m \in \Lambda^{\alpha}([a, b])$. *Uniform (*$L^{\infty}$*) convergence rate (Newey (1997, Theorem 1); Li and Racine (2007, Theorem 15.1))*: Combining $\widehat{m} _ {K}(x) - m(x) = X _ {K}(x)^{\prime}(\widehat{\beta} _ {K} - \beta _ {K}) - r _ {K}(x)$ with Cauchy-Schwarz $\vert X _ {K}(x)^{\prime}(\widehat{\beta} _ {K} - \beta _ {K})\vert \le \zeta _ {K}(x)((\widehat{\beta} _ {K} - \beta _ {K})^{\prime}𝑸 _ {K}(\widehat{\beta} _ {K} - \beta _ {K}))^{1/2}$ (`Result (Schwarz Inequality B.12)`), $(\widehat{\beta} _ {K} - \beta _ {K})^{\prime}𝑸 _ {K}(\widehat{\beta} _ {K} - \beta _ {K}) = O _ {p}(\delta _ {K}^{2} + K/n)$ from the proof of `Theorem 20.7`, and $\sup _ {x \in S}\vert r _ {K}(x)\vert \le (1 + \zeta _ {K})\delta _ {K}^{\ast} = O(\zeta _ {K}\delta _ {K}^{\ast})$ from (20.57) yields $\sup _ {x \in S}\vert\widehat{m} _ {K}(x) - m(x)\vert = O _ {p}\bigl(\zeta _ {K}(\sqrt{K/n} + \delta _ {K}^{\ast})\bigr) = O _ {p}\bigl(\zeta _ {K}(\sqrt{K/n} + K^{-\alpha})\bigr)$ (and for quasi-uniform B-splines where $L^{2}$-projection is $L^{\infty}$-bounded, $\sup _ {x \in S}\vert r _ {K}(x)\vert = O(\delta _ {K}^{\ast})$ improves the bias term to $K^{-\alpha}$; Huang (2003, Theorem 2.2)). *Stone optimal minimax rate (Stone (1982))*: For $d$-variate $m \in \Lambda^{s}([0, 1]^{d})$ ($s \gt 0$), tensor-product splines of degree $\ge \lfloor s\rfloor$ or polynomials have $\delta _ {K}^{\ast} = O(K^{-s/d})$ (effective exponent $\alpha = s/d$), so $\mathop{\mathrm{ISE}}\nolimits = O _ {p}(K^{-2s/d} + K/n)$; balancing $K \asymp n^{d/(2s + d)}$ achieves the Stone minimax-optimal $L^{2}(P _ {X})$ rate $\Vert\widehat{m} _ {K} - m\Vert _ {L^{2}(P _ {X})} = O _ {p}(n^{-s/(2s + d)})$ ($\mathop{\mathrm{ISE}}\nolimits = O _ {p}(n^{-2s/(2s + d)}){}$), which satisfies Part 2 of `Assumption 20.1` for tensor splines ($\zeta _ {K} = O(K^{1/2})$, needing $\frac{\log n}{n^{2s/(2s+d)}} \to 0$, valid for all $s \gt 0$) and for tensor polynomials ($\zeta _ {K} = O(K)$, needing $n^{\frac{2d}{2s+d}-1}\log n \to 0$, valid whenever $2s \gt d$).

**Note.** The proof in Section 20.31 establishes the general bound (20.24) by refining (20.44)–(20.46) from the proof of Theorem 20.6; the specialization (20.25) follows by substituting $\delta _ K \leq O(K^{-2})$ from Theorem 20.2 when $m^{\prime\prime}(x)$ is uniformly continuous on compact support. Based on Newey (1997). Commentary below the box notes that balancing $K^{-4}$ and $K / n$ yields the rate-optimal series order $K \sim n^{1/5}$ and optimal convergence rate $\mathop{\mathrm{ISE}}\nolimits(K) \leq O _ p(n^{-4/5})$. Section 20.12 Convergence Rate. Source passage: Ch_20/Ch_20.md, lines 497-507; proof lines 1191-1207; manuscript p. 721.

**Note (references).** (1) Huang, Jianhua Z. (2003): “Local asymptotics for polynomial spline regression,” *The Annals of Statistics*, 31, 1600-1635. · [DOI 10.1214/aos/1065705120](https://doi.org/10.1214/aos/1065705120) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0) (4) Stone, Charles J. (1982): “Optimal global rates of convergence for nonparametric regression,” *The Annals of Statistics*, 10, 1040-1053. · [DOI 10.1214/aos/1176345969](https://doi.org/10.1214/aos/1176345969)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesRiskBounds.lean#L333-L343). Also: [`theorem_20_7_linear_spline`](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L72-L98)
