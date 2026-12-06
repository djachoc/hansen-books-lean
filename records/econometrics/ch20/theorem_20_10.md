[Econometrics: records](../README.md) / [`ch20`](README.md)

### Theorem 20.10

**Depends on:** Definition (20.8 best uniform approximation error), Definition 20.1, Definition (20.9 normalized regressor length), Assumption 20.2, Theorem 20.9, Result (Schwarz Inequality B.12)

**Regime.** i.i.d. sample; fixed evaluation point x (proof uses zeta_K(x) >= 1, e.g. when X_K(x) includes an intercept); undersmoothing rate n delta_K^{*2} -> 0 as n, K -> infinity; inherited: Assumption 20.2

**Delivers.** centered pointwise asymptotic normality without bias term: sqrt(n) (m_hat_K(x) - m(x)) / V_K^{1/2}(x) ->\_d N(0, 1)

**Statement.**
**Theorem 20.10** Under Assumption 20.2, if in addition $n \delta _ {K}^{\ast 2} \rightarrow 0$ then

$$
    \frac{\sqrt{n}\left(\hat{m} _ {K}(x)-m(x)\right)}{V _ {K}^{1 / 2}(x)} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) . \qquad (20.28)
$$

**Referenced equations:**

$$
    \delta _ {K}^{\ast} \stackrel{\text { def }}{=} \inf _ {\beta} \sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta\right\vert=\sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta _ {K}^{\ast}\right\vert=\sup _ {x \in S}\left\vert r _ {K}^{\ast}(x)\right\vert . \qquad (20.10)
$$

$$
    \zeta _ {K}(x)=\left(X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}(x)\right)^{1 / 2} \qquad (20.15)
$$

**Proof.**
It is sufficient to show that

$$
    \frac{\sqrt{n}}{V _ {K}^{1 / 2}(x)} r _ {K}(x)=o(1) . \qquad (20.55)
$$

Notice that by Assumption 20.2.2

$$
    \begin{aligned}
    V _ {K}(x) & =X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} \boldsymbol{\Omega} _ {K} 𝑸 _ {K}^{-1} X _ {K}(x) \cr
    & =𝔼\left[\left(X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}\right)^{2} e^{2}\right] \cr
    & =𝔼\left[\left(X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}\right)^{2} \sigma^{2}(X)\right] \cr
    & \geq 𝔼\left[\left(X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}\right)^{2}\right] \underline{\sigma}^{2} \cr
    & =X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} 𝔼\left[X _ {K} X _ {K}^{\prime}\right] 𝑸 _ {K}^{-1} X _ {K}(x) \underline{\sigma}^{2} \cr
    & =X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}(x) \underline{\sigma}^{2} \cr
    & =\zeta _ {K}(x)^{2} \underline{\sigma}^{2} .
    \end{aligned}
    \qquad (20.56)
$$

Using the definitions for $\beta _ {K}^{\ast}, r _ {K}^{\ast}(x)$, and $\delta _ {K}^{\ast}$ from Section 20.8, note that

$$
    r _ {K}(x)=m(x)-X _ {K}^{\prime}(x) \beta _ {K}=r _ {K}^{\ast}(x)+X _ {K}^{\prime}(x)\left(\beta _ {K}^{\ast}-\beta _ {K}\right) .
$$

By the Triangle Inequality, the definition (20.10), the Schwarz Inequality, and definition (20.15)

$$
    \begin{aligned}
    \left\vert r _ {K}(x)\right\vert & \leq\left\vert r _ {K}^{\ast}(x)\right\vert+\left\vert X _ {K}^{\prime}(x)\left(\beta _ {K}^{\ast}-\beta _ {K}\right)\right\vert \cr
    & \leq \delta _ {K}^{\ast}+\left\vert X _ {K}^{\prime}(x) 𝑸 _ {K}^{-1} \mkern0mu X _ {K}^{\prime}(x)\right\vert^{1 / 2}\left\vert\left(\beta _ {K}^{\ast}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\beta _ {K}^{\ast}-\beta _ {K}\right)\right\vert^{1 / 2} \cr
    & =\delta _ {K}^{\ast}+\zeta _ {K}(x)\left\vert\left(\beta _ {K}^{\ast}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\beta _ {K}^{\ast}-\beta _ {K}\right)\right\vert^{1 / 2} .
    \end{aligned}
$$

The coefficients satisfy the relationship

$$
    \beta _ {K}=𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} m(X)\right]=\beta _ {K}^{\ast}+𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} r _ {K}^{\ast}\right] .
$$

Thus

$$
    \left(\beta _ {K}^{\ast}-\beta _ {K}\right)^{\prime} 𝑸 _ {K}\left(\beta _ {K}^{\ast}-\beta _ {K}\right)=𝔼\left[r _ {K}^{\ast} \mkern0mu X _ {K}^{\prime}\right] 𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} r _ {K}^{\ast}\right] \leq 𝔼\left[r _ {K}^{2 \ast}\right] \leq \delta _ {K}^{\ast 2} .
$$

The first inequality is because $𝔼\left[r _ {K}^{\ast} \mkern0mu X _ {K}^{\prime}\right] 𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} r _ {K}^{\ast}\right]$ is a projection. The second inequality follows from the definition (20.10). We deduce that

$$
    \left\vert r _ {K}(x)\right\vert \leq\left(1+\zeta _ {K}(x)\right) \delta _ {K}^{\ast} \leq 2 \zeta _ {K}(x) \delta _ {K}^{\ast} . \qquad (20.57)
$$

Equations (20.56), (20.57), and $n \delta _ {K}^{\ast 2}=o(1)$ together imply that

$$
    \frac{n}{V _ {K}(x)} r _ {K}^{2}(x) \leq \frac{4}{\underline{\sigma}^{2}} n \delta _ {K}^{\ast 2}=o(1)
$$

which is (20.55), as required.

**Note (printed slip).** In the Cauchy-Schwarz step of the proof bounding $\vert r _ K(x)\vert$, the quadratic form prints $\vert X _ K^{\prime}(x) 𝑸 _ K^{-1} X _ K^{\prime}(x)\vert^{1/2}$ with a transpose prime on the second factor; read $\vert X _ K(x)^{\prime} 𝑸 _ K^{-1} X _ K(x)\vert^{1/2} = \zeta _ K(x)$.

**Note (addendum).** Mathematical completion: Retains the hypotheses of `Theorem 20.9` (including $1 \in \mathop{\mathrm{span}}\nolimits(X _ {K})$, or $\liminf _ {K\to\infty}\zeta _ {K}(x) \gt 0$) and adds $n\delta _ {K}^{\ast2} \to 0$. In the proof's step (20.57), $\vert r _ {K}(x)\vert \le (1 + \zeta _ {K}(x))\delta _ {K}^{\ast} \le 2\zeta _ {K}(x)\delta _ {K}^{\ast}$ relies on $\zeta _ {K}(x) \ge 1$, which holds identically for every $x$ whenever $1 \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ (`Definition (20.9 normalized regressor length)`; if $1 \notin \mathop{\mathrm{span}}\nolimits(X _ {K})$ and $\zeta _ {K}(x) \to 0$, $\sqrt{n}\vert r _ {K}(x)\vert/V _ {K}^{1/2}(x)$ can diverge under $n\delta _ {K}^{\ast2} \to 0$ alone). Notice how sharp the localized Cauchy-Schwarz step $\vert X _ {K}(x)^{\prime}(\beta _ {K}^{\ast} - \beta _ {K})\vert \le \zeta _ {K}(x)\delta _ {K}^{\ast}$ in (20.57) is for pointwise evaluation: it yields $\frac{\sqrt{n}\vert r _ {K}(x)\vert}{V _ {K}^{1/2}(x)} \le \frac{2}{\underline{\sigma}}\sqrt{n}\delta _ {K}^{\ast} \to 0$ under $n\delta _ {K}^{\ast2} \to 0$ without the extra $\zeta _ {K}$ factor appearing in generic-functional bounds $\sup _ {x}\vert r _ {K}(x)\vert = O(\zeta _ {K}\delta _ {K}^{\ast})$ (Newey (1997, Theorem 2)), while for quasi-uniform B-splines whose $L^{2}(P _ {X})$ projection is uniformly bounded in $L^{\infty}$ (Huang (2003, Theorem 2.2)), $\vert r _ {K}(x)\vert = O(\delta _ {K}^{\ast})$ and $\zeta _ {K}(x) \asymp K^{1/2}$ further relax undersmoothing from $nK^{-2\alpha} \to 0$ to $\frac{n}{K}K^{-2\alpha} \to 0$, i.e., $K \gg n^{1/(2\alpha + 1)}$ strictly above the ISE-optimal order (Li and Racine (2007, Assumption 15.5)).

**Note.** Under uniformly continuous $m^{\prime\prime}(x)$, the undersmoothing condition $n \delta _ K^{\ast2} \rightarrow 0$ holds when $K \sim n^{1/4}$ for polynomials and quadratic splines, and when $K$ diverges faster than $n^{1/4}$ for linear splines (printed as $K^{1/4}$ in the manuscript commentary following Theorem 20.10). Section 20.15 Undersmoothing. Source passage: Ch_20/Ch_20.md, lines 583-587; proof lines 1332-1393; manuscript p. 724.

**Note (references).** (1) Huang, Jianhua Z. (2003): “Local asymptotics for polynomial spline regression,” *The Annals of Statistics*, 31, 1600-1635. · [DOI 10.1214/aos/1065705120](https://doi.org/10.1214/aos/1065705120) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesFunctionalNormality.lean#L369-L379). Also: [`theorem_20_10_of_constant_in_span`](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L196-L218)
