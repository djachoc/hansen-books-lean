[Econometrics: records](../README.md) / [`ch20`](README.md)

### Theorem 20.9

**Depends on:** Definition (20.1 series least squares estimator), Definition 20.1, Definition (20.13 linear functional estimator and variance), Assumption 20.2, Theorem 20.8

**Regime.** i.i.d. sample; fixed evaluation point x with X_K(x) != 0; n, K -> infinity; inherited: Assumption 20.2

**Delivers.** pointwise asymptotic normality with approximation bias: sqrt(n) (m_hat_K(x) - m(x) + r_K(x)) / V_K^{1/2}(x) ->\_d N(0, 1)

**Statement.**
**Theorem 20.9** Under Assumption 20.2, as $n \rightarrow \infty$,

$$
    \frac{\sqrt{n}\left(\hat{m} _ {K}(x)-m(x)+r _ {K}(x)\right)}{V _ {K}^{1 / 2}(x)} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) \qquad (20.27)
$$

where $V _ {K}(x)=X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} \Omega _ {K} 𝑸 _ {K}^{-1} X _ {K}(x)$.

**Proof.**
A special yet important example of a linear estimator is the regression function at a fixed point $x$. In the notation of the previous section, $a(m)=m(x)$ and $a _ {K}=X _ {K}(x)$. The series estimator of $m(x)$ is $\widehat{\theta} _ {K}=\widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K}$. As this is a key problem of interest we restate the asymptotic result of Theorem 20.8 for this estimator.

**Note (addendum).** Mathematical completion: Specializing `Theorem 20.8` to pointwise evaluation $a(m) = m(x)$ at fixed $x \in S$ ($a _ {K} = X _ {K}(x)$, $a(m _ {K}) = m _ {K}(x){}$) additionally requires $X _ {K}(x) \ne 0$ for all large $K$ so $V _ {K}(x) \ge \underline{\sigma}^{2}\zeta _ {K}(x)^{2} \gt 0$ (guaranteed for all $x$ whenever $1 \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ as in polynomial and spline bases, whereas pure sine series $X _ {K}(x) = (\sin(\pi x), \dots, \sin(K\pi x))^{\prime}$ fail at $x = 0$ where $V _ {K}(0) = 0$); no further rate condition is needed, since the printed proof of `Theorem 20.8` is valid under `Assumption 20.2`. Under `Assumption 20.1` and `Assumption 20.2`, $\underline{\sigma}^{2}\zeta _ {K}(x)^{2} \le V _ {K}(x) \le \bar{\sigma}^{2}\zeta _ {K}(x)^{2}$, so $\widehat{m} _ {K}(x) - m _ {K}(x) = O _ {p}(\zeta _ {K}(x)/\sqrt{n})$ converges at rate $O _ {p}(\sqrt{K/n})$ at interior points and for quasi-uniform B-splines, slowing to $O _ {p}(K/\sqrt{n})$ at boundary points $x \in \lbrace a, b\rbrace$ of polynomial series (Li and Racine (2007, Theorem 15.2)).

**Note.** Derived in the paragraph immediately preceding the theorem box by specializing Theorem 20.8 to the evaluation functional $a(m) = m(x)$ with $a _ K = X _ K(x)$ (assuming $X _ K(x) \neq 0$). Commentary notes that under conditional homoskedasticity $V _ K(x) = \sigma^2 \zeta _ K(x)^2$, explaining elevated boundary variance. Section 20.14 Regression Estimation. Source passage: Ch_20/Ch_20.md, lines 565-571; proof lines 563-563; manuscript p. 723.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesSplineAndFunctionalForms.lean#L172-L194). Also: [`theorem_20_9`](../../../lean/Hansen_METRICS/Ch20/SeriesFunctionalNormality.lean#L361-L367)
