[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.13 series quantile regression approximation)

**Depends on:** Definition (24.4 quantile regression model)

**Statement.**
The nonparametric quantile regression model is

$$
    \begin{aligned}
    Y & =q _ {\tau}(X)+e \cr
    ℚ _ {\tau}[e \mid X] & =0 .
    \end{aligned}
$$

The function $q _ {\tau}(x)$ can be approximated by a series regression as described in Chapter 20. For example, a polynomial approximation is

$$
    \begin{aligned}
    Y & =\beta _ {0}+\beta _ {1} X+\beta _ {2} X^{2}+\cdots+\beta _ {K} X^{K}+e _ {K} \cr
    ℚ _ {\tau}\left[e _ {K} \mid X\right] & \simeq 0 .
    \end{aligned}
$$

A spline approximation is defined similarly.

**Note (addendum).** Mathematical completion: Let $p _ {K}(x) = (p _ {1K}(x), \dots, p _ {KK}(x))^{\prime}$ denote the polynomial or B-spline basis (of dimension $k _ {n} = K + 1$ for $\text{degree-}K$ polynomials) and $\widehat{q} _ {\tau, K}(x) := p _ {K}(x)^{\prime}\widehat{\beta} _ {\tau, K}$. Notice the residual $ℚ _ {\tau}[e _ {K} \mid X] = q _ {\tau}(X) - p _ {K}(X)^{\prime}\beta _ {\tau, K}$ vanishes only asymptotically as the uniform approximation error $\sup _ {x \in 𝒳}\vert q _ {\tau}(x) - p _ {K}(x)^{\prime}\beta _ {\tau, K}\vert \to 0$. Under i.i.d. sampling on compact support $𝒳$, bounded conditional density $f _ {e \mid X}(\cdot \mid x)$ bounded away from ${0}$ near ${0}$, eigenvalues of $𝔼[p _ {K}(X)p _ {K}(X)^{\prime}]$ bounded away from ${0}$ and $\infty$, and basis bound $\zeta _ {K} := \sup _ {x \in 𝒳}\Vert p _ {K}(x)\Vert$, uniform consistency and Bahadur linearization of $\widehat{q} _ {\tau, K}$ require $K \to \infty$ with $\zeta _ {K}^{2}K\log n / n \to 0$ (Belloni, Chernozhukov, Chetverikov, and Fernández-Val (2019, Theorem 1)); while Gaussian least-squares AIC does not apply, Asymmetric Laplace quasi-likelihood criteria of the form $2n\log M _ {n}(\widehat{\beta} _ {\tau, K}; \tau) + c _ {n}k _ {n}$ have been analyzed by Machado (1993) and Koenker, Ng, and Portnoy (1994).

**Note.** Section 24.13 Nonparametric Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 541-559; manuscript p. 805.

**Note (references).** (1) Belloni, Alexandre, Victor Chernozhukov, Denis Chetverikov, and Iván Fernández-Val (2019): “Conditional quantile processes based on series or many regressors,” *Journal of Econometrics*, 213, 4-29. · [DOI 10.1016/j.jeconom.2019.04.003](https://doi.org/10.1016/j.jeconom.2019.04.003) (2) Koenker, Roger, Pin Ng, and Stephen Portnoy (1994): “Quantile smoothing splines,” *Biometrika*, 81, 673-680. · [DOI 10.1093/biomet/81.4.673](https://doi.org/10.1093/biomet/81.4.673) (3) Machado, José A. F. (1993): “Robust model selection and M-estimation,” *Econometric Theory*, 9, 478-493. · [DOI 10.1017/s0266466600007775](https://doi.org/10.1017/s0266466600007775)
