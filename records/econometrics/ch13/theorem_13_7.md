[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.7

**Depends on:** Definition (13.10 two-step GMM and weight matrix estimators), Theorem 13.4, Definition (13.7 linear GMM population matrices), Exercise 13.3, Assumption 12.2

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with positive definite moment covariance Omega > 0 and two-step weight matrix W_hat = Omega_hat^{-1} or Omega_hat^{*-1}, inherited: Assumption 12.2

**Delivers.** Asymptotic normality and efficiency of the two-step linear GMM estimator with covariance matrix (Q' Omega^{-1} Q)^{-1}.

**Statement.**
**Theorem 13.7** Under Assumption 12.2 and ${\Omega\gt0}$, if $\widehat{𝑾}=\widehat{\Omega}^{-1}$ or $\widehat{𝑾}=$ $\widehat{\Omega}^{\ast-1}$ where the latter are defined in (13.8) and (13.9) then as $n \rightarrow \infty$, $\sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)$ where $𝑽 _ {\beta}=\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1}$.

**Referenced equations:**

$$
    \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} \tilde{g} _ {i} \tilde{g} _ {i}^{\prime} \qquad (13.8)
$$

$$
    \widehat{\Omega}^{\ast}=\frac{1}{n} \sum _ {i=1}^{n}\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)\left(\widetilde{g} _ {i}-\bar{g} _ {n}\right)^{\prime} . \qquad (13.9)
$$

**Proof.**
Since the 2SLS estimator is consistent for $\beta$, by arguments nearly identical to those used for covariance matrix estimation we can show that $\widehat{\Omega}$ and $\widehat{\Omega}^{\ast}$ are consistent for $\Omega$ and thus $\widehat{𝑾}$ is consistent for $\Omega^{-1}$. See Exercise 13.3.

This also means that the two-step GMM estimator satisfies the conditions for Theorem 13.4.

**Note (addendum).** Mathematical completion (complete proof of $\widehat{\Omega}, \widehat{\Omega}^{\ast} \xrightarrow{p} \Omega$ and two-step efficiency): Assume `Assumption 12.2` (which already includes $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$) and let $\widetilde{\beta} = \widehat{\beta} _ {2\mathrm{sls}}$ (so $\Delta _ {n} := \widetilde{\beta} - \beta \xrightarrow{p} 0$ by `Theorem 12.1`; any consistent preliminary $\widetilde{\beta} \xrightarrow{p} \beta$ suffices). Writing $\widetilde{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widetilde{\beta} = e _ {i} - X _ {i}^{\prime}\Delta _ {n}$ gives $\widetilde{e} _ {i}^{2} - e _ {i}^{2} = -2e _ {i}X _ {i}^{\prime}\Delta _ {n} + (X _ {i}^{\prime}\Delta _ {n})^{2}$, so $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}e _ {i}^{2} + 𝑹 _ {n}$ with $𝑹 _ {n} := n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}(\widetilde{e} _ {i}^{2} - e _ {i}^{2})$. First, since $𝔼[\Vert Z\Vert^{2}e^{2}] \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼[e^{4}])^{1/2} \lt \infty$ (`Theorem 12.2`), `Theorem 6.2` (WLLN) yields $n^{-1}\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime}e _ {i}^{2} \xrightarrow{p} \Omega$. Second, by the triangle and Cauchy–Schwarz inequalities, $\Vert 𝑹 _ {n}\Vert _ {F} \le 2\bigl(n^{-1}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{2}\Vert X _ {i}\Vert\vert e _ {i}\vert\bigr)\Vert\Delta _ {n}\Vert + \bigl(n^{-1}\sum _ {i=1}^{n}\Vert Z _ {i}\Vert^{2}\Vert X _ {i}\Vert^{2}\bigr)\Vert\Delta _ {n}\Vert^{2}$. By Hölder's inequality with exponents $(2, 4, 4)$, $𝔼[\Vert Z\Vert^{2}\Vert X\Vert\vert e\vert] \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼\Vert X\Vert^{4})^{1/4}(𝔼[e^{4}])^{1/4} \lt \infty$ and $𝔼[\Vert Z\Vert^{2}\Vert X\Vert^{2}] \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼\Vert X\Vert^{4})^{1/2} \lt \infty$, so both sample averages converge in probability to finite constants by `Theorem 6.2` and are $O _ {p}(1)$; since $\Vert\Delta _ {n}\Vert = o _ {p}(1)$, $\Vert 𝑹 _ {n}\Vert _ {F} = O _ {p}(1)o _ {p}(1) + O _ {p}(1)o _ {p}(1) = o _ {p}(1)$ and $\widehat{\Omega} \xrightarrow{p} \Omega$. Third, $\bar{g} _ {n} = n^{-1}\sum _ {i=1}^{n}Z _ {i}e _ {i} - (n^{-1}\sum _ {i=1}^{n}Z _ {i}X _ {i}^{\prime})\Delta _ {n} \xrightarrow{p} 𝔼[Ze] - 𝑸\cdot 0 = 0$, whence $\widehat{\Omega}^{\ast} = \widehat{\Omega} - \bar{g} _ {n}\bar{g} _ {n}^{\prime} \xrightarrow{p} \Omega$. Because ${\Omega \gt 0}$, $ℙ(\widehat{\Omega} \gt 0,\thinspace \widehat{\Omega}^{\ast} \gt 0) \to 1$ and $\widehat{\Omega}^{-1}, \widehat{\Omega}^{\ast-1} \xrightarrow{p} \Omega^{-1}$ by `Theorem 6.6`; invoking `Theorem 13.3` and `Theorem 13.4` for random weight matrices yields $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, (𝑸^{\prime}\Omega^{-1}𝑸)^{-1})$ (Hansen (1982, Theorem 3.2); Newey and McFadden (1994, Theorem 4.5)).

**Note.** Section 13.10 invokes consistency of the two-step weight matrix estimators (referring to Exercise 13.3) and applies Theorem 13.4 immediately before the theorem. The proof invokes consistency of the optimal weight matrix estimator from Exercise 13.3, which is marked UNVERIFIED (an exercise posed without a solution). Section 13.10 Estimation of the Efficient Weight Matrix. Source passage: Ch_13/Ch_13.md, lines 287-287; proof lines 283-285; manuscript p. 421.

**Note (references).** (1) Hansen, Lars Peter (1982): “Large sample properties of generalized method of moments estimators,” *Econometrica*, 50, 1029-1054. · [DOI 10.2307/1912775](https://doi.org/10.2307/1912775) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L1703-L1761)
