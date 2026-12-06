[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.13 asymptotic normality under fixed misspecification)

**Depends on:** Definition (8.13 sample-weight pseudo-true value), Definition (8.5 minimum distance estimator), Definition (8.8 efficient minimum distance estimator), Assumption 8.2, Result (8.5 minimum distance solution), Definition (8.10 EMD covariance estimator and standard errors)

**Regime.** Fixed misspecification of the linear constraint under the unrestricted normal limit and converging positive definite weight used in (8.40). Section 8.13 adds no moment condition.

**Delivers.** Asymptotic normality about the pseudo-true value formed with the sample weight, including the efficient-weight specialization.

**Statement.**
We can also show that $\widetilde{\beta} _ {\mathrm{md}}$ has an asymptotic normal distribution.

In particular

$$
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{emd}}-\beta _ {n}^{\ast}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}^{\ast}\right) .
$$

This means that even when the constraint (8.1) is misspecified the conventional covariance matrix estimator (8.35) and standard errors (8.36) are appropriate measures of the sampling variance though the distributions are centered at the pseudo-true values (projections) $\beta _ {n}^{\ast}$ rather than $\beta$. The fact that the estimators are biased is an unavoidable consequence of misspecification.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{md}} \underset{p}{\longrightarrow} \beta _ {\mathrm{md}}^{\ast}=\beta-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right) \text {. } \qquad (8.38)
$$

$$
    \beta _ {n}^{\ast}=\beta-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right) . \qquad (8.39)
$$

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

$$
    \widetilde{𝑽} _ {\beta, \text { emd }}=\widetilde{𝑽} _ {\beta}-\widetilde{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widetilde{𝑽} _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} \widetilde{𝑽} _ {\beta} . \qquad (8.35)
$$

$$
    s\left(h^{\prime} \widetilde{\beta}\right)=\left(n^{-1} h^{\prime} \widetilde{𝑽} _ {\beta, \text { emd }} h\right)^{1 / 2} . \qquad (8.36)
$$

**Proof.**
(Note that (8.38) and (8.39) are different!) Then

$$
    \begin{aligned}
    \sqrt{n}\left(\widetilde{\beta} _ {\mathrm{md}}-\beta _ {n}^{\ast}\right) & =\sqrt{n}(\widehat{\beta}-\beta)-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} \sqrt{n}\left(𝑹^{\prime} \widehat{\beta}-𝒄^{\ast}\right) \cr
    & =\left(𝑰 _ {k}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}(\widehat{\beta}-\beta) \cr
    & \xrightarrow[d]{ }\left(𝑰 _ {k}-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \mathrm{N}\left(0, 𝑽 _ {\beta}\right) \cr
    & =\mathrm{N}\left(0, 𝑽 _ {\beta}(𝑾)\right) . \qquad (8.40)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Two subtle distinctions are critical for Lean 4 formalization of fixed misspecification ($𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$): (1) *Random vs deterministic centering*: Under `Assumption 7.2`, $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and `Assumption 8.2` (plus ${\Omega \gt 0}$ and *unrestricted-residual* $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ for $\widetilde{\beta} _ {\mathrm{emd}}$), centering at the *sample-weight* pseudo-true vector $\beta _ {n}^{\ast}$ in (8.39) cancels $-\widehat{𝑾}^{-1}𝑹(𝑹^{\prime}\widehat{𝑾}^{-1}𝑹)^{-1}(𝒄^{\ast} - 𝒄)$ algebraically, so (8.40) holds by `Theorem 7.3`, `Theorem 6.6`, and `Theorem 6.7` (with $𝑽 _ {\beta}^{\ast} = 𝑽 _ {\beta,\mathrm{emd}}$ from (8.26)). However, if one centers instead at the *deterministic* population projection $\beta _ {\mathrm{md}}^{\ast}$ in (8.38) when $\widehat{𝑾}$ is estimated at rate $\sqrt{n}$ (such as $\widehat{𝑾} = \widehat{𝑸} _ {XX}$ or $\widehat{𝑽} _ {\beta}^{-1}$) and $𝒄^{\ast} \ne 𝒄$ is fixed, then $\sqrt{n}(\beta _ {n}^{\ast} - \beta _ {\mathrm{md}}^{\ast}) = O _ {p}(1)$ is non-negligible and alters the limiting covariance (for CLS, $\sqrt{n}(\widetilde{\beta} _ {\mathrm{cls}} - \beta _ {\mathrm{cls}}^{\ast})$ is governed by the misspecified score $X _ {i}(Y _ {i} - X _ {i}^{\prime}\beta _ {\mathrm{cls}}^{\ast})$; for EMD, $\sqrt{n}(\widehat{𝑽} _ {\beta} - 𝑽 _ {\beta})$ even requires finite eighth moments). (2) *Caveat on restricted-residual variance (8.35)*: Under *fixed* misspecification $𝒄^{\ast} \ne 𝒄$, the EMD residuals satisfy $\widetilde{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widetilde{\beta} _ {\mathrm{emd}} = e _ {i} + X _ {i}^{\prime}(\beta - \beta _ {\mathrm{emd}}^{\ast}) + o _ {p}(1)\Vert X _ {i}\Vert$, so $\widetilde{\Omega}$ in Section 8.10 converges in probability to $𝔼[XX^{\prime}(e + X^{\prime}(\beta - \beta _ {\mathrm{emd}}^{\ast}))^{2}] \ne \Omega$; thus under fixed misspecification $𝑽 _ {\beta}^{\ast}$ is consistently estimated using the *unrestricted* OLS estimator $\widehat{𝑽} _ {\beta} - \widehat{𝑽} _ {\beta}𝑹(𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹)^{-1}𝑹^{\prime}\widehat{𝑽} _ {\beta}$, whereas (8.35) built from $\widetilde{e} _ {i}$ is consistent for $𝑽 _ {\beta}^{\ast}$ under correct specification or $O(n^{-1/2})$ local misspecification (8.41).

**Note.** Section 8.13 subtracts the sample-weight pseudo-true value and applies the unrestricted normal limit in the four rows ending at (8.40). The covariance function is given by (8.24). The efficient variance denoted by a star here is the matrix in (8.26). Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 847-847, 865-871; proof lines 854-863; manuscript p. 213-214.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L1840-L1936)
