[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.31

**Depends on:** Definition 14.5, Definition (14.29 AR(p) linear projection form), Definition (14.30 least squares estimator of AR(p) model), Theorem 14.30

**Regime.** conditional homoskedasticity E[e_t^2 &#124; F\_{t-1}] = sigma^2; inherited: Theorem 14.30

**Delivers.** asymptotic normality sqrt(n)(alpha_hat - alpha) ->\_d N(0, V^0) with simplified covariance V^0 = sigma^2 Q^{-1}

**Statement.**
**Theorem 14.31** Under the assumptions of Theorem 14.30, if in addition $𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right]=\sigma^{2}$, then as $n \rightarrow \infty, \sqrt{n}(\widehat{\alpha}-\alpha) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽^{0}\right)$ where $𝑽^{0}=\sigma^{2} 𝑸^{-1}$.

**Proof.**
In cross-section regression we found that the covariance matrix simplifies under the assumption of conditional homoskedasticity. The same occurs in the time series context. Assume that the error is a homoskedastic MDS:

$$
    \begin{aligned}
    𝔼\left[e _ {t} \mid ℱ _ {t-1}\right] & =0 \cr
    𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right] & =\sigma^{2} .
    \end{aligned}
$$

In this case

$$
    \Sigma=𝔼\left[X _ {t} X _ {t}^{\prime} 𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right]\right]=𝑸 \sigma^{2}
$$

and the asymptotic distribution simplifies.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.31): Under the stated hypotheses of `Theorem 14.30` plus conditional homoskedasticity $𝔼[e _ t^2 \mid ℱ _ {t-1}] = \sigma^2$ $ℙ$-a.s., since $X _ t X _ t'$ is $ℱ _ {t-1}$-measurable and integrable ($𝔼\Vert X _ t X _ t'\Vert _ F = 𝔼\Vert X _ t\Vert^2 \lt \infty$), the law of iterated expectations gives $\Sigma = 𝔼[X _ t X _ t' e _ t^2] = 𝔼\big[X _ t X _ t'𝔼[e _ t^2 \mid ℱ _ {t-1}]\big] = \sigma^2 𝔼[X _ t X _ t'] = \sigma^2𝑸$, whence $𝑽 = 𝑸^{-1}(\sigma^2𝑸)𝑸^{-1} = 𝑸^{-1}\sigma^2$. *Important Lean-4 / `StatLean` sharpening*: Under conditional homoskedasticity $𝔼[e _ t^2 \mid ℱ _ {t-1}] = \sigma^2 \lt \infty$, the fourth-moment hypothesis $𝔼[Y _ t^4] \lt \infty$ inherited from `Theorem 14.30` can actually be weakened to **finite second moments** $𝔼[Y _ t^2] \lt \infty$ (Brockwell and Davis (1991, Theorem 8.1.1), Anderson (1959), Lai and Wei (1982))! Indeed, when $𝔼[e _ t^2 \mid ℱ _ {t-1}] = \sigma^2$, Tonelli's theorem for nonnegative conditional expectations already gives $𝔼\Vert X _ t e _ t\Vert^2 = 𝔼\big[\Vert X _ t\Vert^2 𝔼[e _ t^2 \mid ℱ _ {t-1}]\big] = \sigma^2 𝔼\Vert X _ t\Vert^2 = \sigma^2(1 + p𝔼[Y _ 0^2]) \lt \infty$ WITHOUT needing $𝔼[Y _ t^4] \lt \infty$, so $(u _ t = X _ t e _ t, ℱ _ t)$ directly satisfies all hypotheses of the ergodic MDS CLT (`Theorem 14.11`) under $𝔼[Y _ t^2] \lt \infty$ alone!

**Note.** Derived immediately before the theorem box in Section 14.32 by simplifying Sigma = Q sigma^2 under conditional homoskedasticity. Section 14.32 Distribution Under Homoskedasticity. Source passage: Ch_14/Ch_14.md, lines 1459-1459; proof lines 1442-1457; manuscript p. 481.

**Note (references).** (1) Anderson, Theodore W. (1959): “On asymptotic distributions of estimates of parameters of stochastic difference equations,” *The Annals of Mathematical Statistics*, 30, 676-687. · [DOI 10.1214/aoms/1177706198](https://doi.org/10.1214/aoms/1177706198) (2) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (3) Lai, Tze Leung and Ching Zong Wei (1982): “Least squares estimates in stochastic regression models with applications to identification and control of dynamic systems,” *The Annals of Statistics*, 10, 154-166. · [DOI 10.1214/aos/1176345697](https://doi.org/10.1214/aos/1176345697)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/AutoregressionProjectionLimits.lean#L168-L208). Also: [`theorem_14_31`](../../../lean/Hansen_METRICS/Ch14/HomoskedasticAR.lean#L40-L73)
