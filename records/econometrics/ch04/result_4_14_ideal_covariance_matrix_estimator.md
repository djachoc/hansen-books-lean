[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.14 ideal covariance matrix estimator)

**Depends on:** Assumption 4.1, Assumption 4.2, Theorem 4.2

**Regime.** i.i.d. linear regression with finite second moments allowing conditional heteroskedasticity; inherited: Assumptions 4.1 and 4.2

**Delivers.** conditional unbiasedness of the infeasible OLS covariance estimator using the squared errors

**Statement.**
Recall that the general form for the covariance matrix is

$$
    𝑽 _ {\widehat{\beta}}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

with $𝑫$ defined in (4.8). This depends on the unknown matrix $𝑫$ which we can write as

$$
    𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)=𝔼\left[𝒆 𝒆^{\prime} \mid 𝑿\right]=𝔼[\widetilde{𝑫} \mid 𝑿]
$$

where $\widetilde{𝑫}=\mathop{\mathrm{diag}}\nolimits\left(e _ {1}^{2}, \ldots, e _ {n}^{2}\right)$. Thus $\widetilde{𝑫}$ is a conditionally unbiased estimator for $𝑫$. If the squared errors $e _ {i}^{2}$ were observable, we could construct an unbiased estimator for $𝑽 _ {\widehat{\beta}}$ as

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\text {ideal }} & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} \widetilde{𝑫} 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu e _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} .
    \end{aligned}
$$

**Referenced equations:**

$$
    𝑫=\mathop{\mathrm{diag}}\nolimits\left(\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right)=\left(\begin{array}{cccc}
    \sigma _ {1}^{2} & 0 & \cdots & 0 \cr
    0 & \sigma _ {2}^{2} & \cdots & 0 \cr
    \vdots & \vdots & \ddots & \vdots \cr
    0 & 0 & \cdots & \sigma _ {n}^{2}
    \end{array}\right) . \qquad (4.8)
$$

**Proof.**
Indeed,

$$
    \begin{aligned}
    𝔼\left[\widehat{𝑽} _ {\widehat{\beta}}^{\text {ideal }} \mid 𝑿\right] & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} 𝔼\left[e _ {i}^{2} \mid 𝑿\right]\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \sigma _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1}=𝑽 _ {\widehat{\beta}}
    \end{aligned}
$$

verifying that $\widehat{𝑽} _ {\widehat{\beta}}^{\text {ideal }}$ is unbiased for $𝑽 _ {\widehat{\beta}}$.

**Note (addendum).** Mathematical completion: Requires $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ on the conditioning event, `Assumption 4.1`, and `Assumption 4.2` (specifically conditional uncorrelatedness $𝔼[e _ {i}e _ {j} \mid 𝑿] = 0$ for $i \ne j$ and $𝔼[e _ {i}^{2} \mid 𝑿] = \sigma _ {i}^{2} \lt \infty$ a.s.). Note that if observations are conditionally correlated across $i \ne j$ (as under clustering in Section 4.21 or serial correlation), even the infeasible $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{ideal}}$ omits the off-diagonal covariances $(𝑿'𝑿)^{-1}\bigl(\sum _ {i \ne j}X _ {i}X _ {j}'𝔼[e _ {i}e _ {j} \mid 𝑿]\bigr)(𝑿'𝑿)^{-1}$ and fails to be unbiased for $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]$.

**Note.** Section 4.14 evaluates the conditional expectation term by term. Section 4.14 Covariance Matrix Estimation Under Heteroskedasticity. Source passage: Ch_04/Ch_04.md, lines 827-846; proof lines 848-858; manuscript p. 113.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/ResidualsHCAndCluster.lean#L1756-L1828)
