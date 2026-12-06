[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.12 minimum distance statistic)

**Depends on:** Definition (9.11 criterion-based statistic), Definition (8.5 minimum distance estimator), Definition (8.8 efficient minimum distance estimator)

**Statement.**
The minimum distance test is based on the minimum distance criterion (8.19)

$$
    J(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑾}(\widehat{\beta}-\beta) \qquad (9.8)
$$

with $\widehat{\beta}$ the unrestricted least squares estimator. The restricted estimator $\widetilde{\beta} _ {\text {md }}$ minimizes (9.8) subject to $\beta \in B _ {0}$. Observing that $J(\widehat{\beta})=0$, the minimum distance statistic simplifies to

$$
    J=J\left(\widetilde{\beta} _ {\mathrm{md}}\right)=n\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{md}}\right)^{\prime} \widehat{𝑾}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{md}}\right) . \qquad (9.9)
$$

The efficient minimum distance estimator $\widetilde{\beta} _ {\text {emd }}$ is obtained by setting $\widehat{𝑾}=\widehat{𝑽} _ {\beta}^{-1}$ in (9.8) and (9.9). The efficient minimum distance statistic for $ℍ _ {0}: \beta \in B _ {0}$ is therefore

$$
    J^{\ast}=n\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right)^{\prime} \widehat{𝑽} _ {\beta}^{-1}\left(\widehat{\beta}-\widetilde{\beta} _ {\mathrm{emd}}\right) . \qquad (9.10)
$$

**Referenced equations:**

$$
    J(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑾}(\widehat{\beta}-\beta) . \qquad (8.19)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (9.9) requires $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (for $\widehat{\beta}$), a symmetric positive definite weight $\widehat{𝑾} \gt 0$, and a nonempty closed null set $B _ {0} \subseteq ℝ^{k}$: then $J(\beta) \ge n\lambda _ {\min}(\widehat{𝑾})\Vert\beta - \widehat{\beta}\Vert^{2} \to +\infty$ as $\Vert\beta\Vert \to \infty$, so $\min _ {\beta \in B _ {0}} J(\beta)$ is attained by at least one $\widetilde{\beta} _ {\mathrm{md}} \in B _ {0}$ (unique when $B _ {0}$ is convex, and even if non-unique for nonlinear $B _ {0}$, the minimized value $J = \min _ {\beta \in B _ {0}} J(\beta)$ is uniquely defined). Crucially, forming $J^{\ast}$ in (9.10) requires the **full $k \times k$ covariance estimate** $\widehat{𝑽} _ {\beta}$ to be symmetric positive definite ($\widehat{𝑽} _ {\beta} \gt 0$), a strictly stronger finite-sample condition than the $q \times q$ invertibility $\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} \gt 0$ needed by $W$ in (9.6).

**Note.** Section 9.12 Minimum Distance Tests. Source passage: Ch_09/Ch_09.md, lines 349-365; manuscript p. 232.
