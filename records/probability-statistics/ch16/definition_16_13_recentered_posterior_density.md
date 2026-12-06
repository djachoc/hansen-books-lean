[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.13 recentered posterior density)

**Depends on:** Definition (16.3 posterior density)

**Statement.**
We state the results for the general case of a vector-valued estimator. Let $\theta$ be $k \times 1$. Define the rescaled parameter $\zeta=\sqrt{n}\left(\widehat{\theta} _ {\text {mle }}-\theta\right)$ and the recentered posterior density

$$
    \pi^{\ast}(\zeta \mid X)=\pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta \mid X\right) . \qquad (16.3)
$$

**Note (addendum).** Equation (16.3) omits the Jacobian factor $n^{-k/2}$ of $\theta=\widehat{\theta} _ {\mathrm{mle}}-n^{-1/2}\zeta$: the normalized conditional density of $\zeta$ (needed for Theorem 16.2) is $n^{-k/2}\pi(\widehat{\theta} _ {\mathrm{mle}}-n^{-1/2}\zeta\mid X)$, though $n^{-k/2}$ cancels in the density ratios $\pi^\ast(\zeta\mid X)/\pi^\ast(0\mid X)$.

**Note (addendum).** Mathematical completion: For $\Theta \subseteq ℝ^{k}$ ($k \ge 1$), sample-measurable $\widehat{\theta} _ {\mathrm{mle}} \in ℝ^{k}$, and a proper posterior $\pi(\cdot \mid X)$ ($0 \lt m(X) \lt \infty$, extending $\pi(\theta \mid X) := 0$ for $\theta \in ℝ^{k} \setminus \Theta$), the affine bijection $\theta = T _ {n}(\zeta) = \widehat{\theta} _ {\mathrm{mle}} - n^{-1/2}\zeta$ maps $\Theta _ {n}^{\ast} := \sqrt{n}(\widehat{\theta} _ {\mathrm{mle}} - \Theta) \subseteq ℝ^{k}$ onto $\Theta$ with absolute Jacobian determinant $\vert\det(-n^{-1/2}𝑰 _ {k})\vert = n^{-k/2} \gt 0$. By `Theorem 4.24`, the *normalized* posterior Lebesgue density of $\zeta = \sqrt{n}(\widehat{\theta} _ {\mathrm{mle}} - \theta)$ given $X$ on $ℝ^{k}$ is $\tilde{\pi}^{\ast}(\zeta \mid X) := n^{-k/2}\pi(\widehat{\theta} _ {\mathrm{mle}} - n^{-1/2}\zeta \mid X)\mathbb{1} _ {\Theta _ {n}^{\ast}}(\zeta)$ satisfying $\int _ {ℝ^{k}} \tilde{\pi}^{\ast}(\zeta \mid X)\thinspace d\zeta = 1$, whereas the printed formula $\pi^{\ast}(\zeta \mid X) = \pi(\widehat{\theta} _ {\mathrm{mle}} - n^{-1/2}\zeta \mid X)$ omits the $n^{-k/2}$ Jacobian factor and integrates to $n^{k/2}$ (`Note (addendum)`).

**Note.** The centering statistic is the maximum likelihood estimator. The dimension of the parameter is k. Section 16.13 Asymptotic Distribution. Source passage: Ch_16/Ch_16.md, lines 595-599; manuscript p. 332.
