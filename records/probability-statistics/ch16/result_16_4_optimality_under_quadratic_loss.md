[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Result (16.4 optimality under quadratic loss)

**Depends on:** Definition (16.4 Bayes Risk), Definition (16.4 Bayes estimator and posterior mean)

**Regime.** Posterior expected loss conditional on the observations, with quadratic loss and no additional sampling or moment condition stated.

**Delivers.** The posterior mean minimizes posterior expected quadratic loss.

**Statement.**
The most common choice for the loss is quadratic

$$
    \ell(T, \theta)=(T-\theta)^{\prime}(T-\theta) .
$$

Thus the posterior mean minimizes the Bayes Risk under quadratic loss.

**Proof.**
In this case the Bayes Risk is

$$
    \begin{aligned}
    R(T \mid X) & =\int _ {\Theta}(T-\theta)^{\prime}(T-\theta) \pi(\theta \mid X) d \theta. \cr
    & =T^{\prime} T \int _ {\Theta} \pi(\theta \mid X) d \theta-2 T^{\prime} \int _ {\Theta} \pi(\theta \mid X) d \theta+\int _ {\Theta} \theta^{\prime} \theta \pi(\theta \mid X) d \theta \cr
    & =T^{\prime} T-2 T^{\prime} \widehat{\theta} _ {\text {Bayes }}+\widehat{\mu} _ {2}
    \end{aligned}
$$

where $\widehat{\theta} _ {\text {Bayes }}$ is the posterior mean and $\widehat{\mu} _ {2}=\int _ {\Theta} \theta^{\prime} \theta \pi(\theta \mid X) d \theta$. This risk is linear-quadratic in $T$. The F.O.C. for minimization is $0=2 T-2 \widehat{\theta} _ {\text {Bayes }}$ which implies $T=\widehat{\theta} _ {\text {Bayes }}$.

**Note (printed slip).** In the expansion of $R(T\mid X)$, the cross term prints $-2T'\int _ {\Theta}\pi(\theta\mid X)\thinspace d\theta$; read $-2T'\int _ {\Theta}\theta\pi(\theta\mid X)\thinspace d\theta$, as used on the next line to obtain $-2T'\widehat{\theta} _ {\mathrm{Bayes}}$.

**Note (addendum).** Mathematical completion: Requires $0 \lt m(X) \lt \infty$ and finite posterior second moment $\widehat{\mu} _ {2} = 𝔼[\Vert\theta\Vert^{2} \mid X] = \int _ {\Theta} \theta^{\prime}\theta\pi(\theta \mid X)\thinspace d\nu _ {\Theta}(\theta) \lt \infty$ (which implies $𝔼[\Vert\theta\Vert \mid X] \le (𝔼[\Vert\theta\Vert^{2} \mid X])^{1/2} \lt \infty$ by `Theorem 2.11`, so $\widehat{\theta} _ {\mathrm{Bayes}} \in ℝ^{k}$ is finite, assuming action space $ℝ^{k}$ or convex $\Theta$ so $\widehat{\theta} _ {\mathrm{Bayes}} \in \Theta$). Without $𝔼[\Vert\theta\Vert^{2} \mid X] \lt \infty$, splitting the integral into three finite terms is invalid and the minimization becomes trivial (all posterior risks equal $+\infty$, so uniqueness fails): if scalar $\theta \mid X \sim t _ {2}$ (`Definition (3.14 Student t distribution)`), $\widehat{\theta} _ {\mathrm{Bayes}} = 0$ is finite because $𝔼[\vert\theta\vert \mid X] \lt \infty$, yet $\theta^{2} \le 2(T - \theta)^{2} + 2T^{2}$ forces $R(T \mid X) = +\infty$ for every $T \in ℝ$. When $𝔼[\Vert\theta\Vert^{2} \mid X] \lt \infty$, completing the square around $\widehat{\theta} _ {\mathrm{Bayes}}$ avoids matrix calculus and proves unique global optimality directly under weighted quadratic loss $\ell _ {𝑾}(T, \theta) = (T - \theta)^{\prime}𝑾(T - \theta)$ for any symmetric positive definite matrix $𝑾 \gt 0$ (recovering $𝑾 = 𝑰 _ {k}$ as a special case; cf. `Definition (15.2 weighted mean squared error)`): writing $T - \theta = (T - \widehat{\theta} _ {\mathrm{Bayes}}) - (\theta - \widehat{\theta} _ {\mathrm{Bayes}})$ and using $𝔼[\theta - \widehat{\theta} _ {\mathrm{Bayes}} \mid X] = 0$ (by linearity in Bass (2024, Theorem 7.4)), the cross term $2(T - \widehat{\theta} _ {\mathrm{Bayes}})^{\prime}𝑾𝔼[\theta - \widehat{\theta} _ {\mathrm{Bayes}} \mid X]$ vanishes, leaving $R _ {𝑾}(T \mid X) = (T - \widehat{\theta} _ {\mathrm{Bayes}})^{\prime}𝑾(T - \widehat{\theta} _ {\mathrm{Bayes}}) + \mathop{\mathrm{tr}}\nolimits(𝑾\mathop{\mathrm{var}}\nolimits[\theta \mid X]) \ge \mathop{\mathrm{tr}}\nolimits(𝑾\mathop{\mathrm{var}}\nolimits[\theta \mid X])$, with equality if and only if $T = \widehat{\theta} _ {\mathrm{Bayes}}$ by Horn and Johnson (2012, Observation 7.1.6); if $𝔼 _ {\pi}[\Vert\theta\Vert^{2}] \lt \infty$ under a proper prior, `Definition (16.4 Bayes Risk)` (via Bass (2024, Theorem 11.3)) implies $\widehat{\theta} _ {\mathrm{Bayes}}(X)$ uniquely (up to $P _ {X}$-null sets) minimizes integrated Bayes risk $r(\pi, T)$ over all measurable estimators.

**Note.** The intervening display expands the risk and the paragraph below it gives the first-order condition. Section 16.4 Bayesian Estimation. Source passage: Ch_16/Ch_16.md, lines 105-109, 122-122; proof lines 111-121; manuscript p. 319.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L76-L97). Also: [`result_16_4_optimality_quadratic_loss_lintegral`](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L99-L131), [`result_16_4_optimality_quadratic_loss_bayesEstimator`](../../../lean/Hansen_PSE/Ch16/DecisionAndNormalGamma.lean#L133-L142)
