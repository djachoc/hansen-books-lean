[Econometrics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.9

**Depends on:** Definition 9.3, Definition 9.4, Definition (9.9 Wald statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4

**Regime.** i.i.d. observations, finite fourth moments, nonsingular regressor moment matrix, differentiable full-rank restriction and positive definite restriction covariance, fixed alternative and finite critical value, inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Divergence in probability of the Wald statistic and consistency against fixed alternatives.

**Statement.**
**Theorem 9.9** Under Assumptions 7.2, 7.3, and 7.4, for $\theta=r(\beta) \neq \theta _ {0}$, then $W \underset{p}{\longrightarrow} \infty$. For any $c\lt\infty$ the test "Reject $ℍ _ {0}$ if $W\gt c$ " is consistent against fixed alternatives.

**Proof.**
The Wald statistic for $ℍ _ {0}: \theta=r(\beta)=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ is $W=n\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\theta}^{-1}\left(\widehat{\theta}-\theta _ {0}\right)$. Under $ℍ _ {1}$, $\widehat{\theta} \xrightarrow[p]{ } \theta \neq \theta _ {0}$. Thus $\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\theta}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) \underset{p}{\longrightarrow}\left(\theta-\theta _ {0}\right)^{\prime} 𝑽 _ {\theta}^{-1}\left(\theta-\theta _ {0}\right)\gt0$. Hence under $ℍ _ {1}, W \xrightarrow[p]{ } \infty$. Again, this implies that Wald tests are consistent.

**Note (addendum).** Mathematical completion (exact linear divergence rate $W/n \xrightarrow{p} \mu \gt 0$ and nonlinear finite-sample power caveat): Assume `Assumption 7.2`, `Assumption 7.3` ($\beta \mapsto \frac{\partial}{\partial\beta}r(\beta)^{\prime}$ continuous at the true $\beta$), `Assumption 7.4` ($𝑽 _ {\theta} = 𝑹(\beta)^{\prime}𝑽 _ {\beta}𝑹(\beta) \gt 0$), and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ at $\theta = r(\beta) \neq \theta _ {0} \in ℝ^{q}$. By `Theorem 7.8` and `Theorem 7.10`, $\widehat{\theta} \xrightarrow{p} \theta$ and $\widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta} \gt 0$, so $ℙ[\widehat{𝑽} _ {\theta} \gt 0] \to 1$ and `Theorem 6.6` gives $Q _ {n} := n^{-1}W = (\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\theta}^{-1}(\widehat{\theta} - \theta _ {0}) \xrightarrow{p} \mu := (\theta - \theta _ {0})^{\prime}𝑽 _ {\theta}^{-1}(\theta - \theta _ {0}) \ge \lambda _ {\max}(𝑽 _ {\theta})^{-1}\Vert\theta - \theta _ {0}\Vert^{2} \gt 0$ (`Result (A.15 quadratic form and trace extrema)`). For every $M \in (0, \infty)$ and all $n \gt 2M/\mu$, $\lbrace W \le M\rbrace = \lbrace Q _ {n} \le M/n\rbrace \subseteq \lbrace\vert Q _ {n} - \mu\vert \ge \mu/2\rbrace$, whence $ℙ[W \le M] \to 0$, establishing $W \xrightarrow{p} +\infty$ at exact linear order $W/n \xrightarrow{p} \mu \gt 0$ and $ℙ[W \gt c] \to 1$ for all $c \lt \infty$ (moreover, if `Assumption 7.3` fails at an alternative $\beta$ so $𝑹(\beta)$ loses rank and $\widehat{𝑽} _ {\theta}$ becomes singular, $W$ may be undefined, while for rapidly growing gradients $\Vert 𝑹(\beta)\Vert$—such as $r(\beta) = \beta^{s}$ for large $s$ on ${\beta \gt 1}$ in `Example (9.17 powers of the mean)` where $\mu = (\beta^{s} - 1)^{2}/(s^{2}\beta^{2s-2}\sigma^{2}) \approx \beta^{2}/(s^{2}\sigma^{2})$ shrinks at rate $s^{-2}$—finite-sample Wald power can drop non-monotonically below size before $n \to \infty$ restores consistency; Nelson and Savin (1988)).

**Note.** The preceding paragraph gives the positive probability limit of the quadratic form before multiplication by sample size. Section 9.21 Power and Test Consistency. Source passage: Ch_09/Ch_09.md, lines 921-921; proof lines 919-919; manuscript p. 246.

**Note (references).** (1) Nelson, Forrest D. and N. E. Savin (1988): “The non-monotonicity of the power function of the Wald test in nonlinear models,” Working Paper, Department of Economics, University of Iowa. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L762-L872). Also: [`theorem_9_9_of_assumption7_1`](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L874-L1028)
