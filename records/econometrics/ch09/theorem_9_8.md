[Econometrics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.8

**Depends on:** Definition 9.3, Definition 9.4, Definition (9.2 absolute t-statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4

**Regime.** i.i.d. observations, finite fourth moments, nonsingular regressor moment matrix, differentiable full-rank restriction and positive definite restriction covariance, fixed scalar alternative and finite critical value, inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Divergence in probability of the absolute t-statistic and consistency against fixed alternatives.

**Statement.**
**Theorem 9.8** Under Assumptions 7.2, 7.3, and 7.4, for $\theta=r(\beta) \neq \theta _ {0}$ and $q=1$, then $\vert T\vert \xrightarrow[p]{ } \infty$. For any $c\lt\infty$ the test "Reject $ℍ _ {0}$ if $\vert T\vert\gt c$ " is consistent against fixed alternatives.

**Proof.**
In general, t-tests and Wald tests are consistent against fixed alternatives. Take a t-statistic for a test of $ℍ _ {0}: \theta=\theta _ {0}, T=\left(\widehat{\theta}-\theta _ {0}\right) / s(\widehat{\theta})$ where $\theta _ {0}$ is a known value and $s(\widehat{\theta})=\sqrt{n^{-1} \widehat{V} _ {\theta}}$. Note that

$$
    T=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})}+\frac{\sqrt{n}\left(\theta-\theta _ {0}\right)}{\sqrt{\widehat{V} _ {\theta}}} .
$$

The first term on the right-hand-side converges in distribution to N(0, 1). The second term on the right-hand-side equals zero if $\theta=\theta _ {0}$, converges in probability to $+\infty$ if $\theta\gt\theta _ {0}$, and converges in probability to $-\infty$ if $\theta\lt\theta _ {0}$. Thus the two-sided t-test is consistent against $ℍ _ {1}: \theta \neq \theta _ {0}$, and one-sided t-tests are consistent against the alternatives for which they are designed.

**Note (addendum).** Mathematical completion (rigorous tightness proof and directional behavior): Assume `Assumption 7.2`, `Assumption 7.3` ($\nabla r$ continuous near the true $\beta$), `Assumption 7.4` ($V _ {\theta} = 𝑹(\beta)^{\prime}𝑽 _ {\beta}𝑹(\beta) \gt 0$), and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ at a fixed alternative $\beta$ with $\theta = r(\beta) \neq \theta _ {0} \in ℝ$ ($q = 1$). By `Theorem 7.11` and `Theorem 7.10`, $U _ {n} := \frac{\widehat{\theta} - \theta}{s(\widehat{\theta})} \xrightarrow{d} \mathrm{N}(0, 1)$ (hence $U _ {n} = O _ {p}(1)$, since a weakly convergent sequence is tight) and $\widehat{V} _ {\theta} \xrightarrow{p} V _ {\theta} \gt 0$. Fix any $M \in (0, \infty)$ and ${\epsilon \gt 0}$: choose $K \gt 0$ so $\sup _ {n}ℙ[\vert U _ {n}\vert \gt K] \lt \epsilon/2$, and set $E _ {n} := \lbrace0 \lt \widehat{V} _ {\theta} \le 2V _ {\theta}\rbrace$ ($ℙ[E _ {n}^{c}] \lt \epsilon/2$ for $n \ge N _ {1}$). For all $n \ge N := \max(N _ {1},\thinspace \lceil 2V _ {\theta}(M + K)^{2}/(\theta - \theta _ {0})^{2} \rceil + 1)$, on $E _ {n} \cap \lbrace\vert U _ {n}\vert \le K\rbrace$ the reverse triangle inequality gives $\vert T(\theta _ {0})\vert = \vert U _ {n} + \frac{\sqrt{n}(\theta - \theta _ {0})}{\sqrt{\widehat{V} _ {\theta}}}\vert \ge \frac{\sqrt{n}\vert\theta - \theta _ {0}\vert}{\sqrt{2V _ {\theta}}} - K \gt M$, so $ℙ[\vert T(\theta _ {0})\vert \le M] \lt \epsilon$, proving $\vert T(\theta _ {0})\vert \xrightarrow{p} +\infty$ and $ℙ[\vert T(\theta _ {0})\vert \gt c] \to 1$ for every $c \lt \infty$. More weakly, $\vert T(\theta _ {0})\vert \xrightarrow{p} +\infty$ holds even without `Assumption 7.3`–`Assumption 7.4` at the alternative $\beta$ provided $\widehat{\theta} \xrightarrow{p} \theta \neq \theta _ {0}$ and $0 \lt s(\widehat{\theta}) \xrightarrow{p} 0$ w.p.a. 1 (since $\vert T(\theta _ {0})\vert \ge \frac{\vert\theta - \theta _ {0}\vert/2}{s(\widehat{\theta})}$ on $\lbrace\vert\widehat{\theta} - \theta\vert \le \vert\theta - \theta _ {0}\vert/2\rbrace$), whereas for one-sided tests $T(\theta _ {0}) \xrightarrow{p} +\infty$ if $\theta \gt \theta _ {0}$ ($ℙ[T(\theta _ {0}) \gt c] \to 1$) and $T(\theta _ {0}) \xrightarrow{p} -\infty$ if $\theta \lt \theta _ {0}$ (so the upper-tail test has $ℙ[T(\theta _ {0}) \gt c] \to 0$ on $\theta \lt \theta _ {0}$).

**Note.** The preceding paragraphs separate the centered t-statistic from the term that diverges under a fixed alternative. Section 9.21 Power and Test Consistency. Source passage: Ch_09/Ch_09.md, lines 917-917; proof lines 909-915; manuscript p. 246.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L552-L677). Also: [`theorem_9_8_one_sided`](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L679-L758)
