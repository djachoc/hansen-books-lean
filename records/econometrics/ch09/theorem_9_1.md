[Econometrics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.1

**Depends on:** Definition (9.2 absolute t-statistic), Definition (9.3 asymptotic size), Definition (9.3 significance level and asymptotic critical value), Assumption 7.2, Assumption 7.3, Theorem 7.11

**Regime.** i.i.d. observations, finite fourth moments, positive definite regressor second moment, differentiable restriction with full-rank derivative, and the scalar point null. Inherited: Assumptions 7.2 and 7.3.

**Delivers.** Standard normal limit of the signed t-statistic and asymptotic size α for the two-sided test.

**Statement.**
**Theorem 9.1** Under Assumptions 7.2, 7.3, and $ℍ _ {0}: \theta=\theta _ {0} \in ℝ, T\left(\theta _ {0}\right) \xrightarrow[d]{ } Z \sim$ $\mathrm{N}(0,1)$. For $c$ satisfying $\alpha=2(1-\Phi(c)), ℙ\left[\left\vert T\left(\theta _ {0}\right)\right\vert\gt c \mid ℍ _ {0}\right] \rightarrow \alpha$, and the test "Reject $ℍ _ {0}$ if $\left\vert T\left(\theta _ {0}\right)\right\vert\gt c$ " has asymptotic size $\alpha$.

**Referenced equations:**

$$
    T=\left\vert T\left(\theta _ {0}\right)\right\vert \qquad (9.2)
$$

$$
    \begin{aligned}
    ℙ[\vert Z\vert \leq u] & =ℙ[-u \leq Z \leq u] \cr
    & =ℙ[Z \leq u]-ℙ[Z\lt-u] \cr
    & =\Phi(u)-\Phi(-u) \cr
    & =2 \Phi(u)-1 . \qquad (7.34)
    \end{aligned}
$$

$$
    T(\theta)=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \qquad (9.3)
$$

**Proof.**
For example, if the test statistic equals the absolute t-statistic from (9.2), then we know from Theorem 7.11 that if $\theta=\theta _ {0}$ (that is, the null hypothesis holds), then $T \xrightarrow[d]{ }\vert Z\vert$ as $n \rightarrow \infty$ where $Z \sim \mathrm{\nobreakspace N}(0,1)$. This means that $G(u)=ℙ[\vert\mathrm{Z}\vert \leq u]=2 \Phi(u)-1$, the distribution of the absolute value of the standard normal as shown in (7.34). This distribution does not depend on unknowns and is pivotal.

We see that the asymptotic size of the test is a simple function of the asymptotic null distribution $G$ and the critical value $c$. For example, the asymptotic size of a test based on the absolute t-statistic with critical value $c$ is $2(1-\Phi(c))$.

As we mentioned earlier, the most common test of the one-dimensional hypothesis $ℍ _ {0}: \theta=\theta _ {0} \in ℝ$ against the alternative $ℍ _ {1}: \theta \neq \theta _ {0}$ is the absolute value of the t-statistic (9.3). We now formally state its asymptotic null distribution, which is a simple application of Theorem 7.11.

**Note (addendum).** Mathematical completion (missing `Assumption 7.4` in statement, rank-deficiency counterexamples, and complete derivation): (1) *Omitted hypothesis `Assumption 7.4` and exact smoothness*: Although the printed statement lists only `Assumption 7.2` and `Assumption 7.3`, the proof invokes `Theorem 7.11`, which additionally requires **`Assumption 7.4` ($V _ {\theta} = 𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$)** together with a consistent covariance estimator $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (`Theorem 7.6` or `Theorem 7.7`) and differentiability of $r$ on an open neighborhood $U$ of the true $\beta _ {0}$ with $\beta \mapsto \nabla r(\beta)$ continuous at $\beta _ {0}$, as `Assumption 7.3` reads (required by `Theorem 7.10` for $\widehat{𝑹} = \nabla r(\widehat{\beta}) \xrightarrow{p} 𝑹$, whereas Fréchet differentiability at $\beta _ {0}$ alone suffices for `Theorem 7.9`). Dropping `Assumption 7.4` falsifies the theorem: if $Y _ {i} = X _ {i}^{\prime}\beta _ {0}$ with $e _ {i} \equiv 0$ a.s. and $𝑸 _ {XX} \gt 0$, `Assumption 7.2` and `Assumption 7.3` hold for $\theta = \beta _ {1} = \theta _ {0}$, yet $\Omega = 𝟎$ and $V _ {\theta} = 0$, leaving $\widehat{\theta} = \theta _ {0}$ and $s(\widehat{\theta}) = 0$ identically so $T(\theta _ {0}) = 0/0$ is undefined. Likewise, without the rank condition $𝑹(\beta _ {0}) \neq 0$ standard normality fails even when ${\Omega \gt 0}$ (this example also violates `Assumption 7.4`, which for $q = 1$ already forces $𝑹(\beta _ {0}) \neq 0$, so the rank condition is redundant once `Assumption 7.4` is added): for $k = 1$, $r(\beta) = \beta^{2}$ at $\beta _ {0} = 0$ ($\theta _ {0} = 0$) with $\sqrt{n}\widehat{\beta} \xrightarrow{d} \sqrt{V _ {\beta}}Z$ ($Z \sim \mathrm{N}(0, 1){}$) and $\widehat{V} _ {\beta} \xrightarrow{p} V _ {\beta} \gt 0$, $\widehat{R} = 2\widehat{\beta}$ gives $s(\widehat{\theta}) = 2\vert\widehat{\beta}\vert\sqrt{\widehat{V} _ {\beta}/n}$ and $T(0) = \frac{\widehat{\beta}^{2}}{2\vert\widehat{\beta}\vert\sqrt{\widehat{V} _ {\beta}/n}} = \frac{\sqrt{n}\vert\widehat{\beta}\vert}{2\sqrt{\widehat{V} _ {\beta}}} \xrightarrow{d} \frac{1}{2}\vert Z\vert \not\sim \mathrm{N}(0, 1)$, so $ℙ[\vert T(0)\vert \gt 1.96] \to ℙ[\vert Z\vert \gt 3.92] \approx 8.9 \times 10^{-5} \neq 0.05$ (cf. Fang and Santos (2019, Theorem 2.1)). (2) *Complete derivation*: Under `Assumption 7.2`, `Assumption 7.3` ($\nabla r$ continuous near $\beta _ {0}$), `Assumption 7.4`, $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$, and $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0} \in ℝ$, `Theorem 7.9` and `Theorem 7.10` yield $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, V _ {\theta})$ and $\widehat{V} _ {\theta} = \widehat{𝑹}^{\prime}\widehat{𝑽} _ {\beta}\widehat{𝑹} \xrightarrow{p} V _ {\theta} \gt 0$ (so $ℙ[s(\widehat{\theta}) \gt 0] \to 1$). By `Theorem 6.7` and `Theorem 5.2` (`Theorem 7.11`), $T(\theta _ {0}) = \frac{\sqrt{n}(\widehat{\theta} - \theta _ {0})}{\sqrt{\widehat{V} _ {\theta}}} \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$, and `Theorem 6.7` gives $\vert T(\theta _ {0})\vert \xrightarrow{d} \vert Z\vert$. For $\alpha \in (0, 1)$, $\Phi : ℝ \to (0, 1)$ is continuous and strictly increasing with $1 - \alpha/2 \in (1/2, 1)$, so $c = \Phi^{-1}(1 - \alpha/2) \gt 0$ uniquely solves $\alpha = 2(1 - \Phi(c))$; since $\vert Z\vert$ has continuous CDF $G(u) = (2\Phi(u) - 1)\mathbb{1}\lbrace u \ge 0\rbrace$ on $ℝ$ (`Result (7.12 distribution of the absolute standard normal)`), Portmanteau convergence (`Definition 6.2`) gives $ℙ[\vert T(\theta _ {0})\vert \gt c \mid ℍ _ {0}] = 1 - ℙ[\vert T(\theta _ {0})\vert \le c \mid ℍ _ {0}] \to 1 - (2\Phi(c) - 1) = \alpha$ (pointwise asymptotic size $\alpha$; note uniform finite-sample size across all heavy-tailed distributions satisfying `Assumption 7.2` equals ${1}$ by Bahadur and Savage (1956, Corollary 2), whereas restricting to a uniformly $(2 + \delta)$-integrable class yields uniform asymptotic size $\alpha$ as in `hansen_2022_probabilitystatistics :: Result (13.17 uniform size control for the t-ratio)`).

**Note.** Section 9.3 obtains the absolute-normal null law and its rejection probability. Section 9.4 invokes Theorem 7.11 for the signed statistic immediately before the box. Section 9.4 t tests. Source passage: Ch_09/Ch_09.md, lines 118-118; proof lines 101-101, 109-109, 116-116; manuscript p. 224.

**Note (references).** (1) Bahadur, Raghu R. and Leonard J. Savage (1956): “The nonexistence of certain statistical procedures in nonparametric problems,” *The Annals of Mathematical Statistics*, 27, 1115-1122. · [DOI 10.1214/aoms/1177728077](https://doi.org/10.1214/aoms/1177728077) (2) Fang, Z. and Santos, A. (2019). "Inference on Directionally Differentiable Functions." Review of Economic Studies 86(1), 377–412. · [DOI 10.1093/restud/rdy049](https://doi.org/10.1093/restud/rdy049) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L443-L588)
