[Econometrics: records](../README.md) / [`ch07`](README.md)

### Result (7.18 coverage of the Wald confidence region)

**Depends on:** Definition (7.18 confidence region), Definition (7.16 Wald statistic), Theorem 7.13

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix, smooth full-rank transformation and positive definite transformed variance. Inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Asymptotic coverage of the region obtained by inverting the Wald statistic.

**Statement.**
When the parameter estimator satisfies the conditions of Theorem 7.13 a good choice for a confidence region is the ellipse

$$
    \widehat{C}=\left\lbrace\theta: W(\theta) \leq c _ {1-\alpha}\right\rbrace
$$

with $c _ {1-\alpha}$ the $1-\alpha$ quantile of the $\chi _ {q}^{2}$ distribution. (Thus $F _ {q}\left(c _ {1-\alpha}\right)=1-\alpha$.)
It can be computed by, for example, $\mathtt{chi2inv}(1-\alpha,\mathtt{q})$ in MATLAB.

which shows that $\widehat{C}$ has asymptotic coverage $1-\alpha$.

**Proof.**
Theorem 7.13 implies

$$
    ℙ[\theta \in \widehat{C}] \rightarrow ℙ\left[\chi _ {q}^{2} \leq c _ {1-\alpha}\right]=1-\alpha
$$

**Note (addendum).** Mathematical completion: Assume $1 \le q \le k$, $\alpha \in (0, 1)$, and `Assumptions 7.2`, `7.3`, and `7.4`. Because $\widehat{𝑽} _ {\widehat{\theta}} = n^{-1}\widehat{𝑽} _ {\theta}$ in (7.37) is evaluated at the unrestricted estimator $\widehat{\beta}$ and does not depend on $\theta$, on the $\text{probability-}(1 - o(1))$ event $E _ {n} := \lbrace\widehat{𝑽} _ {\theta} \gt 0\rbrace$ the set $\widehat{C} = \lbrace\theta \in ℝ^{q} : (\widehat{\theta} - \theta)'\widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta} - \theta) \le c _ {1-\alpha}\rbrace$ is a compact solid hyper-ellipsoid in $ℝ^{q}$ centered at $\widehat{\theta}$ with volume $\frac{\pi^{q/2}}{\Gamma(q/2 + 1)}c _ {1-\alpha}^{q/2}(\det\widehat{𝑽} _ {\widehat{\theta}})^{1/2}$. Since the $\chi _ {q}^{2}$ distribution ($q \ge 1$) has positive continuous density on $(0, \infty)$ (`hansen_2022_probabilitystatistics :: Definition (3.16 chi-square distribution)`), its CDF $F _ {q}$ is continuous everywhere on $ℝ$ and strictly increasing on $[0, \infty)$, yielding a unique quantile $c _ {1-\alpha} = F _ {q}^{-1}(1 - \alpha) \gt 0$; by `Theorem 7.13` and `Definition 6.2`, $ℙ[\theta \in \widehat{C}] = ℙ[W(\theta) \le c _ {1-\alpha}] + o(1) \to F _ {q}(c _ {1-\alpha}) = 1 - \alpha$.

**Note.** Section 7.18 evaluates coverage at the chi-square quantile using Theorem 7.13. Section 7.18 Confidence Regions. Source passage: Ch_07/Ch_07.md, lines 1135-1142, 1150-1150; proof lines 1144-1148; manuscript p. 185.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L2418-L2448)
