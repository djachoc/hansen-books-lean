[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.16 sequential consistency of factor-augmented regression)

**Depends on:** Assumption 11.1, Result (11.16 fixed-k probability limit of factor-augmented regression)

**Regime.** Sequential limit n -> infty followed by k -> infty in the factor-augmented regression model under Assumption 11.1; inherited: Assumption 11.1.

**Delivers.** Consistency beta_hat ->\_p beta under sequential n -> infty, k -> infty asymptotics.

**Statement.**
This implies $\beta^{\ast} \rightarrow \beta$. Hence, if we take the sequential asymptotic limit $n \rightarrow \infty$ followed by $k \rightarrow$ $\infty$, we find $\widehat{\beta} \xrightarrow[p]{ } \beta$. This implies that the estimator is consistent.

**Proof.**
This deficiency diminishes as $k \rightarrow \infty$. Indeed,

$$
    \left\Vert 𝑫^{-1} \Lambda^{\prime} \Psi \Lambda 𝑫^{-1}\right\Vert \leq B\left\Vert 𝑫^{-1}\right\Vert \rightarrow 0
$$

as $k \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Retain the normalization $𝔼[F _ {i}F _ {i}^{\prime}] = 𝑰 _ {r}$ and $\Lambda _ {(k)}^{\prime}\Lambda _ {(k)} = 𝑫 _ {(k)} \gt 0$ with fixed parameter $\beta \in ℝ^{r}$ ($\Vert\beta\Vert \lt \infty$ independent of $k$) and `Assumption 11.1`. First, to verify the proof's norm inequality explicitly, observe that $(\Lambda _ {(k)}𝑫 _ {(k)}^{-1/2})^{\prime}(\Lambda _ {(k)}𝑫 _ {(k)}^{-1/2}) = 𝑰 _ {r}$ implies $\Vert\Lambda _ {(k)}𝑫 _ {(k)}^{-1/2}\Vert = 1$, so by sub-multiplicativity (`Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)`) $𝑨 _ {k} := 𝑫 _ {(k)}^{-1}\Lambda _ {(k)}^{\prime}\Psi _ {(k)}\Lambda _ {(k)}𝑫 _ {(k)}^{-1} \ge 0$ satisfies $\Vert 𝑨 _ {k}\Vert = \Vert 𝑫 _ {(k)}^{-1/2}(𝑫 _ {(k)}^{-1/2}\Lambda _ {(k)}^{\prime})\Psi _ {(k)}(\Lambda _ {(k)}𝑫 _ {(k)}^{-1/2})𝑫 _ {(k)}^{-1/2}\Vert \le \Vert\Psi _ {(k)}\Vert\thinspace\Vert 𝑫 _ {(k)}^{-1/2}\Vert^{2} \le B\Vert 𝑫 _ {(k)}^{-1}\Vert = B/\lambda _ {\min}(\Lambda _ {(k)}^{\prime}\Lambda _ {(k)}) \to 0$ as $k \to \infty$. Second, because $𝑨 _ {k} \ge 0$ implies $\lambda _ {\min}(𝑰 _ {r} + 𝑨 _ {k}) \ge 1$ and $\Vert(𝑰 _ {r} + 𝑨 _ {k})^{-1}\Vert \le 1$, the attenuation error satisfies $\Vert\beta^{\ast} - \beta\Vert = \Vert(𝑰 _ {r} + 𝑨 _ {k})^{-1}𝑨 _ {k}\beta\Vert \le \Vert 𝑨 _ {k}\Vert\thinspace\Vert\beta\Vert \le B\Vert\beta\Vert/\lambda _ {\min}(\Lambda _ {(k)}^{\prime}\Lambda _ {(k)}) \to 0$. Note that sequential convergence ($\widehat{\beta} _ {n,k} \xrightarrow{p} \beta _ {k}^{\ast}$ as $n \to \infty$ for fixed $k$, followed by $\beta _ {k}^{\ast} \to \beta$ as $k \to \infty$; Phillips and Moon (1999)) does not by itself imply joint $(n, k) \to \infty$ consistency; under strong factors ($\lambda _ {\min}(\Lambda _ {(k)}^{\prime}\Lambda _ {(k)}) \asymp k$) and standard moment/weak-dependence conditions, Bai and Ng (2006, Theorem 1) establish joint consistency as $(n, k) \to \infty$ and $\sqrt{n}$-asymptotic normality (with zero generated-regressor variance inflation!) when $\sqrt{n}/k \to 0$.

**Note.** The immediately preceding display bounds &#124;&#124;D^{-1} Lambda' Psi Lambda D^{-1}&#124;&#124; <= B &#124;&#124;D^{-1}&#124;&#124; -> 0 as k -> infty under Assumption 11.1. Section 11.16 notes that Bai (2003) proves consistency under joint asymptotics n, k -> infty, and that asymptotic normality of beta_hat strengthens Assumption 11.1.2 to n^{-1/2} lambda_min(Lambda' Lambda) -> infty. Section 11.16 Factor-Augmented Regression. Source passage: Ch_11/Ch_11.md, lines 1090-1090; proof lines 1083-1089; manuscript p. 328.

**Note (references).** (1) Bai, Jushan (2003): “Inferential theory for factor models of large dimensions,” *Econometrica*, 71,135-172. · [DOI 10.1111/1468-0262.00392](https://doi.org/10.1111/1468-0262.00392) (2) Bai, Jushan and Serena Ng (2006): “Confidence intervals for diffusion index forecasts and inference for factor-augmented regressions,” *Econometrica*, 74, 1133-1150. · [DOI 10.1111/j.1468-0262.2006.00696.x](https://doi.org/10.1111/j.1468-0262.2006.00696.x) (3) Phillips, Peter C. B. and Hyungsik R. Moon (1999): “Linear regression limit theory for nonstationary panel data,” *Econometrica*, 67, 1057-1111. · [DOI 10.1111/1468-0262.00070](https://doi.org/10.1111/1468-0262.00070)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L4986-L5069)
