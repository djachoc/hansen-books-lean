[Econometrics: records](../README.md) / [`ch11`](../ch11.md) / part 6 of 6

### Definition (11.15 factor model with observed regressors)

**Depends on:** Definition (11.13 factor model)

**Statement.**
Consider the model

$$
    X=\Lambda F+𝑩 Z+e
$$

where $X$ and $e$ are $k \times 1, \Lambda$ is $k \times r, F$ is $r \times 1, 𝑩$ is $k \times \ell$, and $Z$ is ${\ell \times 1}$.

**Note (addendum).** Mathematical completion: Because the $k \times \ell$ coefficient matrix $𝑩$ on $Z \in ℝ^{\ell}$ is unrestricted across all $k$ equations while $F \in ℝ^{r}$ is latent, $(\Lambda F, 𝑩)$ is **not** separately identified without an orthogonality restriction between $F$ and $Z$: for any $r \times \ell$ matrix $𝑪$, setting $\widetilde{F} := F - 𝑪Z$ and $\widetilde{𝑩} := 𝑩 + \Lambda 𝑪$ yields the identical representation $\Lambda\widetilde{F} + \widetilde{𝑩}Z + e = \Lambda F + 𝑩Z + e$! Separate identification of $𝑩$ (with $𝔼[ZZ^{\prime}] \gt 0$) therefore requires $𝔼[FZ^{\prime}] = 0$ in addition to $𝔼[Ze^{\prime}] = 0$ and $𝔼[Fe^{\prime}] = 0$ (unless $𝑩$ carries exclusion/common-slope restrictions across equations $j = 1, \dots, k$, as in interactive fixed-effects panel models where regressors vary across both $j$ and $i$).

**Note.** Section 11.15 Factor Models with Additional Regressors. Source passage: Ch_11/Ch_11.md, lines 1018-1024; manuscript p. 327.

---

### Procedure (11.15 iterative estimation of factor model with observed regressors)

**Depends on:** Definition (11.3 matrix least squares estimator with common regressors), Definition (11.13 Gaussian maximum likelihood factor estimator), Theorem 11.9, Definition (11.15 factor model with observed regressors)

**Statement.**
The coefficients $\Lambda$ and $𝑩$ can be estimated by a combination of factor regression (either MLE or principal components) and least squares. The key is the following two observations:

1. Given $𝑩$, the coefficient $\Lambda$ can be estimated by factor regression applied to $X-𝑩 Z$.
2. Given the factors $F$, the coefficients $\Lambda$ and $𝑩$ can be estimated by multivariate least squares of $X$ on $F$ and $Z$.

Estimation iterates between these two steps. Start with a preliminary estimator of $𝑩$ obtained by multivariate least squares of $X$ on $Z$. Then apply the above two steps and iterate under convergence.

**Note (addendum).** Mathematical completion: Assume $\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime} \gt 0$. Notice a striking algebraic consequence when $𝑩 \in ℝ^{k \times \ell}$ is unrestricted across all $k$ rows: initializing with multivariate OLS $\widehat{𝑩}^{(0)} = (\sum _ {i=1}^{n}X _ {i}Z _ {i}^{\prime})(\sum _ {i=1}^{n}Z _ {i}Z _ {i}^{\prime})^{-1}$ produces residualized vectors $\widetilde{X} _ {i}^{(0)} := X _ {i} - \widehat{𝑩}^{(0)}Z _ {i}$ satisfying $\sum _ {i=1}^{n}\widetilde{X} _ {i}^{(0)}Z _ {i}^{\prime} = 0$. In Step 1, whether factors are extracted from $(\widetilde{X} _ {1}^{(0)}, \dots, \widetilde{X} _ {n}^{(0)})$ by principal components (`Theorem 11.9`), Bartlett scoring, or regression scoring, $\widehat{F} _ {i}^{(1)} = 𝑳\widetilde{X} _ {i}^{(0)}$ is a linear map of $\widetilde{X} _ {i}^{(0)}$, so $\sum _ {i=1}^{n}\widehat{F} _ {i}^{(1)}Z _ {i}^{\prime} = 𝑳\sum _ {i=1}^{n}\widetilde{X} _ {i}^{(0)}Z _ {i}^{\prime} = 0$! Because $\widehat{F}^{(1)}$ and $Z$ are exactly sample-orthogonal, Step 2's multivariate OLS of $X _ {i}$ on $(\widehat{F} _ {i}^{(1)}, Z _ {i})$ leaves $\widehat{𝑩}^{(1)} = \widehat{𝑩}^{(0)}$ unchanged (`Theorem 3.2`), terminating at an exact fixed point in **one iteration**! Non-trivial multi-step iteration arises when $𝑩Z _ {i}$ is replaced by equation-specific regressors $\bar{Z} _ {i}\beta$ with exclusion restrictions across rows $j = 1, \dots, k$, where in the least-squares / PCA case each alternating step minimizes $\sum _ {i=1}^{n}\Vert X _ {i} - \Lambda F _ {i} - \bar{Z} _ {i}\beta\Vert^{2} \ge 0$ over one block with the other held fixed, guaranteeing a monotonically non-increasing bounded-below objective sequence.

**Note.** Alternating concentration procedure combining multivariate OLS and factor estimation (MLE or principal components); convergence properties are not analyzed in the source. Section 11.15 Factor Models with Additional Regressors. Source passage: Ch_11/Ch_11.md, lines 1026-1031; manuscript p. 327.

---

### Definition (11.16 factor-augmented regression model)

**Depends on:** Definition (11.13 factor model)

**Statement.**
Suppose we have the variables $(Y, Z, X)$ where $Y \in ℝ, Z \in ℝ^{\ell}$, and $X \in ℝ^{k}$. In practice, $k$ may be large and the elements of $X$ may be highly correlated. The **factor-augmented regression** model is

$$
    \begin{aligned}
    Y & =F^{\prime} \beta+Z^{\prime} \gamma+e \cr
    X & =\Lambda F+u \cr
    𝔼[F e] & =0 \cr
    𝔼[Z e] & =0 \cr
    𝔼\left[F u^{\prime}\right] & =0 \cr
    𝔼[u e] & =0,
    \end{aligned}
$$

The random variables are $e \in ℝ, F \in ℝ^{r}$, and $u \in ℝ^{k}$. The regression coefficients are $\beta \in ℝ^{k}$ and $\gamma \in ℝ^{\ell}$. The matrix $\Lambda$ are the factor loadings.

**Note (printed slip).** The dimension of $\beta$ is printed as $\beta\in ℝ^{k}$; since $Y=F^{\prime}\beta+Z^{\prime}\gamma+e$ with $Y\in ℝ$ and $F\in ℝ^{r}$, read $\beta\in ℝ^{r}$.

**Note (addendum).** Mathematical completion: With $\beta \in ℝ^{r}$ (per the printed-slip correction), unique identification of $(\beta, \gamma)$ in the population projection $Y = F^{\prime}\beta + Z^{\prime}\gamma + e$ given latent $F$ requires positive definiteness of the joint second-moment matrix $𝔼\bigl[\binom{F}{Z}\binom{F}{Z}^{\prime}\bigr] \gt 0$ (ruling out exact linear dependence between $F$ and $Z$). Note that under an orthogonal rotation $(F, \Lambda) \mapsto (𝑮^{\prime}F, \Lambda 𝑮)$ ($𝑮 \in O(r){}$), $\beta$ rotates cogrediently to $𝑮^{\prime}\beta$, whereas both the latent signal $F^{\prime}\beta = (𝑮^{\prime}F)^{\prime}(𝑮^{\prime}\beta)$ and the observed-regressor coefficient vector $\gamma \in ℝ^{\ell}$ are strictly rotation-invariant.

**Note.** Section 11.16 Factor-Augmented Regression. Source passage: Ch_11/Ch_11.md, lines 1037-1050; manuscript p. 327.

---

### Definition (11.16 two-step factor-augmented regression estimator)

**Depends on:** Definition (11.12 sample principal components), Definition (11.14 approximate factor model and least squares estimator), Definition (11.16 factor-augmented regression model)

**Statement.**
The model is typically estimated in multiple steps. First, the factor loadings $\Lambda$ and factors $F _ {i}$ are estimated by factor regression. In the case of principal-components estimation the factor estimates are the scaled ${ }^{2}$ principal components $\widehat{F} _ {i}=\widehat{𝑫}^{-1} \widehat{\Lambda}^{\prime} X _ {i}$. Second, $Y$ is regressed on the estimated factors and the other regressors to obtain the estimator of $\beta$ and $\gamma$. This second-step estimator equals (for simplicity assume there is no $Z$ )

$$
    \begin{aligned}
    \widehat{\beta} & =\left(\sum _ {i=1}^{n} \widehat{F} _ {i} \widehat{F} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{F} _ {i} Y _ {i}\right) \cr
    & =\left(\widehat{𝑫}^{-1} \widehat{\Lambda}^{\prime} \frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\Lambda} \widehat{𝑫}^{-1}\right)^{-1}\left(\widehat{𝑫}^{-1} \widehat{\Lambda}^{\prime} \frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $\widehat{𝑫} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(\widehat{\Sigma}) \ge r$) in the first step and full column rank $\mathop{\mathrm{rank}}\nolimits([\widehat{𝑭}, 𝒁]) = r + \ell$ ($n \ge r + \ell$) in the second step. Note two algebraic identities: (1) when $\widehat{\Lambda} = \widehat{𝑯}\widehat{𝑫}^{1/2}$ and $\widehat{𝑫}$ are computed by `Theorem 11.9` on the same centered sample $(X _ {1}, \dots, X _ {n})$, $n^{-1}\sum _ {i=1}^{n}\widehat{F} _ {i}\widehat{F} _ {i}^{\prime} = \widehat{𝑫}^{-1}\widehat{\Lambda}^{\prime}\widehat{\Sigma}\widehat{\Lambda}\widehat{𝑫}^{-1} = 𝑰 _ {r}$ identically, simplifying the $\text{no-}Z$ estimator to $\widehat{\beta} = \widehat{𝑫}^{-1}\widehat{\Lambda}^{\prime}\bigl(\frac{1}{n}\sum _ {i=1}^{n}X _ {i}Y _ {i}\bigr)$; and (2) in Footnote 2, replacing $\widehat{F} _ {i}$ by any nonsingular linear transformation $\widetilde{F} _ {i} = 𝑨\widehat{F} _ {i}$ ($\det 𝑨 \ne 0$, such as unscaled principal components $\widehat{𝑯}^{\prime}X _ {i} = \widehat{𝑫}^{1/2}\widehat{F} _ {i}$) preserves $\mathop{\mathrm{col}}\nolimits(\widetilde{𝑭}) = \mathop{\mathrm{col}}\nolimits(\widehat{𝑭})$ and hence leaves the residual maker $𝑴 _ {\widehat{𝑭}}$ and the FWL subvector $\widehat{\gamma} = (𝒁^{\prime}𝑴 _ {\widehat{𝑭}}𝒁)^{-1}𝒁^{\prime}𝑴 _ {\widehat{𝑭}}𝒚$ (`Theorem 3.5`) algebraically unchanged.

**Note.** In the principal-components first step (Theorem 11.9), Lambda_hat = H_hat D_hat^{1/2} so F_hat_i = D_hat^{-1} Lambda_hat' X_i. Footnote 2 notes that unscaled principal components yield identical estimates gamma_hat on Z if beta_hat is not reported. In Stata, estimation uses `factor`, `predict`, and OLS regression on the predicted factors. Section 11.16 Factor-Augmented Regression. Source passage: Ch_11/Ch_11.md, lines 1054-1061; manuscript p. 328.

---

### Result (11.16 fixed-k probability limit of factor-augmented regression)

**Depends on:** Definition (11.13 communality and uniqueness), Definition (11.16 factor-augmented regression model), Definition (11.16 two-step factor-augmented regression estimator)

**Regime.** Factor-augmented regression without Z, E[F F'] = I_r, Lambda' Lambda = D, E[X X'] = Lambda Lambda' + Psi, fixed k as n -> infty under assumed convergence Lambda_hat ->\_p Lambda and D_hat ->\_p D.

**Delivers.** Attenuation probability limit beta^* = (I_r + D^{-1} Lambda' Psi Lambda D^{-1})^{-1} beta and fixed-k inconsistency as n -> infty.

**Statement.**
We find that the right-hand-side of (11.26) equals

$$
    \beta^{\ast}=\left(𝑫^{-1} \Lambda^{\prime}\left(\Lambda \Lambda^{\prime}+\Psi\right) \Lambda 𝑫^{-1}\right)^{-1}\left(𝑫^{-1} \Lambda^{\prime} \Lambda \beta\right)=\left(𝑰 _ {r}+𝑫^{-1} \Lambda^{\prime} \Psi \Lambda 𝑫^{-1}\right)^{-1} \beta
$$

which does not equal $\beta$. Thus $\widehat{\beta}$ has a probability limit but is inconsistent for $\beta$ as $n \rightarrow \infty$.

**Proof.**
Now let's investigate its asymptotic behavior. As $n \rightarrow \infty, \widehat{\Lambda} \xrightarrow[p]{ } \Lambda$ and $\widehat{𝑫} \xrightarrow[p]{ } 𝑫$ so

$$
    \widehat{\beta} \underset{p}{\longrightarrow} \beta^{\ast}=\left(𝑫^{-1} \Lambda^{\prime} 𝔼\left[X X^{\prime}\right] \Lambda 𝑫^{-1}\right)^{-1}\left(𝑫^{-1} \Lambda^{\prime} 𝔼[X Y]\right) . \qquad (11.26)
$$

Recall $𝔼\left[X X^{\prime}\right]=\Lambda \Lambda^{\prime}+\Psi$ and $\Lambda^{\prime} \Lambda=𝑫$. We calculate that

$$
    𝔼[X Y]=𝔼\left[(\Lambda F+u)\left(F^{\prime} \beta+e\right)\right]=\Lambda \beta .
$$

**Note (addendum).** Mathematical completion: Assume $(Y _ {i}, F _ {i}, u _ {i}) _ {i=1}^{n}$ are i.i.d. with $𝔼[F _ {i}] = 0$, $𝔼[F _ {i}F _ {i}^{\prime}] = 𝑰 _ {r}$, $𝔼\Vert u _ {i}\Vert^{2} \lt \infty$ ($\Psi = 𝔼[u _ {i}u _ {i}^{\prime}] \ge 0$), $𝔼[e _ {i}^{2}] \lt \infty$, $𝔼[F _ {i}e _ {i}] = 0$, $𝔼[F _ {i}u _ {i}^{\prime}] = 0$, $𝔼[u _ {i}e _ {i}] = 0$, and $𝑫 = \Lambda^{\prime}\Lambda \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(\Lambda) = r$). Reconcile the proof's opening premise $\widehat{\Lambda} \xrightarrow{p} \Lambda$ and $\widehat{𝑫} \xrightarrow{p} 𝑫$ carefully with `Result (11.14 fixed-k inconsistency of principal components factor loadings)`: (1) if $(\widehat{\Lambda}, \widehat{𝑫})$ is a *consistent* $\text{fixed-}k$ first-step estimator (e.g. identified Gaussian ML factor analysis with $\widehat{𝑫} := \widehat{\Lambda}^{\prime}\widehat{\Lambda} \xrightarrow{p} 𝑫$), `Theorem 6.2` and `Theorem 6.6` yield (11.26) and $\beta^{\ast} = (𝑰 _ {r} + 𝑫^{-1}\Lambda^{\prime}\Psi\Lambda 𝑫^{-1})^{-1}\beta$, which exhibits classical errors-in-variables attenuation ($\beta^{\ast} \ne \beta$ whenever $\Lambda^{\prime}\Psi\Lambda 𝑫^{-1}\beta \ne 0$, because $𝑫^{-1}\Lambda^{\prime}X _ {i} = F _ {i} + 𝑫^{-1}\Lambda^{\prime}u _ {i}$ contains measurement error $𝑫^{-1}\Lambda^{\prime}u _ {i}$; by contrast, regressing $Y _ {i}$ on the *regression-scoring* factor predictors $\bar{F} _ {i} = \widehat{\Lambda}^{\prime}\widehat{\Sigma}^{-1}X _ {i}$ yields probability limit $(\Lambda^{\prime}\Sigma^{-1}\Lambda)^{-1}\Lambda^{\prime}\Sigma^{-1}\Lambda\beta = \beta$ when $\widehat{\Lambda} \xrightarrow{p} \Lambda$, since linear-projection Berkson error $F _ {i} - F _ {i}^{\ast}$ is orthogonal to $F _ {i}^{\ast}$!); (2) if instead $(\widehat{\Lambda}, \widehat{𝑫})$ is the *PCA* estimator of `Theorem 11.9` with fixed $k$ and distinct top $r$ eigenvalues of $\Sigma = \Lambda\Lambda^{\prime} + \Psi$, then, once the column signs of $\widehat{𝑯}$ are aligned with those of $𝑯 _ {\Sigma}$ (otherwise $\widehat{\beta} _ {\mathrm{pca}}$ need not converge, since eigenvector signs are arbitrary), $\widehat{\Lambda} \xrightarrow{p} 𝑯 _ {\Sigma}𝑫 _ {\Sigma}^{1/2}$ and $\widehat{𝑫} \xrightarrow{p} 𝑫 _ {\Sigma}$ ($\Sigma 𝑯 _ {\Sigma} = 𝑯 _ {\Sigma}𝑫 _ {\Sigma}$), so $n^{-1}\sum _ {i=1}^{n}\widehat{F} _ {i}\widehat{F} _ {i}^{\prime} = 𝑰 _ {r}$ and $\widehat{\beta} _ {\mathrm{pca}} \xrightarrow{p} 𝑫 _ {\Sigma}^{-1/2}𝑯 _ {\Sigma}^{\prime}\Lambda\beta$, which differs from $\beta$ in general but equals $\beta$ up to column signs when $\Psi = 0$ (reducing, up to the column signs of $𝑯 _ {\Sigma}$, to $(𝑰 _ {r} + \sigma^{2}𝑫^{-1})^{-1/2}\beta$ when $\Psi = \sigma^{2}𝑰 _ {k}$ and $\Lambda'\Lambda = 𝑫$ is diagonal with distinct entries, since then $𝑯 _ {\Sigma} = \Lambda 𝑫^{-1/2}$ and $𝑫 _ {\Sigma} = 𝑫 + \sigma^{2}𝑰 _ {r}$).

**Note.** Section 11.16 takes the n -> infty probability limit (11.26) and evaluates E[XY] = Lambda beta immediately before simplifying beta^*. Section 11.16 Factor-Augmented Regression. Source passage: Ch_11/Ch_11.md, lines 1075-1081; proof lines 1063-1073; manuscript p. 328.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L4148-L4984)

---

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

---

### Definition (11.17 multivariate matrix normal distribution)

**Depends on:** none

**Statement.**
Some interesting sampling results hold for matrix-valued normal variates. Let $𝒀$ be an $n \times m$ matrix whose rows are independent and distributed $\mathrm{N}(\mu, \Sigma)$. We say that $𝒀$ is **multivariate matrix normal**, and write $𝒀 \sim \mathrm{N}\left(\bar{\mu}, 𝑰 _ {n} \otimes \Sigma\right)$, where $\bar{\mu}$ is $n \times m$ with each row equal to $\mu^{\prime}$. The notation is due to the fact that $\mathop{\mathrm{vec}}\nolimits\left((𝒀-\mu)^{\prime}\right) \sim \mathrm{N}\left(0, 𝑰 _ {n} \otimes \Sigma\right)$.

**Note (printed slip).** The vectorized mean-zero normal expression is printed as $\mathop{\mathrm{vec}}\nolimits\left((𝒀-\mu)^{\prime}\right)\sim\mathrm{N}\left(0,𝑰 _ {n}\otimes\Sigma\right)$; since $𝒀$ is $n\times m$ and $\mu$ is $m\times 1$, read $\mathop{\mathrm{vec}}\nolimits\left((𝒀-\bar{\mu})^{\prime}\right)\sim\mathrm{N}\left(0,𝑰 _ {n}\otimes\Sigma\right)$.

**Note (addendum).** Mathematical completion: Let $\mu \in ℝ^{m}$ and $\Sigma \in ℝ^{m \times m}$ be symmetric positive semidefinite (${\Sigma \ge 0}$), with $\bar{\mu} = 𝟏 _ {n}\mu^{\prime} \in ℝ^{n \times m}$. Stacking the transposed rows gives $\mathop{\mathrm{vec}}\nolimits((𝒀 - \bar{\mu})^{\prime}) = ((Y _ {1} - \mu)^{\prime}, \dots, (Y _ {n} - \mu)^{\prime})^{\prime} \sim \mathrm{N} _ {nm}(0, 𝑰 _ {n} \otimes \Sigma)$ (per the printed-slip correction $\bar{\mu}$ for $\mu$), whereas stacking columns of $𝒀 - \bar{\mu}$ yields $\mathop{\mathrm{vec}}\nolimits(𝒀 - \bar{\mu}) \sim \mathrm{N} _ {nm}(0, \Sigma \otimes 𝑰 _ {n})$ (Gupta and Nagar (1999, Theorem 2.2.1)). When ${\Sigma \gt 0}$, $𝒀$ has Lebesgue density $(2\pi)^{-nm/2}(\det\Sigma)^{-n/2}\exp\bigl(-\frac{1}{2}\mathop{\mathrm{tr}}\nolimits(\Sigma^{-1}(𝒀 - \bar{\mu})^{\prime}(𝒀 - \bar{\mu}))\bigr)$ on $ℝ^{n \times m}$.

**Note.** Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1099-1099; manuscript p. 328-329.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

---

### Definition 11.2

**Depends on:** Definition (11.17 multivariate matrix normal distribution)

**Statement.**
**Definition 11.2** If $n \times m 𝒀 \sim \mathrm{\nobreakspace N}\left(\bar{\mu}, 𝑰 _ {n} \otimes \Sigma\right)$ then $W=𝒀^{\prime} 𝒀$ is distributed **Wishart** with $n$ degress of freedom and covariance matrix $\boldsymbol{\Sigma}$, and is written as $W \sim$ $W _ {m}(n, \Sigma)$.

**Note (addendum).** Definition 11.2 allows an arbitrary mean matrix $\bar{\mu}$, under which $W=𝒀^{\prime}𝒀$ has a noncentral Wishart distribution rather than the central Wishart distribution $W _ {m}(n,\Sigma)$. Central Wishart properties used immediately afterward ($W _ {1}(n,\sigma^{2})=\sigma^{2}\chi _ {n}^{2}$ and Theorem 11.11) require $\bar{\mu}=0$, i.e., $𝒀\sim\mathrm{N}\left(0,𝑰 _ {n}\otimes\Sigma\right)$.

**Note (addendum).** Mathematical completion: In `StatLean` / `Mathlib` and standard multivariate theory (Gupta and Nagar (1999, Definition 3.2.1)), $W _ {m}(n, \Sigma)$ ($n \ge 1$, ${\Sigma \ge 0}$) denotes the **central** Wishart distribution defined for zero-mean $𝒀 \sim \mathrm{N} _ {n,m}(0, 𝑰 _ {n} \otimes \Sigma)$ ($\bar{\mu} = 0$), with characteristic function $𝔼[\exp(\mathrm{i}\mathop{\mathrm{tr}}\nolimits(\boldsymbol{\Theta}W))] = \det(𝑰 _ {m} - 2\mathrm{i}\boldsymbol{\Theta}\Sigma)^{-n/2}$ ($\boldsymbol{\Theta} \in 𝒮^{m}$), expectation $𝔼[W] = n\Sigma$, and positive scalar scaling $cW \sim W _ {m}(n, c\Sigma)$ ($c \gt 0$). Moreover, when $\bar{\mu} = 0$ and ${\Sigma \gt 0}$, $W = 𝒀^{\prime}𝒀 \ge 0$ has $\mathop{\mathrm{rank}}\nolimits(W) = \min(n, m)$ almost surely: thus $W \gt 0$ (invertible, admitting a Lebesgue Wishart density on $𝒮 _ {++}^{m}$) if and only if $n \ge m$, whereas for $n \lt m$, $\det(W) = 0$ identically (Gupta and Nagar (1999, Theorem 3.2.1)).

**Note.** In the univariate case m = 1 (with zero mean), W ~ W_1(n, sigma^2) is distributed as sigma^2 chi_n^2. Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1101-1101; manuscript p. 329.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

---

### Definition (11.17 bias-corrected sample covariance matrix)

**Depends on:** none

**Statement.**
The Wishart arises as the exact distribution of a sample covariance matrix in the normal sampling model. The bias-corrected estimator of $\Sigma$ is

$$
    \widehat{\Sigma}=\frac{1}{n-1} \sum _ {i=1}^{n}\left(Y _ {i}-\bar{Y}\right)\left(Y _ {i}-\bar{Y}\right)^{\prime} .
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 2$ so $n - 1 \ge 1$. For *any* i.i.d. (or uncorrelated, common-mean, common-covariance) random vectors $Y _ {1}, \dots, Y _ {n} \in ℝ^{m}$ ($n \ge 2$) with $𝔼\Vert Y _ {i}\Vert^{2} \lt \infty$, $\mu := 𝔼[Y _ {i}]$, and $\Sigma := \mathop{\mathrm{var}}\nolimits[Y _ {i}]$ (without requiring normality), the algebraic identity $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})(Y _ {i} - \bar{Y})^{\prime} = \sum _ {i=1}^{n}(Y _ {i} - \mu)(Y _ {i} - \mu)^{\prime} - n(\bar{Y} - \mu)(\bar{Y} - \mu)^{\prime} = 𝒀^{\prime}(𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}^{\prime})𝒀$ implies $𝔼[\widehat{\Sigma}] = \frac{1}{n-1}(n\Sigma - n(\frac{1}{n}\Sigma)) = \Sigma$, and $\widehat{\Sigma} \ge 0$ satisfies $\mathop{\mathrm{rank}}\nolimits(\widehat{\Sigma}) \le \min(m, n - 1)$ (so $\widehat{\Sigma}^{-1}$ exists only if $n \gt m$).

**Note.** Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1105-1109; manuscript p. 329.

---

### Theorem 11.10

**Depends on:** Definition 11.2, Definition (11.17 bias-corrected sample covariance matrix)

**Regime.** Independent observations Y_i ~ N(mu, Sigma), i = 1, ..., n (n >= 2).

**Delivers.** Exact central Wishart distribution Sigma_hat ~ W_m(n - 1, (n - 1)^{-1} Sigma) of the bias-corrected sample covariance matrix.

**Statement.**
**Theorem 11.10** If $Y _ {i} \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ are independent then $\widehat{\Sigma} \sim W _ {m}\left(n-1, \frac{1}{n-1} \Sigma\right)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (hypotheses and omitted Helmert-transformation proof): Assume $n \ge 2$ and $Y _ {1}, \dots, Y _ {n} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N} _ {m}(\mu, \Sigma)$ with $\mu \in ℝ^{m}$ and ${\Sigma \ge 0}$, where $W _ {m}$ denotes the central Wishart distribution of `Definition 11.2` with $\bar{\mu} = 0$ (normality and independence are both essential: for i.i.d. Rademacher $Y _ {i} \in \lbrace\pm 1\rbrace$ at $m = 1$, $\widehat{\Sigma}$ is discrete rather than Gamma/chi-square, and for the normal but dependent sample $Y _ {1} = \dots = Y _ {n} \sim \mathrm{N} _ {m}(\mu, \Sigma)$ with ${\Sigma \ne 0}$, $\widehat{\Sigma} = 0$ although $W _ {m}(n - 1, \frac{1}{n-1}\Sigma)$ has mean ${\Sigma \ne 0}$). *Proof* (also establishing $\bar{Y} \perp \widehat{\Sigma}$, used in `Theorem 11.12`; cf. Gupta and Nagar (1999, Theorem 3.3.6)): Choose an orthogonal matrix $𝑯 = [n^{-1/2}𝟏 _ {n}, 𝑯 _ {2}] \in O(n)$, where $𝑯 _ {2} \in ℝ^{n \times (n-1)}$ satisfies $𝑯 _ {2}^{\prime}𝟏 _ {n} = 0$, $𝑯 _ {2}^{\prime}𝑯 _ {2} = 𝑰 _ {n-1}$, and $𝑯 _ {2}𝑯 _ {2}^{\prime} = 𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}^{\prime}$. Stack $𝒀 = [Y _ {1}, \dots, Y _ {n}]^{\prime} \sim \mathrm{N} _ {n,m}(𝟏 _ {n}\mu^{\prime}, 𝑰 _ {n} \otimes \Sigma)$ and set $𝒁 := 𝑯^{\prime}(𝒀 - 𝟏 _ {n}\mu^{\prime}) = \bigl[\substack{Z _ {0}^{\prime}\cr 𝒁 _ {2}}\bigr]$, where $Z _ {0} = \sqrt{n}(\bar{Y} - \mu) \in ℝ^{m}$ and $𝒁 _ {2} = 𝑯 _ {2}^{\prime}(𝒀 - 𝟏 _ {n}\mu^{\prime}) = 𝑯 _ {2}^{\prime}𝒀 \in ℝ^{(n-1) \times m}$ (since $𝑯 _ {2}^{\prime}𝟏 _ {n} = 0$). By `Theorem A.7` parts 2, 4, and 9 ($\mathop{\mathrm{vec}}\nolimits(𝒁^{\prime}) = (𝑯^{\prime} \otimes 𝑰 _ {m})\mathop{\mathrm{vec}}\nolimits((𝒀 - 𝟏 _ {n}\mu^{\prime})^{\prime}){}$) and `Theorem 5.2`, $\mathop{\mathrm{vec}}\nolimits(𝒁^{\prime}) \sim \mathrm{N} _ {nm}(0, (𝑯^{\prime}𝑯) \otimes \Sigma) = \mathrm{N} _ {nm}(0, 𝑰 _ {n} \otimes \Sigma)$. By `Theorem 5.3`, $Z _ {0}$ and the $n - 1$ rows of $𝒁 _ {2}$ are mutually independent $\mathrm{N} _ {m}(0, \Sigma)$ vectors, so $\bar{Y} \perp 𝒁 _ {2}$ and $𝒁 _ {2} \sim \mathrm{N} _ {n-1,m}(0, 𝑰 _ {n-1} \otimes \Sigma)$ has zero mean. Finally, $(n - 1)\widehat{\Sigma} = 𝒀^{\prime}(𝑰 _ {n} - \frac{1}{n}𝟏 _ {n}𝟏 _ {n}^{\prime})𝒀 = 𝒀^{\prime}𝑯 _ {2}𝑯 _ {2}^{\prime}𝒀 = 𝒁 _ {2}^{\prime}𝒁 _ {2}$, so setting $\widetilde{𝒁} _ {2} := (n - 1)^{-1/2}𝒁 _ {2} \sim \mathrm{N} _ {n-1,m}(0, 𝑰 _ {n-1} \otimes \frac{1}{n-1}\Sigma)$ gives $\widehat{\Sigma} = \widetilde{𝒁} _ {2}^{\prime}\widetilde{𝒁} _ {2} \sim W _ {m}(n - 1, \frac{1}{n-1}\Sigma)$ by `Definition 11.2`, independent of $\bar{Y}$.

**Note.** Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1111-1111; manuscript p. 329.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L5461-L5794)

---

### Theorem 11.11

**Depends on:** Definition 11.2, Theorem 5.7

**Regime.** Central Wishart random matrix W ~ W_m(n, Sigma) (mean-zero normal rows, n >= m, Sigma > 0) and nonzero deterministic vector alpha in R^m.

**Delivers.** Exact scaled chi-square distribution (alpha' W^{-1} alpha)^{-1} ~ chi^2\_{n - m + 1} / (alpha' Sigma^{-1} alpha).

**Statement.**
**Theorem 11.11** If $W \sim W _ {m}(n, \Sigma)$ then for $m \times 1 \alpha,\left(\alpha^{\prime} W^{-1} \alpha\right)^{-1} \sim \frac{\chi _ {n-m+1}^{2}}{\alpha^{\prime} \Sigma^{-1} \alpha}$.

**Proof.**
To prove this, note that without loss of generality we can take $\Sigma=𝑰 _ {m}$ and $\alpha^{\prime} \alpha=1$. Let $𝑯$ be $m \times m$ orthonormal with first row equal to $\alpha$. so that $𝑯 \alpha=\binom{1}{0}$. Since the distribution of $𝒀$ and $𝒀 𝑯$ are identical we can without loss of generality set $\alpha=\binom{1}{0}$. Partition $𝒀=\left[𝒀 _ {1}, 𝒀 _ {2}\right]$ where $𝒀 _ {1}$ is $n \times 1, 𝒀 _ {2}$ is $n \times(m-1)$, and they are independent. Then

$$
    \begin{aligned}
    \left(\alpha^{\prime} W^{-1} \alpha\right)^{-1} & =\left(\left(\begin{array}{ll}
    1 & 0
    \end{array}\right)\left(\begin{array}{ll}
    𝒀 _ {1}^{\prime} 𝒀 _ {1} & 𝒀 _ {1}^{\prime} 𝒀 _ {2} \cr
    𝒀 _ {2}^{\prime} 𝒀 _ {1} & 𝒀 _ {2}^{\prime} 𝒀 _ {2}
    \end{array}\right)^{-1}\binom{1}{0}\right)^{-1} \cr
    & =𝒀 _ {1}^{\prime} 𝒀 _ {1}-𝒀 _ {1}^{\prime} 𝒀 _ {2}\left(𝒀 _ {2}^{\prime} 𝒀 _ {2}\right)^{-1} 𝒀 _ {2}^{\prime} 𝒀 _ {1} \cr
    & =𝒀 _ {1}^{\prime} 𝑴 _ {2} 𝒀 _ {1} \sim \chi _ {n-(m-1)}^{2}
    \end{aligned}
$$

where $𝑴 _ {2}=𝑰 _ {m-1}-𝒀 _ {2}\left(𝒀 _ {2}^{\prime} 𝒀 _ {2}\right)^{-1} 𝒀 _ {2}^{\prime}$. The final distributional equality holds conditional on $𝒀 _ {2}$ by the same argument in the proof of Theorem 5.7. Since this does not depend on $𝒀 _ {2}$ it is the unconditional distribution as well. This establishes the stated result.

**Note (printed slip).** In the proof, the idempotent residual projection matrix is printed as $𝑴 _ {2}=𝑰 _ {m-1}-𝒀 _ {2}\left(𝒀 _ {2}^{\prime}𝒀 _ {2}\right)^{-1}𝒀 _ {2}^{\prime}$; since $𝒀 _ {2}$ is $n\times(m-1)$, read $𝑴 _ {2}=𝑰 _ {n}-𝒀 _ {2}\left(𝒀 _ {2}^{\prime}𝒀 _ {2}\right)^{-1}𝒀 _ {2}^{\prime}$ (and the first row of $𝑯$ is $\alpha^{\prime}$).

**Note (addendum).** Mathematical completion: Three implicit hypotheses are required for the statement and proof: (1) $W = 𝒀^{\prime}𝒀 \sim W _ {m}(n, \Sigma)$ is **central** Wishart ($\bar{\mu} = 0$ in `Definition 11.2`; for noncentral Wishart at $m = 1, \Sigma = 1, \alpha = 1$, $(\alpha^{\prime}W^{-1}\alpha)^{-1} = W \sim \chi _ {n}^{2}(\delta) \ne \chi _ {n}^{2}$ for ${\delta \gt 0}$), (2) ${\Sigma \gt 0}$ and **$n \ge m \ge 1$** (if $n \lt m$, $\mathop{\mathrm{rank}}\nolimits(W) \le n \lt m$ so $W^{-1}$ never exists!), and (3) $\alpha \in ℝ^{m} \setminus \lbrace0\rbrace$ (if $\alpha = 0$, $0^{-1}$ is undefined). *Completion of skipped steps in the proof* (cf. Gupta and Nagar (1999, Corollary 3.3.13.1)): First, write $𝒀 = \widetilde{𝒀}\Sigma^{1/2}$ with $\widetilde{𝒀} \sim \mathrm{N} _ {n,m}(0, 𝑰 _ {n} \otimes 𝑰 _ {m})$ and $\widetilde{W} := \widetilde{𝒀}^{\prime}\widetilde{𝒀} = \Sigma^{-1/2}W\Sigma^{-1/2} \sim W _ {m}(n, 𝑰 _ {m})$ ($ℙ(\widetilde{W} \gt 0) = 1$ since $n \ge m$), and set $u := \Sigma^{-1/2}\alpha/\Vert\Sigma^{-1/2}\alpha\Vert$ ($\Vert u\Vert = 1$, since $\alpha^{\prime}\Sigma^{-1}\alpha \gt 0$); then $\alpha^{\prime}W^{-1}\alpha = (\alpha^{\prime}\Sigma^{-1}\alpha)(u^{\prime}\widetilde{W}^{-1}u)$, justifying the reduction to $\Sigma = 𝑰 _ {m}$ and $\Vert\alpha\Vert = 1$. Second, choose $𝑯 \in O(m)$ whose first *column* is $\alpha$ (so $𝑯e _ {1} = \alpha$ for $e _ {1} = (1, 0^{\prime})^{\prime}$, aligning with $𝒀^{\ast} := \widetilde{𝒀}𝑯 \sim \mathrm{N} _ {n,m}(0, 𝑰 _ {n} \otimes 𝑰 _ {m})$ since $\alpha^{\prime}\widetilde{W}^{-1}\alpha = e _ {1}^{\prime}(𝒀^{\ast\prime}𝒀^{\ast})^{-1}e _ {1}$). Third, for $m = 1$, $(e _ {1}^{\prime}(𝒀^{\ast\prime}𝒀^{\ast})^{-1}e _ {1})^{-1} = 𝒀 _ {1}^{\prime}𝒀 _ {1} \sim \chi _ {n}^{2}$; for $m \ge 2$, $n \ge m \gt m - 1$ implies $ℙ(𝒀 _ {2}^{\prime}𝒀 _ {2} \gt 0) = 1$, and on this $\text{probability-}{1}$ event `Result (A.6 partitioned matrix inverse)` gives $[(W^{\ast})^{-1}] _ {11}^{-1} = 𝒀 _ {1}^{\prime}𝑴 _ {2}𝒀 _ {1}$ where $𝑴 _ {2} = 𝑰 _ {n} - 𝒀 _ {2}(𝒀 _ {2}^{\prime}𝒀 _ {2})^{-1}𝒀 _ {2}^{\prime}$ is symmetric idempotent of rank $\mathop{\mathrm{tr}}\nolimits(𝑴 _ {2}) = n - (m - 1) = n - m + 1$. Since $𝒀 _ {1} \sim \mathrm{N} _ {n}(0, 𝑰 _ {n})$ is independent of $𝒀 _ {2}$, conditional on $𝒀 _ {2}$ orthogonal diagonalization of $𝑴 _ {2}$ (`Theorem A.3`) yields $𝒀 _ {1}^{\prime}𝑴 _ {2}𝒀 _ {1} \mid 𝒀 _ {2} \sim \chi _ {n-m+1}^{2}$ (as in `Theorem 5.7`), whose law does not depend on $𝒀 _ {2}$ and is therefore unconditional by `Theorem 2.1`.

**Note.** The proof follows immediately after the box via orthogonal invariance, partitioned inverse (Schur complement), and conditioning on the last m - 1 columns of Y. Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1115-1115; proof lines 1117-1132; manuscript p. 329.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L6340-L6664)

---

### Definition (11.17 Hotelling T-squared statistic)

**Depends on:** Definition (11.17 bias-corrected sample covariance matrix)

**Statement.**
To test hypotheses about $\mu$ a classical statistic is known as **Hotelling's** $T^{2}$ :

$$
    T^{2}=n(\bar{Y}-\mu)^{\prime} \widehat{\Sigma}^{-1}(\bar{Y}-\mu) .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $T^{2}$ requires $n \gt m$ (i.e. $n \ge m + 1$) and nonsingular $\widehat{\Sigma}$ (which holds with probability ${1}$ when $(Y _ {1}, \dots, Y _ {n})$ has a joint Lebesgue density on $ℝ^{n m}$ and $n \gt m$, whereas for $n \le m$, $\mathop{\mathrm{rank}}\nolimits(\widehat{\Sigma}) \le n - 1 \lt m$ forces $\det\widehat{\Sigma} = 0$ identically). At $m = 1$, $T^{2} = n(\bar{Y} - \mu)^{2}/\widehat{\sigma}^{2} = t^{2}$ reduces to the square of Student's one-sample $t$-statistic, and for general $m \ge 1$, $T^{2}$ is strictly invariant under nonsingular affine transformations $Y _ {i} \mapsto 𝑨Y _ {i} + b$, $\mu \mapsto 𝑨\mu + b$ ($\det 𝑨 \ne 0$).

**Note.** Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1134-1138; manuscript p. 329.

---

### Theorem 11.12

**Depends on:** Theorem 11.10, Theorem 11.11, Definition (11.17 Hotelling T-squared statistic)

**Regime.** Independent observations Y_i ~ N(mu, Sigma), i = 1, ..., n, with n > m and Sigma > 0.

**Delivers.** Exact finite-sample scaled F(m, n - m) distribution of Hotelling's T^2 statistic (with scaling factor misprinted in source; see remark).

**Statement.**
**Theorem 11.12** If $Y \sim \mathrm{\nobreakspace N}(\mu, \Sigma)$ then

$$
    T^{2} \sim \frac{m}{(n-m)(n-1)} F(m, n-m)
$$

a scaled F distribution.

**Proof.**
To prove this recall that $\bar{Y}$ is independent of $\widehat{\Sigma}$. Apply Theorem 11.11 with $\alpha=\bar{Y}-\mu$. Conditional on $\bar{Y}$ and using the fact that $\widehat{\Sigma} \sim W _ {m}\left(n-1, \frac{1}{n-1} \Sigma\right)$,

$$
    \begin{aligned}
    \frac{n}{T^{2}} & =\left((\bar{Y}-\Sigma)^{\prime} \widehat{\Sigma}^{-1}(\bar{Y}-\Sigma)\right)^{-1} \cr
    & \sim \frac{\chi _ {n-1-m+1}^{2}}{(\bar{Y}-\mu)^{\prime}\left(\frac{1}{n-1} \Sigma\right)^{-1}(\bar{Y}-\mu)} \cr
    & \sim n(n-1) \frac{\chi _ {n-m}^{2}}{\chi _ {m}^{2}} .
    \end{aligned}
$$

Since the two chi-square variables are independent, this is the stated result.

**Note (printed slip).** In the first line of the proof display, $(\bar{Y}-\Sigma)$ is printed twice; read $(\bar{Y}-\mu)$.

**Note (addendum).** Theorem 11.12 is false as printed: for $n$ independent observations $Y _ {i}\sim\mathrm{N}(\mu,\Sigma)$, Hotelling's statistic satisfies $T^{2}\sim\frac{m(n-1)}{n-m}F(m,n-m)$, not $\frac{m}{(n-m)(n-1)}F(m,n-m)$ (at $m=1$, $T^{2}=t^{2}\sim F(1,n-1){}$). In the proof, $(\bar{Y}-\mu)^{\prime}\left(\frac{1}{n-1}\Sigma\right)^{-1}(\bar{Y}-\mu)=(n-1)(\bar{Y}-\mu)^{\prime}\Sigma^{-1}(\bar{Y}-\mu)\sim\frac{n-1}{n}\chi _ {m}^{2}$, so $\frac{n}{T^{2}}\sim\frac{n}{n-1}\frac{\chi _ {n-m}^{2}}{\chi _ {m}^{2}}$ rather than $n(n-1)\frac{\chi _ {n-m}^{2}}{\chi _ {m}^{2}}$; inverting $\frac{n}{T^{2}}$ then yields $T^{2}\sim\frac{m(n-1)}{n-m}F(m,n-m)$.

**Note (addendum).** Mathematical completion (valid statement and complete proof of $T^{2} \sim \frac{m(n-1)}{n-m}F(m, n-m){}$): Assume $Y _ {1}, \dots, Y _ {n} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N} _ {m}(\mu, \Sigma)$ (supplying the i.i.d. sample subscript omitted in $Y \sim \mathrm{N}(\mu, \Sigma){}$) with ${\Sigma \gt 0}$ and **$n \gt m \ge 1$** (for $n \le m$, $\widehat{\Sigma}$ is singular almost surely). *Complete proof of the corrected scaling* $\frac{m(n-1)}{n-m}F(m, n-m)$ (cf. Gupta and Nagar (1999, Theorem 3.3.14) and Gupta and Nagar (1999, Theorem 3.3.28)): (1) By the proof of `Theorem 11.10` (Gupta and Nagar (1999, Theorem 3.3.6)), $\bar{Y} \sim \mathrm{N} _ {m}(\mu, \frac{1}{n}\Sigma)$ and $W := (n - 1)\widehat{\Sigma} \sim W _ {m}(n - 1, \Sigma)$ are independent, and since ${\Sigma \gt 0}$ and $n - 1 \ge m$, the event $E := \lbrace\bar{Y} \ne \mu,\thinspace W \gt 0\rbrace$ satisfies $ℙ(E) = 1$. (2) Set $U := n(\bar{Y} - \mu)^{\prime}\Sigma^{-1}(\bar{Y} - \mu)$; because $\sqrt{n}(\bar{Y} - \mu) \sim \mathrm{N} _ {m}(0, \Sigma)$, `hansen_2022_probabilitystatistics :: Theorem 5.19` gives $U \sim \chi _ {m}^{2}$. (3) On $E$, define $V := \frac{(\bar{Y} - \mu)^{\prime}\Sigma^{-1}(\bar{Y} - \mu)}{(\bar{Y} - \mu)^{\prime}W^{-1}(\bar{Y} - \mu)}$. Because $W \perp \bar{Y}$, conditional on $\bar{Y} = y \ne \mu$, $W$ retains its central Wishart law $W _ {m}(n - 1, \Sigma)$, so `Theorem 11.11` applied with $n - 1 \ge m$ degrees of freedom and nonzero vector $\alpha = y - \mu$ yields $V \mid (\bar{Y} = y) \sim \chi _ {(n-1)-m+1}^{2} = \chi _ {n-m}^{2}$! (4) Because this conditional distribution does not depend on $y \ne \mu$ and $U$ is $\sigma(\bar{Y})$-measurable, for all Borel sets $A, B \subseteq ℝ$ the law of iterated expectations gives $ℙ(U \in A,\thinspace V \in B) = 𝔼[\mathbb{1} _ {A}(U)ℙ(V \in B \mid \bar{Y})] = ℙ(U \in A)ℙ(\chi _ {n-m}^{2} \in B)$, proving simultaneously that $V \sim \chi _ {n-m}^{2}$ and $U \perp V$. (5) On $E$, substituting $\widehat{\Sigma} = \frac{1}{n-1}W$ gives $T^{2} = n(n - 1)(\bar{Y} - \mu)^{\prime}W^{-1}(\bar{Y} - \mu) = (n - 1)\frac{U}{V} = \frac{m(n - 1)}{n - m}\frac{U/m}{V/(n - m)} \sim \frac{m(n - 1)}{n - m}F(m, n - m)$ by `hansen_2022_probabilitystatistics :: Theorem 5.21`.

**Note.** The proof follows immediately after the box by conditioning on Y_bar and applying Theorem 11.10 and Theorem 11.11. Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1140-1146; proof lines 1148-1158; manuscript p. 330.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L6668-L6971)

---

[Previous part](part_05.md) · End of [`ch11`](../ch11.md)
