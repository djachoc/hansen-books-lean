[Econometrics: records](../README.md) / [`ch11`](README.md)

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
