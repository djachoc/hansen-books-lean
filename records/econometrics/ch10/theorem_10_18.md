[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.18

**Depends on:** Definition (10.27 pairs bootstrap), Result (10.27 empirical projection coefficient), Theorem 10.2, Theorem 10.3, Theorem 10.4, Theorem 10.6, Assumption 7.2, Assumption 7.3, Assumption 7.4

**Regime.** i.i.d. regression; inherited: Assumptions 7.2, 7.3 for transformations and 7.4 for studentization.

**Delivers.** Conditional normal limits for bootstrap regression coefficients, transformations and t-ratios.

**Statement.**
**Theorem 10.18** Under Assumption 7.2, as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right) .
$$

If Assumption 7.3 also holds then

$$
    \sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right) .
$$

If Assumption 7.4 also holds then

$$
    T^{\ast} \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) .
$$

**Referenced equations:**

$$
    \widehat{\beta}^{\ast}=\left(𝑿^{\ast \prime} 𝑿^{\ast}\right)^{-1}\left(𝑿^{\ast \prime} 𝒀^{\ast}\right) . \qquad (10.32)
$$

$$
    \begin{aligned}
    Y _ {i}^{\ast} & =X _ {i}^{\ast \prime} \widehat{\beta}+e _ {i}^{\ast}  \qquad (10.33)\cr
    𝔼^{\ast}\left[X _ {i}^{\ast} \mkern0mu e _ {i}^{\ast}\right] & =0 .
    \end{aligned}
$$

**Proof.**
Define the least squares estimator $\widehat{\beta}$, its bootstrap version $\widehat{\beta}^{\ast}$ as in (10.32), and the transformations $\widehat{\theta}=g(\widehat{\beta})$ and $\widehat{\theta}^{\ast}=r\left(\widehat{\beta}^{\ast}\right)$ for some smooth transformation $r$. Let $\widehat{𝑽} _ {\beta}$ and $\widehat{𝑽} _ {\theta}$ denote heteroskedasticity-robust covariance matrix estimators for $\widehat{\beta}$ and $\widehat{\theta}$, and let $\widehat{𝑽} _ {\beta}^{\ast}$ and $\widehat{𝑽} _ {\theta}^{\ast}$ be their bootstrap versions. When $\theta$ is scalar define the standard errors $s(\widehat{\theta})=\sqrt{n^{-1} \widehat{𝑽} _ {\theta}}$ and $s\left(\widehat{\theta}^{\ast}\right)=\sqrt{n^{-1} \widehat{𝑽} _ {\theta^{\ast}}}$. Define the t-ratios $T= (\widehat{\theta}-\theta) / s(\widehat{\theta})$ and bootstrap version $T^{\ast}=\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) / s\left(\widehat{\theta}^{\ast}\right)$. We are interested in the asymptotic distributions of $\widehat{\beta}^{\ast}, \widehat{\theta}^{\ast}$ and $T^{\ast}$.

Since the bootstrap observations satisfy the model (10.33), we see by standard calculations that

$$
    \sqrt{n}\left(\widehat{\beta}^{\ast}-\widehat{\beta}\right)=\left(\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu X _ {i}^{\ast} \mkern0mu X _ {i}^{\ast \prime}\right)^{-1}\left(\frac{1}{\sqrt{n}} \sum _ {i=1}^{n} \mkern0mu X _ {i}^{\ast} \mkern0mu e _ {i}^{\ast}\right) .
$$

By the bootstrap WLLN

$$
    \frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{\ast} X _ {i}^{\ast \prime} \underset{p^{\ast}}{\longrightarrow} 𝔼\left[X _ {i} X _ {i}^{\prime}\right]=𝑸
$$

and by the bootstrap CLT

$$
    \frac{1}{\sqrt{n}} \sum _ {i=1}^{n} X _ {i}^{\ast} e _ {i}^{\ast} \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega)
$$

where $\Omega=𝔼\left[X X^{\prime} e^{2}\right]$. Again applying the bootstrap WLLN we obtain

$$
    \widehat{𝑽} _ {\beta} \xrightarrow[p^{\ast}]{ } 𝑽 _ {\beta}=𝑸^{-1} \Omega 𝑸^{-1}
$$

and

$$
    \widehat{𝑽} _ {\theta} \underset{p^{\ast}}{\longrightarrow} 𝑽 _ {\theta}=𝑹^{\prime} 𝑽 _ {\beta} 𝑹
$$

where $𝑹=𝑹(\beta)$.
Combining with the bootstrap CMT and delta method we establish the asymptotic distribution of the bootstrap regression estimator.

**Note (printed slip).** The opening sentence of Section 10.28 prints $\widehat{\theta}=g(\widehat{\beta})$ and $\widehat{\theta}^{\ast}=r\left(\widehat{\beta}^{\ast}\right)$ “for some smooth transformation $r$”. The same function is meant in both: read $\widehat{\theta}=r(\widehat{\beta})$.

**Note (printed slip).** The two displays after “Again applying the bootstrap WLLN we obtain” print $\widehat{𝑽} _ {\beta} \underset{p^{\ast}}{\longrightarrow} 𝑽 _ {\beta}$ and $\widehat{𝑽} _ {\theta} \underset{p^{\ast}}{\longrightarrow} 𝑽 _ {\theta}$, with no star on the estimators. The bootstrap WLLN gives the limits of the bootstrap versions $\widehat{𝑽} _ {\beta}^{\ast}$ and $\widehat{𝑽} _ {\theta}^{\ast}$, which are the ones that enter $T^{\ast}$: read both with a star.

**Note (printed slip).** The first display of the theorem prints $\sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$. Under Assumption 7.2 alone the result is the one for the coefficients: read $\sqrt{n}\left(\widehat{\beta}^{\ast}-\widehat{\beta}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{N}\left(0, 𝑽 _ {\beta}\right)$. The second display is the result for $\widehat{\theta}^{\ast}$.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.18`): Read the first display as $\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑽 _ \beta)$, and assume in `Assumption 7.3` that $r : U \to ℝ^q$ is $C^1$ on an *open neighborhood* $U$ of the true $\beta$ (so the Mean Value Theorem applies on the segment $[\widehat{\beta}, \widehat{\beta}^\ast]$). Two skipped steps in the printed proof must be supplied for Lean 4 (Freedman (1981, Theorem 3.1)): (1) **Rigorous proof of $\frac{1}{\sqrt{n}}\sum _ {i=1}^n X _ i^\ast e _ i^\ast \xrightarrow{d^\ast} \mathrm{N}(0, \Omega)$:** One *cannot* apply `Theorem 10.4` directly to $X _ i \widehat{e} _ i$ as if they were i.i.d., because $\widehat{e} _ j = Y _ j - X _ j'\widehat{\beta} = e _ j - X _ j'(\widehat{\beta} - \beta)$ depends on the full-sample $\widehat{\beta}$! Instead, expand $X _ i^\ast e _ i^\ast = X _ i^\ast e _ {0,i}^\ast - X _ i^\ast X _ i^{\ast\prime}(\widehat{\beta} - \beta)$ where $e _ {0,i}^\ast = e _ {I _ i^\ast}$ resamples the genuine i.i.d. population projection errors $e _ j = Y _ j - X _ j'\beta$; subtracting the sample normal equation $0 = \frac{1}{n}\sum _ {j=1}^n X _ j \widehat{e} _ j = \frac{1}{n}\sum _ {j=1}^n X _ j e _ j - (\frac{1}{n}\sum _ {j=1}^n X _ j X _ j')(\widehat{\beta} - \beta)$ multiplied by $\sqrt{n}$ gives the exact identity $\frac{1}{\sqrt{n}}\sum _ {i=1}^n X _ i^\ast e _ i^\ast = \frac{1}{\sqrt{n}}\sum _ {i=1}^n \negthinspace\left(X _ i^\ast \mkern0mu e _ {0,i}^\ast - \frac{1}{n}\sum _ {j=1}^n X _ j e _ j\right) - \negthinspace\left(\frac{1}{n}\sum _ {i=1}^n \mkern0mu X _ i^\ast \mkern0mu X _ i^{\ast\prime} - \frac{1}{n}\sum _ {j=1}^n X _ j X _ j'\right)\negthinspace\sqrt{n}(\widehat{\beta} - \beta)$. Under `Assumption 7.2`, Cauchy–Schwarz gives $𝔼[\Vert X _ 1 e _ 1\Vert^2] \le (𝔼[\Vert X _ 1\Vert^4]𝔼[e _ 1^4])^{1/2} \lt \infty$, so `Theorem 10.4` on the i.i.d. vectors $W _ j = X _ j e _ j$ yields $\frac{1}{\sqrt{n}}\sum _ {i=1}^n (X _ i^\ast e _ {0,i}^\ast - \bar{W}) \xrightarrow{d^\ast} \mathrm{N}(0, \Omega)$, while `Theorem 10.2` on $X _ j X _ j'$ ($𝔼[\Vert X _ 1\Vert^2] \lt \infty$) gives $\frac{1}{n}\sum _ {i=1}^n X _ i^\ast X _ i^{\ast\prime} - \frac{1}{n}\sum _ {j=1}^n X _ j X _ j' \xrightarrow{p^\ast} 0$ and `Theorem 7.3` + `Theorem 10.1` gives $\sqrt{n}(\widehat{\beta} - \beta) = O _ {p^\ast}(1)$, so the remainder is $o _ {p^\ast}(1)$ and Bootstrap Slutsky (`Definition 10.2`) yields $\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) \xrightarrow{d^\ast} 𝑸^{-1}\mathrm{N}(0, \Omega) \stackrel{d}{=} \mathrm{N}(0, 𝑽 _ \beta)$! *(2) Verification of* $n\widehat{𝑽} _ \beta^\ast \xrightarrow{p^\ast} 𝑽 _ \beta$ *(for HC0/HC1):* On the bootstrap sample, the bootstrap OLS residual is $\widehat{e} _ i^\ast = Y _ i^\ast - X _ i^{\ast\prime}\widehat{\beta}^\ast = e _ {0,i}^\ast - X _ i^{\ast\prime}(\widehat{\beta}^\ast - \beta)$; since $\widehat{\beta}^\ast - \beta = (\widehat{\beta}^\ast - \widehat{\beta}) + (\widehat{\beta} - \beta) \xrightarrow{p^\ast} 0$ and $𝔼[\Vert X _ 1\Vert^2 e _ 1^2] \lt \infty$, $𝔼[\Vert X _ 1\Vert^3 \vert e _ 1\vert] \le (𝔼[\Vert X _ 1\Vert^4])^{3/4}(𝔼[e _ 1^4])^{1/4} \lt \infty$, and $𝔼[\Vert X _ 1\Vert^4] \lt \infty$, expanding $\frac{1}{n}\sum _ {i=1}^n X _ i^\ast X _ i^{\ast\prime}\widehat{e} _ i^{\ast2}$ around $\frac{1}{n}\sum _ {i=1}^n X _ i^\ast X _ i^{\ast\prime} e _ {0,i}^{\ast2} \xrightarrow{p^\ast} \Omega$ (`Theorem 10.2`) shows the cross and quadratic terms in $(\widehat{\beta}^\ast - \beta)$ are $O _ {p^\ast}(1) o _ {p^\ast}(1) = o _ {p^\ast}(1)$, so $\widehat{\Omega}^\ast \xrightarrow{p^\ast} \Omega$, $n\widehat{𝑽} _ \beta^\ast \xrightarrow{p^\ast} 𝑽 _ \beta$, $n\widehat{𝑽} _ \theta^\ast = 𝑹(\widehat{\beta}^\ast)'(n\widehat{𝑽} _ \beta^\ast)𝑹(\widehat{\beta}^\ast) \xrightarrow{p^\ast} 𝑽 _ \theta$, and under `Assumption 7.4` ($V _ \theta \gt 0$ for $q = 1$), $T^\ast \xrightarrow{d^\ast} \mathrm{N}(0, 1)$.

**Note.** Section 10.28 derives the joint limits first, then collects them in this box. Section 10.28 Bootstrap Regression Asymptotic Theory. Source passage: Ch_10/Ch_10.md, lines 1496-1512; proof lines 1461-1494; manuscript p. 294.

**Note (references).** (1) Freedman, David A. (1981): “Bootstrapping regression models,” *The Annals of Statistics*, 9, 1218-1228. · [DOI 10.1214/aos/1176345638](https://doi.org/10.1214/aos/1176345638)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/PairsBootstrapRegression.lean#L154-L252)
