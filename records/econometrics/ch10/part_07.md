[Econometrics: records](../README.md) / [`ch10`](../ch10.md) / part 7 of 7

### Procedure (10.27 trimming the regression design)

**Depends on:** Definition (10.27 pairs bootstrap)

**Statement.**
The standard approach to circumvent this problem is to compute $\widehat{\beta}^{\ast}$ only if $𝑿^{\ast \prime} 𝑿^{\ast}$ is non-singular as defined by a conventional numerical tolerance and treat it as missing otherwise. A better solution is to define a tolerance which bounds $𝑿^{\ast \prime} 𝑿^{\ast}$ away from non-singularity. Define the ratio of the smallest eigenvalue of the bootstrap design matrix to that of the data design matrix

$$
    \lambda^{\ast}=\frac{\lambda _ {\min }\left(𝑿^{\ast \prime} 𝑿^{\ast}\right)}{\lambda _ {\min }\left(𝑿^{\prime} 𝑿\right)} .
$$

If, in a given bootstrap replication, $\lambda^{\ast}\lt\tau$ is smaller than a given tolerance (Shao and Tu (1995, p. 291) recommend $\tau=1 / 2$ ) then the estimator can be treated as missing, or we can define the trimming rule

$$
    \widehat{\beta}^{\ast}=\left\lbrace\begin{array}{cc}
    \widehat{\beta}^{\ast} & \text { if } \lambda^{\ast} \geq \tau \cr
    \widehat{\beta} & \text { if } \lambda^{\ast}\lt\tau .
    \end{array}\right. \qquad (10.34)
$$

This ensures that the bootstrap estimator $\widehat{\beta}^{\ast}$ will be well behaved.

**Note (printed slip).** The text prints “a tolerance which bounds $𝑿^{\ast \prime} 𝑿^{\ast}$ away from non-singularity”. Read “away from singularity”: the rule keeps the bootstrap estimate only when $\lambda^{\ast} \geq \tau$, that is when the smallest eigenvalue of $𝑿^{\ast \prime} 𝑿^{\ast}$ is not too small.

**Note (addendum).** Mathematical completion: Fix any tolerance $\tau \in (0, 1)$ (such as $\tau = 1/2$). Under `Assumption 7.1` ($𝑸 _ {XX} = 𝔼[XX'] \gt 0$), `Theorem 7.1` gives $\lambda _ {\min}(n^{-1}𝑿'𝑿) \xrightarrow{p} \lambda _ {\min}(𝑸 _ {XX}) \gt 0$ and `Theorem 10.2` gives $n^{-1}𝑿^{\ast\prime}𝑿^\ast - n^{-1}𝑿'𝑿 \xrightarrow{p^\ast} 0$; by Weyl's eigenvalue perturbation inequality $\vert\lambda _ {\min}(𝑨) - \lambda _ {\min}(𝑩)\vert \le \Vert 𝑨 - 𝑩\Vert _ 2$ (Horn and Johnson (2012, Corollary 4.3.15)), $\lambda^\ast = \frac{\lambda _ {\min}(n^{-1}𝑿^{\ast\prime}𝑿^\ast)}{\lambda _ {\min}(n^{-1}𝑿'𝑿)} \xrightarrow{p^\ast} 1 \gt \tau$, so $ℙ^\ast(\lambda^\ast \lt \tau) \xrightarrow{p} 0$ and the trimmed estimator $\widehat{\beta} _ {\mathrm{trim}}^\ast$ in (10.34) satisfies $\sqrt{n}(\widehat{\beta} _ {\mathrm{trim}}^\ast - \widehat{\beta}^\ast) = -\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta})\mathbb{1}\lbrace\lambda^\ast \lt \tau\rbrace \xrightarrow{p^\ast} 0$ (leaving the first-order asymptotic distribution unchanged), while on $\lbrace\lambda^\ast \ge \tau\rbrace$ we have the deterministic spectral bound $\Vert(n^{-1}𝑿^{\ast\prime}𝑿^\ast)^{-1}\Vert _ 2 \le [\tau \lambda _ {\min}(n^{-1}𝑿'𝑿)]^{-1}$, which bounds $\Vert\widehat{\beta} _ {\mathrm{trim}}^\ast - \widehat{\beta}\Vert _ 2 \le [\tau \lambda _ {\min}(n^{-1}𝑿'𝑿)]^{-1} \Vert n^{-1}\sum _ {i=1}^n X _ i^\ast e _ i^\ast\Vert _ 2$ everywhere on $\Omega \times \Omega^\ast$ (Shao and Tu (1995, p. 291)).

**Note.** Section 10.27 Bootstrap Regression. Source passage: Ch_10/Ch_10.md, lines 1442-1457; manuscript p. 293-294.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Shao, Jun and Dongsheng Tu (1995): *The Jackknife and Bootstrap*, Springer. · [DOI 10.1007/978-1-4612-0795-5](https://doi.org/10.1007/978-1-4612-0795-5)

---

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

---

### Definition (10.28 trimmed bootstrap regression variance)

**Depends on:** Definition (10.14 trimmed bootstrap variance), Definition (10.27 pairs bootstrap)

**Statement.**
To justify bootstrap standard errors we also need to verify the uniform square integrability of $\widehat{\beta}^{\ast}$ and $\widehat{\theta}^{\ast}$. This is technically challenging because the least squares estimator involves matrix inversion which is not globally continuous. A partial solution is to use the trimmed estimator (10.34). This bounds the moments of $\widehat{\beta}^{\ast}$ by those of $n^{-1} \sum _ {i=1}^{n} X _ {i}^{\ast} e _ {i}^{\ast}$. Since this is a sample mean, Theorem 10.10 applies and $\widehat{𝑽} _ {\beta}^{\ast}$ is bootstrap consistent for $𝑽 _ {\beta}$. However, this does not ensure that $\widehat{𝑽} _ {\theta}^{\ast}$ will be consistent for $\widehat{𝑽} _ {\theta}$ unless the function $r(x)$ satisfies the conditions of Theorem 10.10. For general applications use a trimmed estimator for the bootstrap variance. For some $\tau _ {n}=O\left(e^{n / 8}\right)$ define

$$
    \begin{aligned}
    Z _ {n}^{\ast} & =\sqrt{n}\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) \cr
    Z^{\ast \ast} & =z^{\ast} \mathbb{1}\left\lbrace\left\Vert Z _ {n}^{\ast}\right\Vert \leq \tau _ {n}\right\rbrace \cr
    Z^{\ast \ast} & =\frac{1}{B} \sum _ {b=1}^{B} Z^{\ast \ast}(b) \cr
    \widehat{𝑽} _ {\theta}^{\text {boot, } \tau} & =\frac{1}{B-1} \sum _ {b=1}^{B}\left(Z^{\ast \ast}(b)-Z^{\ast \ast}\right)\left(Z^{\ast \ast}(b)-Z^{\ast \ast}\right)^{\prime} .
    \end{aligned}
$$

The matrix $\widehat{𝑽} _ {\theta}^{\text {boot }}$ is a trimmed bootstrap estimator of the variance of $Z _ {n}=\sqrt{n}(\widehat{\theta}-\theta)$. The associated bootstrap standard error for $\widehat{\theta}$ (in the scalar case) is $s(\widehat{\theta})=\sqrt{n^{-1} \widehat{𝑽} _ {\theta}^{\text {boot }}}$.

**Referenced equations:**

$$
    \widehat{\beta}^{\ast}=\left\lbrace\begin{array}{cc}
    \widehat{\beta}^{\ast} & \text { if } \lambda^{\ast} \geq \tau \cr
    \widehat{\beta} & \text { if } \lambda^{\ast}\lt\tau .
    \end{array}\right. \qquad (10.34)
$$

**Note (printed slip).** In the display defining the trimmed estimator, the second line prints $Z^{\ast \ast}=z^{\ast} \mathbb{1}\left\lbrace\left\Vert Z _ {n}^{\ast}\right\Vert \leq \tau _ {n}\right\rbrace$: read $Z^{\ast \ast}=Z _ {n}^{\ast} \mathbb{1}\left\lbrace\left\Vert Z _ {n}^{\ast}\right\Vert \leq \tau _ {n}\right\rbrace$. The third line and the terms subtracted in the fourth line use the same symbol $Z^{\ast \ast}$ for the average of the $B$ trimmed draws: read that average with a bar, $\bar{Z}^{\ast \ast}=\frac{1}{B} \sum _ {b=1}^{B} Z^{\ast \ast}(b)$.

**Note (printed slip).** After the display, the trimmed estimator and its standard error are printed as $\widehat{𝑽} _ {\theta}^{\text{boot}}$, without $\tau$. The estimator just defined is $\widehat{𝑽} _ {\theta}^{\text{boot},\tau}$. After Theorem 10.19 the book uses $\widehat{𝑽} _ {\theta}^{\text{boot}}$ for the untrimmed estimator.

**Note (addendum).** Mathematical completion: Notice why design trimming (10.34) alone makes $n\widehat{𝑽} _ {\widehat{\beta} _ {\mathrm{trim}}}^{\mathrm{boot}}$ consistent without trimming $Z _ n^\ast$: on $\lbrace\lambda^\ast \ge \tau\rbrace$, $\sqrt{n}(\widehat{\beta} _ {\mathrm{trim}}^\ast - \widehat{\beta}) = (n^{-1}𝑿^{\ast\prime}𝑿^\ast)^{-1}(n^{-1/2}\sum _ {i=1}^n X _ i^\ast e _ i^\ast)$ satisfies $\Vert\sqrt{n}(\widehat{\beta} _ {\mathrm{trim}}^\ast - \widehat{\beta})\Vert^4 \le [\tau\lambda _ {\min}(n^{-1}𝑿'𝑿)]^{-4} \Vert n^{-1/2}\sum _ {i=1}^n X _ i^\ast e _ i^\ast\Vert^4$ (and vanishes on $\lbrace\lambda^\ast \lt \tau\rbrace$), whose conditional expectation $𝔼^\ast[\Vert\sqrt{n}(\widehat{\beta} _ {\mathrm{trim}}^\ast - \widehat{\beta})\Vert^4] = O _ p(1)$ under `Assumption 7.2` by Rosenthal's inequality as in `Result (10.13 variance consistency for the mean)`! For a nonlinear transformation $\widehat{\theta}^\ast = r(\widehat{\beta}^\ast)$ whose derivatives are not globally bounded (such as a ratio $\beta _ 1/\beta _ 2$), output trimming $Z _ n^{\ast\ast} = Z _ n^\ast \mathbb{1}\lbrace\Vert Z _ n^\ast\Vert \le \tau _ n\rbrace$ with $\tau _ n \to \infty$ and $\tau _ n = O(\exp(c n^{1/2}))$ is additionally required.

**Note.** Section 10.28 Bootstrap Regression Asymptotic Theory. Source passage: Ch_10/Ch_10.md, lines 1516-1527; manuscript p. 295.

---

### Theorem 10.19

**Depends on:** Definition (10.28 trimmed bootstrap regression variance), Theorem 10.11, Theorem 10.12, Assumption 7.2, Assumption 7.3

**Regime.** i.i.d. regression and trimmed variance; inherited: Assumptions 7.2 and 7.3.

**Delivers.** Consistency of the trimmed covariance estimator for the transformed regression parameter.

**Statement.**
**Theorem 10.19** Under Assumption 7.2 and 7.3, as $n \rightarrow \infty, \widehat{𝑽} _ {\theta}^{\text {boot, } \tau} \xrightarrow[p^{\ast}]{ } 𝑽 _ {\theta}$.

**Proof.**
By an application of Theorems 10.11 and 10.12, we find that this estimator $\widehat{𝑽} _ {\theta}^{\text {boot }}$ is consistent for the asymptotic variance.

**Note (printed slip).** The sentence before the theorem prints “this estimator $\widehat{𝑽} _ {\theta}^{\text{boot}}$ is consistent”, without $\tau$. It refers to the trimmed estimator $\widehat{𝑽} _ {\theta}^{\text{boot},\tau}$ of the theorem.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.19`): To deduce `Theorem 10.19` rigorously from `Theorem 10.11` and `Theorem 10.12`, embed OLS and $\widehat{\theta} = r(\widehat{\beta})$ into the smooth function model of `Theorem 10.7`: stack $h(Y _ i, X _ i) = (\mathop{\mathrm{vec}}\nolimits(X _ i X _ i')', (X _ i Y _ i)')' \in ℝ^{k^2 + k}$; under `Assumption 7.2` ($𝔼[Y^4] \lt \infty$, $𝔼[\Vert X\Vert^4] \lt \infty$, $𝑸 _ {XX} = 𝔼[XX'] \gt 0$), we have $𝔼[\Vert h(Y _ 1, X _ 1)\Vert^2] = 𝔼[\Vert X _ 1\Vert^4 + \Vert X _ 1\Vert^2 Y _ 1^2] \le \frac{3}{2}𝔼[\Vert X _ 1\Vert^4] + \frac{1}{2}𝔼[Y _ 1^4] \lt \infty$! On the open set $U _ Q = \lbrace(\mathop{\mathrm{vec}}\nolimits(𝑨)', 𝒃')' \in ℝ^{k^2 + k} : \frac{1}{2}(𝑨 + 𝑨') \gt 0\rbrace$ containing $\mu = (\mathop{\mathrm{vec}}\nolimits(𝑸 _ {XX})', 𝔼[XY]')'$, the map $\beta(𝑨, 𝒃) = [\frac{1}{2}(𝑨 + 𝑨')]^{-1}𝒃$ is $C^\infty$ by Cramer's rule, so assuming $r$ is $C^1$ on an open neighborhood of the true $\beta$ (`Assumption 7.3`), the composite function $g = r \circ \beta$ is $C^1$ on an open neighborhood $U \subset U _ Q$ of $\mu$ with $\widehat{\theta} = g(\bar{h} _ n)$ and $\widehat{\theta}^\ast = g(\bar{h} _ n^\ast)$ (defining $Z _ n^\ast = 0$ on $\lbrace\bar{h} _ n^\ast \notin U _ Q\rbrace$, which lies inside $\lbrace\Vert\bar{h} _ n^\ast - \bar{h} _ n\Vert \gt \eta\rbrace$ for small ${\eta \gt 0}$ on $\lbrace\lambda _ {\min}(n^{-1}𝑿'𝑿) \ge \frac{1}{2}\lambda _ {\min}(𝑸 _ {XX})\rbrace$). Provided the trimming sequence satisfies $\tau _ n \to \infty$ and $\tau _ n = O(\exp(c n^{1/2}))$ (as repaired in `Theorem 10.12`), `Theorem 10.12` yields $\mathop{\mathrm{var}}\nolimits^\ast[Z _ n^{\ast\ast}] \xrightarrow{p^\ast} 𝑽 _ \theta$ as $n \to \infty$, and for the $B$-draw estimator $\widehat{𝑽} _ \theta^{\mathrm{boot},\tau}$ in `Definition (10.28 trimmed bootstrap regression variance)` with $B = B _ n$ satisfying $\tau _ n^4 / B _ n \to 0$ (e.g. $\tau _ n = c _ 0 n^\kappa$ and $B _ n n^{-4\kappa} \to \infty$, or iterated $\lim _ {n \to \infty}\mathop{\mathrm{plim}}\nolimits _ {B \to \infty}$), conditional Chebyshev as in `Theorem 10.11` gives $\widehat{𝑽} _ \theta^{\mathrm{boot},\tau} - \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^{\ast\ast}] \xrightarrow{p^\ast} 0$ and hence $\widehat{𝑽} _ \theta^{\mathrm{boot},\tau} \xrightarrow{p^\ast} 𝑽 _ \theta$.

**Note.** The argument is in the running text on working-copy line 1529. Section 10.28 Bootstrap Regression Asymptotic Theory. Source passage: Ch_10/Ch_10.md, lines 1531-1531; proof lines 1529-1529; manuscript p. 295.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/TrimmedRegressionBootstrap.lean#L84-L131). Also: [`theorem_10_19_ideal`](../../../lean/Hansen_METRICS/Ch10/TrimmedRegressionBootstrap.lean#L133-L181)

---

### Definition (10.29 residual bootstrap)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
Take the linear regression model

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid X] & =0 .
    \end{aligned}
$$

What is special about this model is the conditional mean restriction. The nonparametric bootstrap (which samples the pairs $\left(Y _ {i}^{\ast}, X _ {i}^{\ast}\right)$ i.i.d. from the original observations) does not make use of this restriction. Consequently the bootstrap distribution for $\left(Y^{\ast}, X^{\ast}\right)$ does not satisfy the conditional mean restriction and therefore does not satisfy the linear regression assumption. To improve precision it seems reasonable to impose the conditional mean restriction on the bootstrap distribution.

A natural approach is to hold the regressors $X _ {i}$ fixed and then draw the errors $e _ {i}^{\ast}$ in some way which imposes a conditional mean of zero. The simplest approach is to draw the errors independent from the regressors, perhaps from the empirical distribution of the residuals. This procedure is known as the **residual bootstrap**. However, this imposes independence of the errors from the regressors which is much stronger than the conditional mean assumption. This is generally undesirable.

**Note (addendum).** Mathematical completion: Two critical caveats govern the residual bootstrap (Freedman (1981, Section 2)): (i) if the regression design $X _ i$ does **not** include an intercept (or variables spanning the constant vector $𝟏 _ n$), the raw OLS residuals $\widehat{e} _ i = Y _ i - X _ i'\widehat{\beta}$ need *not* satisfy $\frac{1}{n}\sum _ {i=1}^n \widehat{e} _ i = 0$, so drawing $e _ i^\ast$ from $\lbrace\widehat{e} _ 1, \dots, \widehat{e} _ n\rbrace$ violates $𝔼^\ast[e _ i^\ast \mid 𝑿] = 0$ unless one first recenters $\widetilde{e} _ i = \widehat{e} _ i - \bar{\widehat{e}}$ (and optionally rescales by $(1 - k/n)^{-1/2}$); and (ii) because $e _ 1^\ast, \dots, e _ n^\ast$ are drawn i.i.d. *independently* of $𝑿$ with common variance $\widetilde{\sigma}^2 = \frac{1}{n}\sum _ {j=1}^n (\widehat{e} _ j - \bar{\widehat{e}})^2 \xrightarrow{p} 𝔼[e _ 1^2] = \sigma^2$, the conditional covariance of $\sqrt{n}(\widehat{\beta} _ {\mathrm{res}}^\ast - \widehat{\beta})$ equals $\widetilde{\sigma}^2 (n^{-1}𝑿'𝑿)^{-1} \xrightarrow{p} \sigma^2 𝑸 _ {XX}^{-1}$, which is **first-order inconsistent** whenever $𝔼[e _ i^2 \mid X _ i]$ is heteroskedastic ($\sigma^2 𝑸 _ {XX}^{-1} \neq 𝑸 _ {XX}^{-1}\boldsymbol{\Omega}𝑸 _ {XX}^{-1}$)!

**Note.** Section 10.29 Wild Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1537-1548; manuscript p. 295-296.

**Note (references).** (1) Freedman, David A. (1981): “Bootstrapping regression models,” *The Annals of Statistics*, 9, 1218-1228. · [DOI 10.1214/aos/1176345638](https://doi.org/10.1214/aos/1176345638)

---

### Definition (10.29 wild bootstrap)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
A method which imposes the conditional mean restriction while allowing general heteroskedasticity is the **wild bootstrap**. It was proposed by Liu (1988) and extended by Mammon (1993). The method uses auxiliary random variables $\xi^{\ast}$ which are i.i.d., mean zero, and variance 1. The bootstrap observations are then generated as $Y _ {i}^{\ast}=X _ {i}^{\prime} \widehat{\beta}+e _ {i}^{\ast}$ with $e _ {i}^{\ast}=\widehat{e} _ {i} \xi _ {i}^{\ast}$, where the regressors $X _ {i}$ are held fixed at their sample values, $\widehat{\beta}$ is the sample least squares estimator, and $\widehat{e} _ {i}$ are the least squares residuals, which are also held fixed at their sample values.

**Note (addendum).** Mathematical completion: Note the minor spelling slip "Mammon (1993)" for Mammen (1993) (building on Wu (1986) and Liu (1988)). Formally, conditional on $𝒳 _ n = (𝒀, 𝑿)$, the wild bootstrap holds $𝑿$, $\widehat{\beta}$, and $\widehat{𝒆}$ fixed, draws $\xi _ 1^\ast, \dots, \xi _ n^\ast$ i.i.d. on $(\Omega^\ast, ℱ^\ast, ℙ^\ast)$ independently of $𝒳 _ n$ with $𝔼^\ast[\xi _ i^\ast] = 0$ and $𝔼^\ast[\xi _ i^{\ast2}] = 1$, and sets $\widehat{\beta}^\ast = (𝑿'𝑿)^{-1}𝑿'𝒀^\ast = \widehat{\beta} + (𝑿'𝑿)^{-1}\sum _ {i=1}^n X _ i \widehat{e} _ i \xi _ i^\ast$, which **never suffers from singular bootstrap design matrices** as long as full-sample $𝑿'𝑿 \gt 0$! In small or high-leverage samples, Davidson and Flachaire (2008) recommend replacing $\widehat{e} _ i$ by HC2/HC3-rescaled residuals $\widehat{e} _ i / (1 - h _ {ii})^{1/2}$ or $\widehat{e} _ i / (1 - h _ {ii})$ so $\mathop{\mathrm{var}}\nolimits^\ast(\widehat{\beta}^\ast \mid 𝒳 _ n)$ equals $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC2}}$ or $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC3}}$ rather than downward-biased $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}}$.

**Note.** Section 10.29 Wild Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1550-1550; manuscript p. 296.

**Note (references).** (1) Davidson, Russell and Emmanuel Flachaire (2008): “The wild bootstrap, tamed at last,” *Journal of Econometrics*, 146, 162-169. · [DOI 10.1016/j.jeconom.2008.08.003](https://doi.org/10.1016/j.jeconom.2008.08.003) (2) Liu, Regina Y. (1988): “Bootstrap procedures under some non-I.I.D. models,” *Annals of Statistics*, 16, 1696-1708. · [DOI 10.1214/aos/1176351062](https://doi.org/10.1214/aos/1176351062) (3) Mammen, Enno (1993): “Bootstrap and wild bootstrap for high dimensional linear models,” *Annals of Statistics*, 21, 255-285. · [DOI 10.1214/aos/1176349025](https://doi.org/10.1214/aos/1176349025) (4) Mammen, Enno (1993): “Bootstrap and wild bootstrap for high dimensional linear models,” *The Annals of Statistics*, 21, 255-285. · [DOI 10.1214/aos/1176349025](https://doi.org/10.1214/aos/1176349025) (5) Wu, C. F. J. (1986): “Jackknife, bootstrap and other resampling methods in regression analysis,” *The Annals of Statistics*, 14, 1261-1295. · [DOI 10.1214/aos/1176350142](https://doi.org/10.1214/aos/1176350142)

---

### Result (10.29 wild bootstrap mean and variance)

**Depends on:** Definition (10.29 wild bootstrap)

**Regime.** Fixed regressors, independent wild multipliers with mean zero and unit variance.

**Delivers.** Correct first two conditional moments and the White covariance estimator.

**Statement.**
Thus the wild bootstrap replicates the appropriate first and second moments of the distribution.

**Proof.**
This algorithm generates bootstrap errors $e _ {i}^{\ast}$ which are conditionally mean zero. Thus the bootstrap pairs $\left(Y _ {i}^{\ast}, X _ {i}\right)$ satisfy a linear regression with the "true" coefficient of $\widehat{\beta}$. The conditional variance of the wild bootstrap errors $e _ {i}^{\ast}$ are $𝔼^{\ast}\left[e _ {i}^{\ast 2} \mid X _ {i}\right]=\hat{e} _ {i}^{2}$. This means that the conditional variance of the bootstrap estimator $\widehat{\beta}^{\ast}$ is

$$
    𝔼^{\ast}\left[\left(\widehat{\beta}^{\ast}-\widehat{\beta}\right)\left(\widehat{\beta}^{\ast}-\widehat{\beta}\right)^{\prime} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1}
$$

which is the White estimator of the variance of $\widehat{\beta}$.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.29 wild bootstrap mean and variance)`): Assuming $𝑿'𝑿 \gt 0$ on the observed sample and $\xi _ 1^\ast, \dots, \xi _ n^\ast$ conditionally independent given $𝒳 _ n$ with $𝔼^\ast[\xi _ i^\ast] = 0$ and $𝔼^\ast[\xi _ i^{\ast2}] = 1$, we have $𝔼^\ast[e _ i^\ast \mid 𝒳 _ n] = \widehat{e} _ i 𝔼^\ast[\xi _ i^\ast] = 0$, $𝔼^\ast[e _ i^{\ast2} \mid 𝒳 _ n] = \widehat{e} _ i^2 𝔼^\ast[\xi _ i^{\ast2}] = \widehat{e} _ i^2$, and $𝔼^\ast[e _ i^\ast e _ j^\ast \mid 𝒳 _ n] = \widehat{e} _ i \widehat{e} _ j 𝔼^\ast[\xi _ i^\ast]𝔼^\ast[\xi _ j^\ast] = 0$ for $i \neq j$ (noting that conditioning is on the full sample $𝒳 _ n = (𝒀, 𝑿)$, not merely $𝑿$, because $\widehat{\beta}$ and $\widehat{e} _ i$ are functions of $𝒀$ as well as $𝑿$!). Hence $\widehat{\beta}^\ast - \widehat{\beta} = (𝑿'𝑿)^{-1}\sum _ {i=1}^n X _ i \widehat{e} _ i \xi _ i^\ast$ has $𝔼^\ast[\widehat{\beta}^\ast - \widehat{\beta} \mid 𝒳 _ n] = 0$ and $𝔼^\ast[(\widehat{\beta}^\ast - \widehat{\beta})(\widehat{\beta}^\ast - \widehat{\beta})' \mid 𝒳 _ n] = (𝑿'𝑿)^{-1}\negthinspace\left(\sum _ {i=1}^n X _ i X _ i' \mkern0mu \widehat{e} _ i^2\right)\negthinspace(𝑿'𝑿)^{-1} = \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}}$; moreover under `Assumption 7.2` since $n^{-1/2}\max _ {i \le n}\Vert X _ i\widehat{e} _ i\Vert \xrightarrow{p} 0$ (`Theorem 6.15`) and $𝔼[\xi _ 1^{\ast2}] = 1$, Lindeberg's CLT (`Theorem 6.4`) applied conditionally along subsequences gives $\sqrt{n}(\widehat{\beta}^\ast - \widehat{\beta}) \xrightarrow{d^\ast} \mathrm{N}(0, 𝑽 _ \beta)$ and $T^\ast \xrightarrow{d^\ast} \mathrm{N}(0, 1)$ under `Assumption 7.4`.

**Note.** The argument is in the running text on working-copy lines 1552–1558. Section 10.29 Wild Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1559-1559; proof lines 1552-1558; manuscript p. 296.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L156-L214). Also: [`result_10_29_wild_bootstrap_mean_variance_of_uncorrelated`](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L216-L271)

---

### Definition (10.29 Rademacher and Mammen multipliers)

**Depends on:** Definition (10.29 wild bootstrap)

**Statement.**
Two distributions have been proposed for the auxilary variables $\xi _ {i}^{\ast}$ both of which are two-point discrete distributions. The first are **Rademacher** random variables which satisfy $ℙ\left[\xi^{\ast}=1\right]=\frac{1}{2}$ and $ℙ\left[\xi^{\ast}=-1\right]= \frac{1}{2}$. The second is the Mammen (1993) two-point distribution

$$
    \begin{aligned}
    & ℙ\left[\xi^{\ast}=\frac{1+\sqrt{5}}{2}\right]=\frac{\sqrt{5}-1}{2 \sqrt{5}} \cr
    & ℙ\left[\xi^{\ast}=\frac{1-\sqrt{5}}{2}\right]=\frac{\sqrt{5}+1}{2 \sqrt{5}} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Let $\varphi = \frac{1+\sqrt{5}}{2}$ and $\bar{\varphi} = \frac{1-\sqrt{5}}{2}$ ($\varphi + \bar{\varphi} = 1$, $\varphi\bar{\varphi} = -1$, $\varphi - \bar{\varphi} = \sqrt{5}$) with weights $p _ + = \frac{\sqrt{5}-1}{2\sqrt{5}} = -\frac{\bar{\varphi}}{\sqrt{5}} \approx 0.2763932$ and $p _ - = \frac{\sqrt{5}+1}{2\sqrt{5}} = \frac{\varphi}{\sqrt{5}} \approx 0.7236068$ ($p _ + + p _ - = 1$). Direct algebraic check for Mammen (1993): $𝔼[\xi^\ast] = \frac{\varphi(\sqrt{5}-1) + \bar{\varphi}(\sqrt{5}+1)}{2\sqrt{5}} = \frac{2 - 2}{2\sqrt{5}} = 0$; $𝔼[\xi^{\ast2}] = \frac{\varphi^2(-\bar{\varphi}) + \bar{\varphi}^2\varphi}{\sqrt{5}} = \frac{-\varphi\bar{\varphi}(\varphi - \bar{\varphi})}{\sqrt{5}} = 1$; $𝔼[\xi^{\ast3}] = \frac{\varphi^3(-\bar{\varphi}) + \bar{\varphi}^3\varphi}{\sqrt{5}} = \frac{-\varphi\bar{\varphi}(\varphi^2 - \bar{\varphi}^2)}{\sqrt{5}} = \varphi + \bar{\varphi} = 1$; and $𝔼[\xi^{\ast4}] = \frac{\varphi^3 - \bar{\varphi}^3}{\sqrt{5}} = \varphi^2 + \varphi\bar{\varphi} + \bar{\varphi}^2 = (\varphi + \bar{\varphi})^2 - \varphi\bar{\varphi} = 2$! By contrast, for Rademacher $\xi^\ast \in \lbrace-1, +1\rbrace$ with $p _ + = p _ - = 1/2$, $𝔼[\xi^\ast] = 0$, $𝔼[\xi^{\ast2}] = 1$, $𝔼[\xi^{\ast3}] = 0$, and $𝔼[\xi^{\ast4}] = 1$ (uniquely matching fourth moments while having zero conditional kurtosis variance $\mathop{\mathrm{var}}\nolimits^\ast(\xi^{\ast2}) = 0$).

**Note.** Section 10.29 Wild Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1561-1568; manuscript p. 296.

**Note (references).** (1) Mammen, Enno (1993): “Bootstrap and wild bootstrap for high dimensional linear models,” *Annals of Statistics*, 21, 255-285. · [DOI 10.1214/aos/1176349025](https://doi.org/10.1214/aos/1176349025)

---

### Result (10.29 wild bootstrap moment matching)

**Depends on:** Definition (10.29 Rademacher and Mammen multipliers), Result (10.29 wild bootstrap mean and variance)

**Regime.** Independent two-point multipliers, symmetric regression errors for matching four moments with Rademacher weights.

**Delivers.** Third- or fourth-moment matching and the indicated test refinements.

**Statement.**
Since the wild bootstrap matches the first three moments, the percentile-t interval and one-sided t-tests can be shown to achieve asymptotic refinements.

In this case the wild bootstrap should have even better performance, and additionally two-sided t-tests can be shown to achieve an asymptotic refinement. When the regression error is not symmetrically distributed these asymptotic refinements are not achieved. Limited simulation evidence for one-sided t-tests presented in Davidson and Flachaire (2008) suggests that the Rademacher distribution (used with the restricted wild bootstrap) has better performance and is their recommendation.

**Proof.**
The reasoning behind the Mammen distribution is that this choice implies $𝔼\left[\xi^{\ast 3}\right]=1$, which implies that the third central moment of $\widehat{\beta}^{\ast}$ matches the natural nonparametric estimator of the third central moment of $\widehat{\beta}$.

The reasoning behind the Rademacher distribution is that this choice implies $𝔼\left[\xi^{\ast 4}\right]=1$, which implies that the fourth central moment of $\widehat{\beta}^{\ast}$ matches the natural nonparametric estimator of the fourth central moment of $\widehat{\beta}$. If the regression errors $e$ are symmetrically distributed (so the third moment is zero) then the first four moments are matched.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.29 wild bootstrap moment matching)`): For $e _ i^\ast = \widehat{e} _ i \xi _ i^\ast$ conditional on $𝒳 _ n$, $𝔼^\ast[e _ i^{\ast r} \mid 𝒳 _ n] = \widehat{e} _ i^r 𝔼[\xi _ 1^{\ast r}]$ for every $r \in ℕ$: hence Mammen (1993) ($𝔼[\xi^{\ast3}] = 1$) gives $𝔼^\ast[e _ i^{\ast3} \mid 𝒳 _ n] = \widehat{e} _ i^3$, matching the empirical third moment $\frac{1}{n}\sum _ {i=1}^n X _ i^{\otimes 3} \widehat{e} _ i^3 \xrightarrow{p} 𝔼[X _ 1^{\otimes 3} e _ 1^3]$ that governs the $O(n^{-1/2})$ skewness polynomial $p _ 1(x)$ of asymmetric/one-sided studentized $t$-ratios (Liu (1988)), whereas Rademacher ($𝔼[\xi^{\ast3}] = 0$, $𝔼[\xi^{\ast4}] = 1$) gives $𝔼^\ast[e _ i^{\ast3} \mid 𝒳 _ n] = 0$ and $𝔼^\ast[e _ i^{\ast4} \mid 𝒳 _ n] = \widehat{e} _ i^4$, matching all four conditional moments whenever the true errors are conditionally symmetric ($𝔼[e _ i^3 \mid X _ i] = 0$, under which Davidson and Flachaire (2008, Theorem 1) show restricted Rademacher wild bootstrap achieves $O(n^{-3/2})$ error for symmetric tests, and exact randomization level when $X _ i$ is orthogonal to nuisance regressors!). One technical subtlety for Lean 4 (Kline and Santos (2012, Remark 3.2); Djogbenou, MacKinnon, and Nielsen (2019, Section 5)): because any two-point distribution places $(\xi^\ast, \xi^{\ast2})$ on a 2-atom curve, $(\xi _ i^\ast, \xi _ i^{\ast2})$ **violates Cramér's condition** conditional on $𝒳 _ n$ (in particular, for Rademacher $\xi _ i^{\ast2} \equiv 1$ is non-random, so $\sum _ {i=1}^n X _ i X _ i' e _ i^{\ast2} \equiv \sum _ {i=1}^n X _ i X _ i' \widehat{e} _ i^2$ varies only through $\widehat{\beta}^\ast - \widehat{\beta}$!), meaning rigorous Edgeworth expansions beyond formal cumulant matching require either continuous auxiliary perturbations (Liu (1988)'s shifted Gamma multipliers) or non-Cramér randomized/empirical-process smoothing arguments (Mammen (1993)).

**Note.** The argument is in the running text on working-copy lines 1570–1573. Section 10.29 Wild Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1571-1571, 1574-1574; proof lines 1570-1570, 1573-1573; manuscript p. 296.

**Note (references).** (1) Davidson, Russell and Emmanuel Flachaire (2008): “The wild bootstrap, tamed at last,” *Journal of Econometrics*, 146, 162-169. · [DOI 10.1016/j.jeconom.2008.08.003](https://doi.org/10.1016/j.jeconom.2008.08.003) (2) Djogbenou, A.A., MacKinnon, J.G. and Nielsen, M.Ø. (2019). "Asymptotic theory and wild bootstrap inference with clustered errors." Journal of Econometrics, 212(2), 393-412. · [DOI 10.1016/j.jeconom.2019.04.035](https://doi.org/10.1016/j.jeconom.2019.04.035) (3) Kline, Patrick and Andres Santos (2012): “A score based approach to wild bootstrap inference,” *Journal of Econometric Methods*, 1, 23-41. · [DOI 10.1515/2156-6674.1006](https://doi.org/10.1515/2156-6674.1006) (4) Liu, Regina Y. (1988): “Bootstrap procedures under some non-I.I.D. models,” *Annals of Statistics*, 16, 1696-1708. · [DOI 10.1214/aos/1176351062](https://doi.org/10.1214/aos/1176351062) (5) Mammen, Enno (1993): “Bootstrap and wild bootstrap for high dimensional linear models,” *Annals of Statistics*, 21, 255-285. · [DOI 10.1214/aos/1176349025](https://doi.org/10.1214/aos/1176349025)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapTestsAndRegression.lean#L304-L339)

---

### Definition (10.29 restricted wild bootstrap)

**Depends on:** Definition (10.29 wild bootstrap)

**Statement.**
For hypothesis testing improved precision can be obtained by the **restricted wild bootstrap**. Consider tests of the hypothesis $ℍ _ {0}: r(\beta)=0$. Let $\widetilde{\beta}$ be a CLS or EMD estimator of $\beta$ subject to the restriction $r(\widetilde{\beta})=0$. Let $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta}$ be the constrained residuals. The restricted wild bootstrap algorithm generates observations as $Y _ {i}^{\ast}=X _ {i}^{\prime} \widetilde{\beta}+e _ {i}^{\ast}$ with $e _ {i}^{\ast}=\widetilde{e} _ {i} \xi _ {i}^{\ast}$. With this modification $\widetilde{\beta}$ is the true value in the bootstrap universe so the null hypothesis $ℍ _ {0}$ holds. Thus bootstrap tests are constructed the same as for the parametric bootstrap using a restricted parameter estimator.

**Note (addendum).** Mathematical completion: Under $ℍ _ 0 : r(\beta _ 0) = \theta _ 0$ (e.g. linear $𝑹'\beta _ 0 = \theta _ 0$), the restricted OLS estimator $\widetilde{\beta}$ satisfies $r(\widetilde{\beta}) = \theta _ 0$ and $\widetilde{\beta} - \beta _ 0 = O _ p(n^{-1/2})$ with restricted residuals $\widetilde{e} _ i = Y _ i - X _ i'\widetilde{\beta}$; generating $Y _ i^\ast = X _ i'\widetilde{\beta} + \widetilde{e} _ i \xi _ i^\ast$ makes $\widetilde{\beta}$ the exact bootstrap population parameter ($r(\widetilde{\beta}) = \theta _ 0$), so the bootstrap $t$/Wald statistic **is centered at $\theta _ 0 = r(\widetilde{\beta})$** ($T^\ast = (r(\widehat{\beta}^\ast) - \theta _ 0)/s(r(\widehat{\beta}^\ast)){}$) while evaluating unrestricted $\widehat{\beta}^\ast$ and unrestricted residuals $\widehat{e} _ i^\ast = Y _ i^\ast - X _ i'\widehat{\beta}^\ast$ inside $s(r(\widehat{\beta}^\ast))$ (Davidson and Flachaire (2008) show this restricted wild bootstrap substantially outperforms unrestricted wild bootstrap in finite samples because $\widetilde{e} _ i$ estimates $e _ i$ under $ℍ _ 0$ without null-violating noise in the fitted mean).

**Note.** Section 10.29 Wild Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1576-1576; manuscript p. 296.

**Note (references).** (1) Davidson, Russell and Emmanuel Flachaire (2008): “The wild bootstrap, tamed at last,” *Journal of Econometrics*, 146, 162-169. · [DOI 10.1016/j.jeconom.2008.08.003](https://doi.org/10.1016/j.jeconom.2008.08.003)

---

### Definition (10.30 pairs cluster bootstrap)

**Depends on:** Definition (10.1 bootstrap), Definition (10.5 cluster-robust jackknife variance)

**Statement.**
Let $𝒀 _ {g}=\left(Y _ {1 g}, \ldots, Y _ {n _ {g} g}\right)^{\prime}$ and $𝑿 _ {g}=\left(X _ {1 g}, \ldots, X _ {n _ {g} g}\right)^{\prime}$ denote the $n _ {g} \times 1$ vector of dependent variables and $n _ {g} \times k$ matrix of regressors for the $g^{t h}$ cluster. A linear regression model using cluster notation is $𝒀 _ {g}= 𝑿 _ {g} \beta+𝒆 _ {g}$ where $𝒆 _ {g}=\left(e _ {1 g}, \ldots, e _ {n _ {g} g}\right)^{\prime}$ is an $n _ {g} \times 1$ error vector. The sample has $G$ cluster pairs $\left(𝒀 _ {g}, 𝑿 _ {g}\right)$.

The **pairs cluster bootstrap** samples $G$ cluster pairs $\left(𝒀 _ {g}, 𝑿 _ {g}\right)$ to create the bootstrap sample. Least squares is applied to the bootstrap sample to obtain the coefficient estimators. By repeating $B$ times bootstrap standard errors for coefficients estimates, or functions of the coefficient estimates, can be calculated. Percentile, BC percentile, and $\mathrm{BC} _ {a}$ confidence intervals can be calculated.

The $\mathrm{BC} _ {a}$ interval requires an estimator of the acceleration coefficient $a$ which is a scaled jackknife estimate of the third moment of the estimator. In the context of clustered observations the delete-cluster jackknife should be used for estimation of $a$.

Furthermore, on each bootstrap sample the cluster-robust standard errors can be calculated and used to compute bootstrap t-ratios, from which percentile-t confidence intervals can be calculated.

**Note (addendum).** Mathematical completion: Formally (Cameron, Gelbach, and Miller (2008)), conditional on the $G$ observed clusters $\lbrace(𝒀 _ g, 𝑿 _ g)\rbrace _ {g=1}^G$, the pairs cluster bootstrap draws $I _ 1^\ast, \dots, I _ G^\ast \stackrel{\mathrm{i.i.d.}}{\sim} \mathop{\mathrm{Uniform}}\nolimits(\lbrace1, \dots, G\rbrace)$ and stacks $(𝒀 _ {I _ g^\ast}, 𝑿 _ {I _ g^\ast})$ ($g = 1, \dots, G$); note that when cluster sizes $n _ g$ are heterogeneous, the total bootstrap observation count $N^\ast = \sum _ {g=1}^G n _ {I _ g^\ast}$ is **random** (with $𝔼^\ast[N^\ast] = n$), and when treatment is concentrated in few clusters (say $G _ 1$ treated clusters out of $G$), $𝑿^{\ast\prime}𝑿^\ast$ is singular with conditional probability at least $(1 - G _ 1/G)^G$ (e.g. $e^{-1} \approx 36.8{\char"25}$ if $G _ 1 = 1$, or $(1 - 2/G)^G \approx 13.5{\char"25}$ if $G _ 1 = 2$!). Moreover, if errors exhibit **two-way or multiway clustering** (e.g. state-by-year panels), one-way cluster resampling destroys cross-dimension correlation and is inconsistent; valid inference requires multiway bootstrap procedures (Cameron, Gelbach, and Miller (2011); Menzel (2021, Proposition 4.1 and Theorem 4.2)).

**Note.** Section 10.30 Bootstrap for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 1582-1588; manuscript p. 297.

**Note (references).** (1) Cameron, A. C., Gelbach, J. B., and Miller, D. L. (2011). "Robust Inference With Multiway Clustering." Journal of Business & Economic Statistics, 29(2), 238–249. · [DOI 10.1198/jbes.2010.07136](https://doi.org/10.1198/jbes.2010.07136) (2) Cameron, A. Colin, Johan B. Gelbach, and Douglas L. Miller (2008): “Bootstrap-based improvements for inference with clustered errors,” *Review of Economics and Statistics*, 90, 414-437. · [DOI 10.1162/rest.90.3.414](https://doi.org/10.1162/rest.90.3.414) (3) Menzel, K. (2021). "Bootstrap with cluster-dependence in two or more dimensions." Econometrica, 89(5), 2143-2188. · [DOI 10.3982/ECTA15383](https://doi.org/10.3982/ECTA15383)

---

### Definition (10.30 wild cluster bootstrap)

**Depends on:** Definition (10.29 wild bootstrap)

**Statement.**
The **wild cluster bootstrap** fixes the clusters and regressors, and generates the bootstrap observations as

$$
    \begin{aligned}
    & 𝒀 _ {g}^{\ast}=𝑿 _ {g} \widehat{\beta}+𝒆 _ {g}^{\ast} \cr
    & 𝒆 _ {g}^{\ast}=\widehat{𝒆} _ {i} \xi _ {g}^{\ast}
    \end{aligned}
$$

where $\xi _ {g}^{\ast}$ is a scalar auxilary random variable as described in the previous section. Notice that $\xi _ {g}^{\ast}$ is interacted with the entire vector of residuals from cluster $g$. Cameron, Gelbach and Miller (2008) follow the recommendation of Davidson and Flachaire (2008) and use Rademacher random variables for $\xi _ {g}^{\ast}$.

**Note (printed slip).** The second line of the display prints $𝒆 _ {g}^{\ast}=\widehat{𝒆} _ {i} \xi _ {g}^{\ast}$. Read $𝒆 _ {g}^{\ast}=\widehat{𝒆} _ {g} \xi _ {g}^{\ast}$: the whole residual vector of cluster $g$ is multiplied by the scalar $\xi _ {g}^{\ast}$, as the sentence after the display says.

**Note (addendum).** Mathematical completion: Assigning a **single scalar multiplier $\xi _ g^\ast$ to every observation $j = 1, \dots, n _ g$ in cluster $g$** ($𝒆 _ g^\ast = \widehat{𝒆} _ g \xi _ g^\ast$ with $\xi _ 1^\ast, \dots, \xi _ G^\ast$ i.i.d., $𝔼^\ast[\xi _ g^\ast] = 0$, $𝔼^\ast[\xi _ g^{\ast2}] = 1$) is essential: it preserves arbitrary within-cluster covariance $𝔼^\ast[e _ {gi}^\ast e _ {gj}^\ast \mid 𝒳 _ n] = \widehat{e} _ {gi}\widehat{e} _ {gj} 𝔼[\xi _ g^{\ast2}] = \widehat{e} _ {gi}\widehat{e} _ {gj}$ for all $1 \le i, j \le n _ g$, so $\mathop{\mathrm{var}}\nolimits^\ast(\widehat{\beta}^\ast \mid 𝒳 _ n) = (𝑿'𝑿)^{-1}\negthinspace\left(\sum _ {g=1}^G \mkern0mu 𝑿 _ g'\widehat{𝒆} _ g\widehat{𝒆} _ g'𝑿 _ g\right)\negthinspace(𝑿'𝑿)^{-1} = \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR0}}$ while keeping $𝑿'𝑿 \gt 0$ fixed (Cameron, Gelbach, and Miller (2008)). Under Djogbenou, MacKinnon, and Nielsen (2019, Assumption 1–Assumption 3 and Theorem 3.1)—specifically independent clusters, positive definite scaled cluster-score variance, uniform ${2}r$-th ($r \ge 2$) moments, and the cluster-size heterogeneity rate $\mu _ n^{(r)/(2r-2)} \max _ {1 \le g \le G}(n _ g / n) \to 0$ (which requires $G \to \infty$ and no single cluster dominating variance)—the studentized wild cluster bootstrap $t$-ratio satisfies $\sup _ {x \in ℝ} \vert ℙ^\ast(T^\ast \le x) - ℙ(T \le x)\vert \xrightarrow{p} 0$ as $G \to \infty$. Notice also that with $G$ clusters and Rademacher multipliers $\xi _ g^\ast \in \lbrace-1, +1\rbrace$, the conditional bootstrap distribution has at most $2^G$ atoms (or $2^{G-1}$ for $\vert T^\ast\vert$), so when $G \le 12$ one should enumerate all $2^G$ sign configurations exactly (Webb (2023) proposes a 6-point multiplier distribution when $G \lt 12$ to smooth coarse $2^G$ discreteness).

**Note.** Section 10.30 Bootstrap for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 1590-1599; manuscript p. 297.

**Note (references).** (1) Cameron, A. Colin, Johan B. Gelbach, and Douglas L. Miller (2008): “Bootstrap-based improvements for inference with clustered errors,” *Review of Economics and Statistics*, 90, 414-437. · [DOI 10.1162/rest.90.3.414](https://doi.org/10.1162/rest.90.3.414) (2) Davidson, Russell and Emmanuel Flachaire (2008): “The wild bootstrap, tamed at last,” *Journal of Econometrics*, 146, 162-169. · [DOI 10.1016/j.jeconom.2008.08.003](https://doi.org/10.1016/j.jeconom.2008.08.003) (3) Djogbenou, A.A., MacKinnon, J.G. and Nielsen, M.Ø. (2019). "Asymptotic theory and wild bootstrap inference with clustered errors." Journal of Econometrics, 212(2), 393-412. · [DOI 10.1016/j.jeconom.2019.04.035](https://doi.org/10.1016/j.jeconom.2019.04.035) (4) Webb, Matthew D. (2023): “Reworking wild bootstrap-based inference for clustered errors,” *Canadian Journal of Economics*, 56, 839-858. · [DOI 10.1111/caje.12661](https://doi.org/10.1111/caje.12661)

---

### Definition (10.30 restricted wild cluster bootstrap)

**Depends on:** Definition (10.30 wild cluster bootstrap), Definition (10.29 restricted wild bootstrap)

**Statement.**
For hypothesis testing, Cameron, Gelbach and Miller (2008) recommend the **restricted wild cluster bootstrap**. For tests of $ℍ _ {0}: r(\beta)=0$ let $\widetilde{\beta}$ be a CLS or EMD estimator of $\beta$ subject to the restriction $r(\widetilde{\beta})=0$. Let $\widetilde{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widetilde{\beta}$ be the constrained cluster-level residuals. The restricted wild cluster bootstrap algorithm generates observations as

$$
    \begin{aligned}
    & 𝒀 _ {g}^{\ast}=𝑿 _ {g} \widetilde{\beta}+𝒆 _ {g}^{\ast} \cr
    & 𝒆 _ {g}^{\ast}=\widetilde{𝒆} _ {i} \xi _ {g}^{\ast} .
    \end{aligned}
$$

On each bootstrap sample the test statistic for $ℍ _ {0}$ (t-ratio, Wald, LR, or F) is applied. Since the bootstrap algorithm satisfies $ℍ _ {0}$ these statistics are centered at the hypothesized value. p-values are then calculated conventionally and used to assess the significance of the test statistic.

**Note (printed slip).** The second line of the display prints $𝒆 _ {g}^{\ast}=\widetilde{𝒆} _ {i} \xi _ {g}^{\ast}$. Read $𝒆 _ {g}^{\ast}=\widetilde{𝒆} _ {g} \xi _ {g}^{\ast}$, with $\widetilde{𝒆} _ {g}$ the constrained residual vector of cluster $g$ defined just before the display.

**Note (addendum).** Mathematical completion: Under $ℍ _ 0 : r(\beta _ 0) = \theta _ 0$, Djogbenou, MacKinnon, and Nielsen (2019, Theorem 3.1) prove first-order asymptotic validity of the restricted wild cluster bootstrap (WCR) as $G \to \infty$ under heterogeneous cluster sizes, and Djogbenou, MacKinnon, and Nielsen (2019, Theorem 5.1) give Edgeworth expansions under bounded cluster sizes (no specific refinement order follows for two-point multipliers such as Rademacher or Mammen, which violate the bootstrap Cramér condition). In the $\text{finite-}G$ simulations of MacKinnon, Nielsen, and Webb (2023), the classical restricted bootstrap WCR-C usually performs better than the unrestricted WCU-C (`Definition (10.30 wild cluster bootstrap)`), although variants built on jackknife variance estimators or jackknife bootstrap DGPs can change this ranking. Furthermore, in the **$\text{fixed-}G$ regime** ($G$ small and fixed while $n _ g \to \infty$), Canay, Santos, and Shaikh (2021, Theorem 3.1) prove that WCR with **Rademacher** multipliers ($\xi _ g^\ast \in \lbrace-1, +1\rbrace$) remains asymptotically $\text{level-}\alpha$ via sign-randomization theory provided cluster-level score vectors converge jointly to independent symmetric zero-mean normals and the tested regressors satisfy a cluster-homogeneity alignment condition (which fails for unstudentized or WCU Rademacher tests when $G$ is fixed!).

**Note.** Section 10.30 Bootstrap for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 1601-1610; manuscript p. 297.

**Note (references).** (1) Cameron, A. Colin, Johan B. Gelbach, and Douglas L. Miller (2008): “Bootstrap-based improvements for inference with clustered errors,” *Review of Economics and Statistics*, 90, 414-437. · [DOI 10.1162/rest.90.3.414](https://doi.org/10.1162/rest.90.3.414) (2) Canay, Ivan A., Andres Santos, and Azeem M. Shaikh (2021): “The wild bootstrap with a “small” number of “large” clusters,” *Review of Economics and Statistics*, 103, 346-363. · [DOI 10.1162/rest_a_00887](https://doi.org/10.1162/rest_a_00887) (3) Djogbenou, A.A., MacKinnon, J.G. and Nielsen, M.Ø. (2019). "Asymptotic theory and wild bootstrap inference with clustered errors." Journal of Econometrics, 212(2), 393-412. · [DOI 10.1016/j.jeconom.2019.04.035](https://doi.org/10.1016/j.jeconom.2019.04.035) (4) MacKinnon, James G., Morten Ørregaard Nielsen, and Matthew D. Webb (2023): “Fast and reliable jackknife and bootstrap methods for cluster-robust inference,” *Journal of Applied Econometrics*, 38, 671-694. · [DOI 10.1002/jae.2969](https://doi.org/10.1002/jae.2969)

---

### Theorem 10.20

**Depends on:** Theorem 6.15

**Regime.** Independent and uniformly integrable observations, r>1.

**Delivers.** Marcinkiewicz weak law for the normalized sum of absolute powers.

**Statement.**
**Theorem 10.20 Marcinkiewicz WLLN** If $u _ {i}$ are independent and uniformly integrable, then for any $r\gt1$, as $n \rightarrow \infty, n^{-r} \sum _ {i=1}^{n}\left\vert u _ {i}\right\vert^{r} \xrightarrow[p]{ } 0$.

**Proof.**


$$
    n^{-r} \sum _ {i=1}^{n}\left\vert u _ {i}\right\vert^{r} \leq\left(n^{-1} \max _ {1 \leq i \leq n}\left\vert u _ {i}\right\vert\right)^{r-1} \frac{1}{n} \sum _ {i=1}^{n}\left\vert u _ {i}\right\vert \xrightarrow[p]{ } 0
$$

by the WLLN, Theorem 6.15, and $r\gt1$.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.20`): Remarkably, the **independence hypothesis in `Theorem 10.20` is completely superfluous**—the result holds for *any* (arbitrarily dependent, non-identically distributed) uniformly integrable sequence $\lbrace u _ i\rbrace _ {i \ge 1}$ and any $r \gt 1$! Indeed, uniform integrability $\lim _ {M \to \infty} \sup _ {i \ge 1} 𝔼[\vert u _ i\vert\mathbb{1}\lbrace\vert u _ i\vert \gt M\rbrace] = 0$ implies: (i) choosing $M _ 0 \gt 0$ with $\sup _ {i \ge 1} 𝔼[\vert u _ i\vert\mathbb{1}\lbrace\vert u _ i\vert \gt M _ 0\rbrace] \le 1$, we have $\sup _ {i \ge 1} 𝔼\vert u _ i\vert \le M _ 0 + 1 \lt \infty$, so $𝔼\negthinspace\left[\frac{1}{n}\sum _ {i=1}^n \vert u _ i\vert\right] \le M _ 0 + 1$ and Markov's inequality (`Result (Markov's Inequality (standard form) B.36)`) gives $\frac{1}{n}\sum _ {i=1}^n \vert u _ i\vert = O _ p(1)$ *without* invoking an i.i.d. WLLN; and (ii) for every ${\epsilon \gt 0}$, union bound + Markov gives $ℙ(n^{-1}\max _ {1 \le i \le n}\vert u _ i\vert \gt \epsilon) \le \sum _ {i=1}^n ℙ(\vert u _ i\vert \gt n\epsilon) \le (n\epsilon)^{-1}\sum _ {i=1}^n 𝔼[\vert u _ i\vert\mathbb{1}\lbrace\vert u _ i\vert \gt n\epsilon\rbrace] \le \epsilon^{-1}\sup _ {i \ge 1} 𝔼[\vert u _ i\vert\mathbb{1}\lbrace\vert u _ i\vert \gt n\epsilon\rbrace] \to 0$ as $n \to \infty$ (`Theorem 6.15`, also without independence!). Since $r - 1 \gt 0$, continuous mapping $x \mapsto x^{r-1}$ at ${0}$ gives $(n^{-1}\max _ {1 \le i \le n}\vert u _ i\vert)^{r-1} \xrightarrow{p} 0$, and multiplying by $\frac{1}{n}\sum _ {i=1}^n \vert u _ i\vert = O _ p(1)$ yields $0 \le n^{-r}\sum _ {i=1}^n \vert u _ i\vert^r \le (n^{-1}\max _ {1 \le i \le n}\vert u _ i\vert)^{r-1}\negthinspace\left(\frac{1}{n}\sum _ {i=1}^n \vert u _ i\vert\right) \xrightarrow{p} 0$. Both remaining hypotheses are sharp: at $r = 1$, $u _ i \equiv 1$ gives $n^{-1}\sum _ {i=1}^n \vert u _ i\vert = 1 \not\to 0$; and if uniform integrability is weakened to bounded $L^1$ ($\sup _ i 𝔼\vert u _ i\vert \le 1$), taking independent $u _ i$ with $ℙ(u _ i = i) = 1/i$ and $ℙ(u _ i = 0) = 1 - 1/i$ satisfies $𝔼\vert u _ i\vert = 1$ for all $i$, yet $ℙ(\max _ {\lfloor n/2 \rfloor \lt i \le n} u _ i \gt n/2) = 1 - \prod _ {i=\lfloor n/2 \rfloor + 1}^n (1 - 1/i) = 1 - \frac{\lfloor n/2 \rfloor}{n} \to \frac{1}{2}$, on which event $n^{-r}\sum _ {i=1}^n \vert u _ i\vert^r \ge 2^{-r} \gt 0$ for every $r \gt 1$!

**Note.** Section 10.31 Technical Proofs. Source passage: Ch_10/Ch_10.md, lines 1634-1634; proof lines 1636-1642; manuscript p. 298.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L70-L203)

---

[Previous part](part_06.md) · End of [`ch10`](../ch10.md)
