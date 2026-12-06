[Econometrics: records](../README.md) / [`ch10`](README.md)

### Procedure (10.23 bootstrap criterion test)

**Depends on:** Definition (10.23 criterion-based statistic)

**Statement.**
In this context we need to be a bit thoughtful about how to construct bootstrap versions of $J$. It might seem natural to construct the exact same statistic on the bootstrap samples as on the original sample, but this is incorrect. It makes the same error as calculating a t-ratio or Wald statistic centered at the hypothesized value. In the bootstrap universe, the true value of $\theta$ is not $\theta _ {0}$, rather it is $\widehat{\theta}=r(\widehat{\beta})$. Thus when using the nonparametric bootstrap, we want to impose the constraint $r(\beta)=r(\widehat{\beta})=\widehat{\theta}$ to obtain the bootstrap version of $J$.

Thus, the correct way to calculate a bootstrap version of $J$ is as follows. Generate a bootstrap sample by random sampling from the dataset. Let $J^{\ast}(\beta)$ be the the bootstrap version of the criterion. On a bootstrap sample calculate the unrestricted estimator $\widehat{\beta}^{\ast}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} J^{\ast}(\beta)$ and the restricted version $\widetilde{\beta}^{\ast}= \underset{r(\beta)=\widehat{\theta}}{\mathop{\mathrm{argmin}}\nolimits} J^{\ast}(\beta)$ where $\widehat{\theta}=r(\widehat{\beta})$. The bootstrap statistic is

$$
    J^{\ast}=\min _ {r(\beta)=\widehat{\theta}} J^{\ast}(\beta)-\min _ {\beta} J^{\ast}(\beta)=J^{\ast}\left(\widetilde{\beta}^{\ast}\right)-J^{\ast}\left(\widehat{\beta}^{\ast}\right) .
$$

Calculate $J^{\ast}$ on each bootstrap sample. Take the $1-\alpha^{th}$ quantile $q _ {1-\alpha}^{\ast}$. The bootstrap test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $J\gt q _ {1-\alpha}^{\ast}$. The bootstrap p-value is

$$
    p^{\ast}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace J^{\ast}(b)\gt J\right\rbrace .
$$

**Note (addendum).** Mathematical completion: Under standard smooth M-estimation regularity (Newey and McFadden (1994, Theorem 3.1 and Section 9)): $\beta _ 0 \in \mathop{\mathrm{int}}\nolimits(ℬ)$, $r$ $C^2$ near $\beta _ 0$ with $\mathop{\mathrm{rank}}\nolimits(𝑹(\beta _ 0)) = q$, $n^{-1}J _ n(\beta)$ twice continuously differentiable near $\beta _ 0$ with $\nabla^2 (n^{-1}J _ n(\beta _ 0)) \xrightarrow{p} 𝑯 \gt 0$, and $\sqrt{n}\nabla(n^{-1}J _ n(\beta _ 0)) \xrightarrow{d} \mathrm{N}(0, \boldsymbol{\Omega})$, a second-order Lagrange-multiplier Taylor expansion under $ℍ _ 0 : r(\beta _ 0) = \theta _ 0$ gives $2n J _ n = Z _ n' 𝑨 Z _ n + o _ p(1) \xrightarrow{d} \sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2$ where $Z _ n \xrightarrow{d} \mathrm{N}(0, 𝑰 _ q)$ and $\lambda _ 1, \dots, \lambda _ q \ge 0$ are the eigenvalues of $(𝑹'𝑯^{-1}𝑹)^{-1}(𝑹'𝑯^{-1}\boldsymbol{\Omega}𝑯^{-1}𝑹)$. Imposing $r(\beta) = \widehat{\theta} = r(\widehat{\beta})$ on $J _ n^\ast(\beta)$ ensures the bootstrap score at $\widehat{\beta}$ is recentered ($\nabla J _ n^\ast(\widehat{\beta}) = \nabla J _ n^\ast(\widehat{\beta}) - \nabla J _ n(\widehat{\beta}){}$) so $2n J _ n^\ast \xrightarrow{d^\ast} \sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2$ is **first-order valid even when $\boldsymbol{\Omega} \neq 𝑯$** (where the asymptotic $\chi _ q^2$ test is invalid because $\lambda _ j \neq 1$!), while achieving a higher-order $o(n^{-1})$ Edgeworth refinement when $2n J _ n$ *is* asymptotically $\chi _ q^2$-pivotal ($\boldsymbol{\Omega} = c𝑯$, as in correctly specified LR, homoskedastic $F$, or optimal 2-step GMM criterion tests with recentered moments Hall and Horowitz (1996)). Note that for overidentified GMM criteria, Hall and Horowitz (1996) show one must also recenter the bootstrap moment function $g _ i^\ast(\beta) - \bar{g} _ n(\widehat{\beta})$ so the sample overidentifying moments vanish in the bootstrap population!

**Note.** Section 10.23 Criterion-Based Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1308-1320; manuscript p. 289-290.

**Note (references).** (1) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
