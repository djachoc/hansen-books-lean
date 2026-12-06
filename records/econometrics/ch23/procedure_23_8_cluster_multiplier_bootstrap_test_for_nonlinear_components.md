[Econometrics: records](../README.md) / [`ch23`](README.md)

### Procedure (23.8 cluster multiplier bootstrap test for nonlinear components)

**Depends on:** Definition (23.8 sup-F test for nonlinear components), Procedure (23.8 multiplier bootstrap test for nonlinear components)

**Statement.**
For clustered samples we need to make a minor modification. Write the regression by cluster as

$$
    𝒀 _ {g}=𝑿 _ {g} \beta+𝑿 _ {g}(\gamma) \delta+𝒆 _ {g} .
$$

The bootstrap method is modified by altering steps 2a and 2b above. Let $N$ denote the number of clusters. The modified algorithm uses the following steps.

1. (a) Generate $N$ random variables $\xi _ {g}^{\ast}$ with mean zero and variance 1.
    (b) Set $𝒀 _ {g}^{\ast}=\widehat{𝒆} _ {g} \xi _ {g}^{\ast}$.

**Note (addendum).** Mathematical completion: Drawing scalar multipliers $\lbrace\xi _ {g}^{\ast}\rbrace _ {g=1}^{N}$ i.i.d. across clusters $g = 1, \dots, N$ independently of the data $𝒲 _ {n}$ with $𝔼[\xi _ {g}^{\ast} \mid 𝒲 _ {n}] = 0$, $𝔼[(\xi _ {g}^{\ast})^{2} \mid 𝒲 _ {n}] = 1$, and $𝔼[(\xi _ {g}^{\ast})^{4} \mid 𝒲 _ {n}] \lt \infty$ (e.g., Rademacher $\xi _ {g}^{\ast} \in \lbrace\pm 1\rbrace$ as in the wild cluster bootstrap of Cameron, Gelbach, and Miller (2008)) and setting $𝒀 _ {g}^{\ast} = \widehat{𝒆} _ {g}\xi _ {g}^{\ast} \in ℝ^{n _ {g}}$ preserves arbitrary intra-cluster error covariance: conditional on $𝒲 _ {n}$, $𝔼[𝒀 _ {g}^{\ast}𝒀 _ {g}^{\ast\prime} \mid 𝒲 _ {n}] = \widehat{𝒆} _ {g}\widehat{𝒆} _ {g}^{\prime}$ and $𝔼[𝒀 _ {g}^{\ast}𝒀 _ {h}^{\ast\prime} \mid 𝒲 _ {n}] = 𝟎$ for $g \ne h$. Consequently, conditional on $𝒲 _ {n}$, the cluster-summed bootstrap score process $n^{-1/2}\sum _ {g=1}^{N}\widehat{\widetilde{𝑿}} _ {g}(\gamma)^{\prime}\widehat{𝒆} _ {g}\xi _ {g}^{\ast}$ ($n = \sum _ {g=1}^{N}n _ {g}$) has conditional covariance $n^{-1}\sum _ {g=1}^{N}(\widehat{\widetilde{𝑿}} _ {g}(\gamma _ {1})^{\prime}\widehat{𝒆} _ {g})(\widehat{\widetilde{𝑿}} _ {g}(\gamma _ {2})^{\prime}\widehat{𝒆} _ {g})^{\prime}$, which converges to the true cluster-covariance kernel under $ℍ _ {0}: \delta = 0$ when clusters are mutually independent, $N \to \infty$, and cluster sizes satisfy $(\max _ {1\le g\le N}n _ {g}^{2})/n \to 0$ (Hansen and Lee (2019); Djogbenou, MacKinnon, and Nielsen (2019)). When cluster fixed effects $u _ {g}$ are included (as in (23.9)), $𝑿 _ {g}$ includes the cluster indicators so within-cluster demeaning is applied identically in each bootstrap replication $\mathrm{F} _ {b}^{\ast}$.

**Note.** Section 23.8 Testing for Nonlinear Components. Source passage: Ch_23/Ch_23.md, lines 452-461; manuscript p. 786.

**Note (references).** (1) Cameron, A. Colin, Johan B. Gelbach, and Douglas L. Miller (2008): “Bootstrap-based improvements for inference with clustered errors,” *Review of Economics and Statistics*, 90, 414-437. · [DOI 10.1162/rest.90.3.414](https://doi.org/10.1162/rest.90.3.414) (2) Djogbenou, A.A., MacKinnon, J.G. and Nielsen, M.Ø. (2019). "Asymptotic theory and wild bootstrap inference with clustered errors." Journal of Econometrics, 212(2), 393-412. · [DOI 10.1016/j.jeconom.2019.04.035](https://doi.org/10.1016/j.jeconom.2019.04.035) (3) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)
