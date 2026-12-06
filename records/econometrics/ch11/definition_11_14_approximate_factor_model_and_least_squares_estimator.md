[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.14 approximate factor model and least squares estimator)

**Depends on:** Definition (11.13 factor model)

**Statement.**
The **approximate factor model** was introduced by Chamberlain and Rothschild (1983). It is the same as (11.23) but relaxes the assumption on the idiosyncratic error $u$ so that the covariance matrix $\Psi=$ $𝔼\left[u u^{\prime}\right]$ is left unrestricted. In this context the Gaussian MLE of the previous section is misspecified.

Chamberlain and Rothschild (and the literature which followed) proposed estimation by least squares. The idea is to treat the factors as unknown regressors and simultaneously estimate the factors $F _ {i}$ and factor loadings $\Lambda$. We first describe the estimation method.

Let $\left(X _ {1}, \ldots, X _ {n}\right)$ be a sample centered at sample means. The least squares criterion is

$$
    \frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\Lambda F _ {i}\right)^{\prime}\left(X _ {i}-\Lambda F _ {i}\right) .
$$

Let $\left(\widehat{\Lambda}, \widehat{F} _ {1}, \ldots, \widehat{F} _ {n}\right)$ be the joint minimizers. As $\Lambda$ and $F _ {i}$ are not separately identified a normalization is needed. For compatibility with the notation of the previous section we use $n^{-1} \sum _ {i=1}^{n} \widehat{F} _ {i} \widehat{F} _ {i}^{\prime}=𝑰 _ {r}$.

**Referenced equations:**

$$
    X=\Lambda F+u \qquad (11.23)
$$

**Note (addendum).** Mathematical completion: Stacking the sample-mean-centered observations into $𝑿 _ {\mathrm{mat}} := [X _ {1}, \dots, X _ {n}]^{\prime} \in ℝ^{n \times k}$ ($𝟏 _ {n}^{\prime}𝑿 _ {\mathrm{mat}} = 0$) and $𝑭 := [F _ {1}, \dots, F _ {n}]^{\prime} \in ℝ^{n \times r}$ turns the criterion into the Eckart–Young Frobenius-norm problem $\min _ {\Lambda, 𝑭} n^{-1}\Vert 𝑿 _ {\mathrm{mat}} - 𝑭\Lambda^{\prime}\Vert _ {F}^{2}$ subject to $n^{-1}𝑭^{\prime}𝑭 = 𝑰 _ {r}$. Feasibility of $n^{-1}𝑭^{\prime}𝑭 = 𝑰 _ {r}$ requires $n \ge r$ (and for centered factors $𝟏 _ {n}^{\prime}𝑭 = 0$, $n \ge r + 1$). Note that $n^{-1}𝑭^{\prime}𝑭 = 𝑰 _ {r}$ alone still leaves $O(r)$ rotational non-uniqueness $(\widehat{\Lambda}𝑮, \widehat{𝑭}𝑮)$ ($𝑮 \in O(r){}$); pinning down a canonical representative additionally imposes $\widehat{\Lambda}^{\prime}\widehat{\Lambda}$ diagonal with descending diagonal entries, as selected in `Theorem 11.9`.

**Note.** Section 11.14 Approximate Factor Models. Source passage: Ch_11/Ch_11.md, lines 933-943; manuscript p. 325.

**Note (references).** (1) Chamberlain, Gary and Michael Rothschild (1983): “Arbitrage, factor structure, and mean-variance analysis on large asset markets,” *Econometrica*, 51, 1281-1304. · [DOI 10.2307/1912275](https://doi.org/10.2307/1912275)
