[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.5 Mallows ridge criterion)

**Depends on:** Definition (29.5 group-penalized ridge regression)

**Statement.**
An alternative method for selection of $\lambda$ is to minimize the Mallows criterion which equals

$$
    C(\lambda)=\sum _ {i=1}^{n} \widehat{e} _ {i}(\lambda)^{2}+2 \widehat{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑿+\Lambda\right)^{-1}\left(𝑿^{\prime} 𝑿\right)\right) . \qquad (29.7)
$$

where $\widehat{\sigma}^{2}$ is the variance estimator from least squares estimation. For a derivation of (29.7) see Exercise 29.2. The Mallows-selected ridge parameter $\lambda _ {\mathrm{m}}$ minimizes $C(\lambda)$. The Mallows-selected ridge estimator is calculated using $\lambda _ {\mathrm{m}}$. Li (1986) showed that in the normal regression model the ridge estimator with the Mallows-selected ridge parameter is asymptotically equivalent to the infeasible best ridge parameter in terms of regression fit. I am unaware of a similar optimality result for cross-validated-selected ridge estimation.

**Note (addendum).** Mathematical completion: Well-posedness of (29.7) requires $𝑿^{\prime}𝑿 + \Lambda \gt 0$ and—crucially for high-dimensional $\text{applications—}n \gt \mathop{\mathrm{rank}}\nolimits(𝑿) = p$ whenever $\widehat{\sigma}^{2}$ is the full-model least squares variance estimator: if $p \ge n$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = n$, OLS interpolates $𝒀$ exactly ($\widehat{𝒆} _ {\mathrm{ols}} = 0$), forcing $\widehat{\sigma}^{2} = 0$ so the complexity penalty in (29.7) vanishes! For $\Lambda = \lambda 𝑰 _ {p}$ (${\lambda \gt 0}$), the effective degrees of freedom $\mathop{\mathrm{df}}\nolimits(\lambda) := \mathop{\mathrm{tr}}\nolimits((𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}𝑿^{\prime}𝑿) = \sum _ {j=1}^{r} \frac{d _ {j}^{2}}{d _ {j}^{2} + \lambda} \in (0, r]$ ($r = \mathop{\mathrm{rank}}\nolimits(𝑿){}$) is strictly decreasing in $\lambda$. Note also that Li (1986, Theorem 2.1) establishes asymptotic loss efficiency $\frac{\Vert 𝑿\widehat{\beta}(\lambda _ {\mathrm{m}}) - 𝑿\beta\Vert _ {2}^{2}}{\inf _ {\lambda \ge 0}\Vert 𝑿\widehat{\beta}(\lambda) - 𝑿\beta\Vert _ {2}^{2}} \xrightarrow{p} 1$ (and Li (1987, Theorem 3.2) proves the analogous optimality for generalized cross-validation) under homoskedastic errors and the divergence condition $\inf _ {\lambda \ge 0} 𝔼[\Vert 𝑿\widehat{\beta}(\lambda) - 𝑿\beta\Vert _ {2}^{2} \mid 𝑿] \to \infty$ as $n \to \infty$.

**Note.** The passage notes that Exercise 29.2 (UNVERIFIED) derives (29.7) as the Mallows criterion for ridge regression and cites Li (1986) for asymptotic optimality in the normal regression model. Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 227-233; manuscript p. 927-928.

**Note (references).** (1) Li, Ker-Chau (1986): “Asymptotic optimality of $C _ L$ and generalized cross-validation in ridge regression with application to spline smoothing,” *Annals of Statistics*, 14, 1101-1112. · [DOI 10.1214/aos/1176350052](https://doi.org/10.1214/aos/1176350052) (2) Li, Ker-Chau (1987): “Asymptotic optimality for $C _ p$, $C _ L$, cross-validation and generalized cross-validation: Discrete Index Set,” *Annals of Statistics*, 15, 958-975. · [DOI 10.1214/aos/1176350486](https://doi.org/10.1214/aos/1176350486)
