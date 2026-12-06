[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.27 pairs bootstrap)

**Depends on:** Definition (10.1 bootstrap)

**Statement.**
The nonparametric bootstrap algorithm, as described before, samples observations randomly with replacement from the dataset, creating the bootstrap sample $\left\lbrace\left(Y _ {1}^{\ast}, X _ {1}^{\ast}\right), \ldots,\left(Y _ {n}^{\ast}, X _ {n}^{\ast}\right)\right\rbrace$, or in matrix notation $\left(𝒀^{\ast}, 𝑿^{\ast}\right)$ It is important to recognize that entire observations (pairs of $Y _ {i}$ and $X _ {i}$ ) are sampled. This is often called the **pairs bootstrap**.

Given this bootstrap sample, we calculate the regression estimator

$$
    \widehat{\beta}^{\ast}=\left(𝑿^{\ast \prime} 𝑿^{\ast}\right)^{-1}\left(𝑿^{\ast \prime} 𝒀^{\ast}\right) . \qquad (10.32)
$$

This is repeated $B$ times. The bootstrap standard errors are the standard deviations across the draws and confidence intervals are constructed from the empirical quantiles across the draws.

**Note (addendum).** Mathematical completion: On $(\Omega \times \Omega^\ast)$, the bootstrap design Gram matrix $𝑿^{\ast\prime}𝑿^\ast = \sum _ {i=1}^n X _ i^\ast X _ i^{\ast\prime} = \sum _ {j=1}^n N _ j^\ast X _ j X _ j'$ has strictly positive conditional probability of singularity for **every finite $n \ge 2$ whenever $k \ge 2$**: indeed, on the event $\lbrace I _ 1^\ast = \dots = I _ n^\ast\rbrace$ (conditional probability $n \cdot n^{-n} = n^{-(n-1)} \gt 0$), $\mathop{\mathrm{rank}}\nolimits(𝑿^{\ast\prime}𝑿^\ast) \le 1 \lt k$, so $(𝑿^{\ast\prime}𝑿^\ast)^{-1}$ does not exist everywhere on $\Omega \times \Omega^\ast$! In Lean 4, (10.32) is globally defined using the Moore–Penrose pseudoinverse $(𝑿^{\ast\prime}𝑿^\ast)^+𝑿^{\ast\prime}𝒀^\ast$ or the eigenvalue-trimming rule (10.34), while under `Assumption 7.1` ($𝑸 _ {XX} = 𝔼[XX'] \gt 0$), `Theorem 10.2` and continuity of $\lambda _ {\min}(\cdot)$ imply $ℙ^\ast(𝑿^{\ast\prime}𝑿^\ast \gt 0) \xrightarrow{p} 1$ as $n \to \infty$ (Freedman (1981, Theorem 3.1)).

**Note.** Section 10.27 Bootstrap Regression. Source passage: Ch_10/Ch_10.md, lines 1411-1419; manuscript p. 293.

**Note (references).** (1) Freedman, David A. (1981): “Bootstrapping regression models,” *The Annals of Statistics*, 9, 1218-1228. · [DOI 10.1214/aos/1176345638](https://doi.org/10.1214/aos/1176345638)
