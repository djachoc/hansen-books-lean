[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.23 bootstrap likelihood ratio)

**Depends on:** Procedure (10.23 bootstrap criterion test)

**Statement.**
Take the likelihood ratio (LR) test for the hypothesis $r(\beta)=\theta _ {0}$. The LR test statistic is

$$
    \mathrm{LR}=2\left(\ell _ {n}(\widehat{\beta})-\ell _ {n}(\widetilde{\beta})\right)
$$

where $\widehat{\beta}$ is the unrestricted MLE and $\widetilde{\beta}$ is the restricted MLE (imposing $r(\beta)=\theta _ {0}$ ). The bootstrap version is

$$
    \mathrm{LR}^{\ast}=2\left(\ell _ {n}^{\ast}\left(\widehat{\beta}^{\ast}\right)-\ell _ {n}^{\ast}\left(\widetilde{\beta}^{\ast}\right)\right)
$$

where $\ell _ {n}^{\ast}(\beta)$ is the log-likelihood function calculated on the bootstrap sample, $\widehat{\beta}^{\ast}$ is the unrestricted maximizer, and $\widetilde{\beta}^{\ast}$ is the restricted maximizer imposing the restriction $r(\beta)=r(\widehat{\beta})$.

**Note (addendum).** Mathematical completion: Under correct parametric specification with quadratic-mean differentiability and information-matrix equality $𝑰 _ {\beta _ 0} = 𝑱 _ {\beta _ 0} \gt 0$, Wilks' theorem gives $\mathrm{LR} \xrightarrow{d} \chi _ q^2$ and $\mathrm{LR}^\ast \xrightarrow{d^\ast} \chi _ q^2$ (achieving $o(n^{-1})$ Bartlett-type size refinement under Cramér regularity, Hall (1992, Section 4.2)), while under **quasi-maximum likelihood misspecification** ($𝑰 _ {\beta _ 0} \neq 𝑱 _ {\beta _ 0}$, White (1982)), $\mathrm{LR} \xrightarrow{d} \sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2$ is non-pivotal so asymptotic $\chi _ q^2$ critical values fail at first order, yet the **nonparametric pairs bootstrap** $\mathrm{LR}^\ast$ imposing $r(\beta) = r(\widehat{\beta})$ consistently replicates $\sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2$ and restores first-order size $\alpha$!

**Note.** Section 10.23 Criterion-Based Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1336-1348; manuscript p. 290.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)
