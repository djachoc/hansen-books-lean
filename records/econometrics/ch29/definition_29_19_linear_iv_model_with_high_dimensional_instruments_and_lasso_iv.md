[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.19 linear IV model with high-dimensional instruments and Lasso IV)

**Depends on:** Definition (29.8 Lasso estimator), Definition (29.14 Post-Lasso estimator)

**Statement.**
The model is linear IV

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    𝔼[e \mid Z] & =0 \cr
    X & =\Gamma^{\prime} Z+U \cr
    𝔼[U \mid Z] & =0
    \end{aligned}
$$

where $\beta$ is $k \times 1$ (fixed) and $\Gamma$ is $p \times n$ with $p$ large. If $p\gt n$ the 2SLS estimator equals least squares. If $p\lt n$ but large the 2SLS estimator suffers from the "many instruments" problem. The authors' recommendation is to estimate $\Gamma$ by Lasso or post-Lasso ${ }^{6}$.

The reduced form equations for the endogenous regressors are $X _ {j}=\gamma _ {j}^{\prime} Z+U _ {j}$. Each is estimated separately by Lasso yielding coefficient estimates $\widehat{\gamma} _ {j}$ which are stacked into the matrix $\widehat{\Gamma} _ {\text {Lasso }}$ and used to form the predicted values $\widehat{𝑿} _ {\text {Lasso }}=𝒁 \widehat{\Gamma} _ {\text {Lasso }}$. The Lasso IV estimator is

$$
    \widehat{\beta} _ {\text {Lasso-IV }}=\left(\widehat{𝑿} _ {\text {Lasso }}^{\prime} 𝑿\right)^{-1}\left(\widehat{𝑿} _ {\text {Lasso }}^{\prime} 𝒀\right) .
$$

**Note (printed slip).** The text following the linear IV display states that $\Gamma$ is $p \times n$; since $X=\Gamma^{\prime} Z+U$ with $k \times 1$ endogenous regressor vector $X$ and $p \times 1$ instrument vector $Z$, read $p \times k$.

**Note (addendum).** Mathematical completion: Correcting the dimension of $\Gamma = [\gamma _ {1}, \dots, \gamma _ {k}]$ from $p \times n$ to $p \times k$, two exact algebraic facts govern (29.19)'s motivation and well-posedness: (1) whenever $p \ge n$ and $\mathop{\mathrm{rank}}\nolimits(𝒁) = n$ (so $\mathop{\mathrm{col}}\nolimits(𝒁) = ℝ^{n}$), the orthogonal projection onto $\mathop{\mathrm{col}}\nolimits(𝒁)$ is $𝑷 _ {𝒁} = 𝒁𝒁^{\dagger} = 𝑰 _ {n}$, whence $\widehat{𝑿} _ {\mathrm{2SLS}} = 𝑷 _ {𝒁}𝑿 = 𝑿$ and $\widehat{\beta} _ {\mathrm{2SLS}} = (𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}𝑿^{\prime}𝑷 _ {𝒁}𝒀 = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀 = \widehat{\beta} _ {\mathrm{ols}}$ identically (assuming $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$), reproducing the full endogeneity bias of OLS (and when $p \lt n$ with $p/n \to \alpha \in (0, 1)$, Bekker (1994, Theorem 1) shows 2SLS remains inconsistent); (2) finite-sample existence of $\widehat{\beta} _ {\mathrm{Lasso\text{-}IV}} = (\widehat{𝑿} _ {\mathrm{Lasso}}^{\prime}𝑿)^{-1}\widehat{𝑿} _ {\mathrm{Lasso}}^{\prime}𝒀$ requires $\det(\widehat{𝑿} _ {\mathrm{Lasso}}^{\prime}𝑿) \ne 0$—in particular $\mathop{\mathrm{rank}}\nolimits(\widehat{\Gamma} _ {\mathrm{Lasso}}) = k$ so at least $k$ instruments are active (if all instruments are weak/irrelevant so $\widehat{\Gamma} _ {\mathrm{Lasso}} = 0$, $\widehat{𝑿} _ {\mathrm{Lasso}} = 0$ makes $\widehat{\beta} _ {\mathrm{Lasso\text{-}IV}}$ undefined, which Belloni, Chen, Chernozhukov, and Hansen (2012, Section 2.3) note usefully flags weak identification rather than reporting spurious 2SLS estimates; note also that $\widehat{𝑿} _ {\mathrm{Lasso}}^{\prime}𝑿$ is asymmetric under shrinkage Lasso, whereas Post-Lasso 2SLS satisfies $\widehat{𝑿} _ {\mathrm{PL}}^{\prime}𝑿 = \widehat{𝑿} _ {\mathrm{PL}}^{\prime}\widehat{𝑿} _ {\mathrm{PL}} \ge 0$).

**Note.** Footnote 6 notes that any machine learning first-stage estimator can be used in principle, although the cited regularity conditions are for Lasso. Section 29.19 Lasso IV. Source passage: Ch_29/Ch_29.md, lines 704-721; manuscript p. 944.

**Note (references).** (1) Bekker, Paul A. (1994): “Alternative approximations to the distributions of instrumental variable estimators,” *Econometrica*, 62, 657-681. · [DOI 10.2307/2951662](https://doi.org/10.2307/2951662) (2) Belloni, Alexandre, Daniel Chen, Victor Chernozhukov, and Christian B. Hansen (2012): “Sparse models and methods for optimal instruments with an application to eminent domain,” *Econometrica*, 80, 2369-2429. · [DOI 10.3982/ecta9626](https://doi.org/10.3982/ecta9626)
