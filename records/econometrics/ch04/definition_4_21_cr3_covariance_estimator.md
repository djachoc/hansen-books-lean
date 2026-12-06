[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.21 CR3 covariance estimator)

**Depends on:** Definition (4.21 clustered OLS estimator), Definition (4.21 clustered regression model), Definition (4.14 heteroskedasticity-consistent covariance matrix estimators)

**Statement.**
We then have the robust covariance matrix estimator

$$
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR} 3}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} \widetilde{𝒆} _ {g} \widetilde{𝒆} _ {g}^{\prime} 𝑿 _ {g}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} . \qquad (4.59)
$$

The label "CR" refers to "cluster-robust" and "CR3" refers to the analogous formula for the HC3 estimator.

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR3}}$ in (4.59) requires $G \ge 2$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-g)}) = k$ (equivalently $\lambda _ {\max}(𝑿 _ {g}(𝑿'𝑿)^{-1}𝑿 _ {g}') \lt 1$) for **every** cluster $g = 1, \dots, G$ (note that if $𝑿$ contains raw cluster fixed effects, those fixed effects must first be partialled out via `Theorem 3.5` on the within-cluster regressors, or generalized inverses used as in MacKinnon, Nielsen, and Webb (2023)). By (4.58), $\widehat{\beta} - \widehat{\beta} _ {(-g)} = (𝑿'𝑿)^{-1}𝑿 _ {g}'\widetilde{𝒆} _ {g}$, so $\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{CR3}} = \sum _ {g=1}^{G}(\widehat{\beta} - \widehat{\beta} _ {(-g)})(\widehat{\beta} - \widehat{\beta} _ {(-g)})'$ is the exact delete-one-cluster uncentered jackknife covariance estimator (Bell and McCaffrey (2002); MacKinnon, Nielsen, and Webb (2023), whose CV3 multiplies this sum by $(G-1)/G$).

**Note.** The cluster-deletion prediction errors used here are displayed in (4.57). Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1506-1510; manuscript p. 128.

**Note (references).** (1) Bell, Robert M. and Daniel F. McCaffrey (2002): “Bias reduction in standard errors for linear regression with multi-stage samples,” *Survey Methodology*, 28, 169-181. · No DOI, ISBN or JSTOR identifier found. (2) MacKinnon, James G., Morten Ørregaard Nielsen, and Matthew D. Webb (2023): “Fast and reliable jackknife and bootstrap methods for cluster-robust inference,” *Journal of Applied Econometrics*, 38, 671-694. · [DOI 10.1002/jae.2969](https://doi.org/10.1002/jae.2969)
