[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.19 GMM distance statistic)

**Depends on:** Definition 13.1, Definition (13.8 efficient GMM estimator), Definition (13.10 two-step GMM and weight matrix estimators), Definition (13.15 linearly constrained GMM estimator), Definition (13.15 constrained GMM covariance estimator and iterated estimator), Definition (13.16 nonlinearly constrained GMM estimator)

**Statement.**
In Section 13.14 we introduced Wald tests of the hypothesis $ℍ _ {0}: \theta=\theta _ {0}$ where $\theta=r(\beta)$ for a given function $r(\beta): ℝ^{k} \rightarrow \Theta \subset ℝ^{q}$. When $r(\beta)$ is nonlinear an alternative is to use a criterion-based statistic. This is sometimes called the GMM Distance statistic and sometimes called a LR-like statistic (the LR is for likelihood-ratio). The idea was first put forward by Newey and West (1987a).

The idea is to compare the unrestricted and restricted estimators by contrasting the criterion functions. The unrestricted estimator takes the form

$$
    \widehat{\beta} _ {\mathrm{gmm}}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} \widehat{J}(\beta)
$$

where

$$
    \widehat{J}(\beta)=n \bar{g} _ {n}(\beta)^{\prime} \widehat{\Omega}^{-1} \bar{g} _ {n}(\beta)
$$

is the unrestricted GMM criterion with an efficient weight matrix estimate $\widehat{\Omega}$. The minimized value of the criterion is $\widehat{J}=\widehat{J}\left(\widehat{\beta} _ {\mathrm{gmm}}\right)$.

As in Section 13.15, the estimator subject to $r(\beta)=\theta _ {0}$ is

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\underset{r(\beta)=\theta _ {0}}{\mathop{\mathrm{argmin}}\nolimits} \widetilde{J}(\beta)
$$

where

$$
    \widetilde{J}(\beta)=n \bar{g} _ {n}(\beta)^{\prime} \widetilde{\Omega}^{-1} \bar{g} _ {n}(\beta)
$$

which depends on an efficient weight matrix estimator, either $\widehat{\Omega}$ (the same as the unrestricted estimator) or $\widetilde{\Omega}$ (the iterated weight matrix from constrained estimation). The minimized value of the criterion is $\widetilde{J}=\widetilde{J}\left(\widehat{\beta} _ {\mathrm{cgmm}}\right)$.

The GMM distance (or LR-like) statistic is the difference in the criterion functions: $D=\widetilde{J}-\widehat{J}$. The distance test shares the useful feature of LR tests in that it is a natural by-product of the computation of alternative models.

**Note (addendum).** Mathematical completion: Two weighting principles govern the GMM distance statistic $D = \widetilde{J}(\widehat{\beta} _ {\mathrm{cgmm}}) - \widehat{J}(\widehat{\beta} _ {\mathrm{gmm}})$ (Newey and West (1987a); Newey and McFadden (1994, Definition (the distance metric statistic for GMM))): (1) *Necessity of efficient weighting*: Both $\widehat{J}$ and $\widetilde{J}$ must weight $\bar{g} _ {n}(\beta)$ by consistent estimators of $\Omega^{-1}$; if an arbitrary weight matrix $𝑾 \ne c\Omega^{-1}$ is used instead, the criterion difference converges under $ℍ _ {0}$ to $\sum _ {j=1}^{q}\lambda _ {j}\chi _ {1,j}^{2}$ with non-unit eigenvalues of $(𝑹^{\prime}(𝑸^{\prime}𝑾𝑸)^{-1}𝑹)^{-1}(𝑹^{\prime}𝑽 _ {\beta}(𝑾)𝑹)$ rather than $\chi _ {q}^{2}$. (2) *Common vs distinct weight matrices (*$\widetilde{\Omega} = \widehat{\Omega}$ *vs* $\widetilde{\Omega} \ne \widehat{\Omega}$): Evaluating both criteria at the *same* efficient weight matrix $\widetilde{\Omega}^{-1} = \widehat{\Omega}^{-1} \gt 0$ guarantees $D \ge 0$ in every finite sample (`Theorem 13.13`), ensures exact invariance to smooth reparameterizations of $ℍ _ {0} : r(\beta) = \theta _ {0}$, and preserves validity even under local violations of overidentifying restrictions; by contrast, when $\widetilde{\Omega} \ne \widehat{\Omega}$, $D$ can be negative in finite samples, and if $𝔼[Ze] \ne 0$ (so $\sqrt{n}\bar{g} _ {n}$ diverges at rate $\sqrt{n}$ while $\widetilde{\Omega}^{-1} - \widehat{\Omega}^{-1} = O _ {p}(n^{-1/2}){}$), the discrepancy $n\bar{g} _ {n}^{\prime}(\widetilde{\Omega}^{-1} - \widehat{\Omega}^{-1})\bar{g} _ {n} = O _ {p}(\sqrt{n})$ explodes and invalidates the $\chi _ {q}^{2}$ limit!

**Note.** Section 13.19 Distance Test. Source passage: Ch_13/Ch_13.md, lines 577-607; manuscript p. 427-428.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) Newey, Whitney K. and Kenneth D. West (1987a): “Hypothesis testing with efficient method of moments estimation,” *International Economic Review*, 28, 777-787. · [DOI 10.2307/2526578](https://doi.org/10.2307/2526578)
