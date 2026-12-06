[Econometrics: records](../README.md) / [`examples_ch19`](README.md)

### Example (Section 19.25 Computation)

**Depends on:** Definition (19.3 common normalized second-order kernels), Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Definition (19.5 local polynomial estimator), Definition (19.9 Rule-of-Thumb bandwidth), Definition (19.12 cross-validation bandwidth), Definition (19.16 variance estimators and standard errors for kernel regression), Definition (19.17 pointwise confidence intervals)

**Statement.**
Stata has two commands which implement kernel regression: `lpoly` and `npregress`. `lpoly` implements local polynomial estimation for any $p$, including Nadaraya-Watson (the default) and local linear estimation, and selects the bandwidth using the Fan-Gijbels ROT method. It uses the Epanechnikov kernel by default but the Gaussian can be selected as an option. The `lpoly` command automatically displays the estimated CEF along with 95\% confidence bands with standard errors computed using (19.18).

The Stata command `npregress` estimates local linear (the default) or Nadaraya-Watson regression. By default it selects the bandwidth by cross-validation. It uses the Epanechnikov kernel by default but the Gaussian can be selected as an option. Confidence intervals may be calculated using the percentile bootstrap. A display of the estimated CEF and 95\% confidence bands at specific points (computed using the percentile bootstrap) may be obtained with the postestimation command `margins`.

There are several R packages which implement kernel regression. One flexible choice is `npreg` available in the `np` package. Its default method is Nadaraya-Watson estimation using a Gaussian kernel with bandwidth selected by cross-validation. There are options which allow local linear and local polynomial estimation, alternative kernels, and alternative bandwidth selection methods.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\beta}}(x)=\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2} Z _ {i}(x) Z _ {i}(x)^{\prime} \widetilde{e} _ {i}^{2}\right)\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1} . \qquad (19.18)
$$

**Note.** Section 19.25 Computation. Source passage: Ch_19/Ch_19.md, lines 950-954; manuscript p. 699.
