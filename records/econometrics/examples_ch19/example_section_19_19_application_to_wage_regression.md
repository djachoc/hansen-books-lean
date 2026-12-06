[Econometrics: records](../README.md) / [`examples_ch19`](README.md)

### Example (Section 19.19 Application to Wage Regression)

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Definition (19.9 Rule-of-Thumb bandwidth), Definition (19.12 cross-validation bandwidth), Definition (19.15 Nadaraya-Watson conditional variance estimator), Definition (19.16 variance estimators and standard errors for kernel regression), Definition (19.17 pointwise confidence intervals)

**Statement.**
We illustrate the methods with an application to the the CPS data set. We are interested in the nonparametric regression of log(*wage*) on *experience*. To illustrate we take the subsample of Black men with 12 years of education (high school graduates). This sample has 762 observations.

We first need to decide on the region of interest (range of *experience*) for which we will calculate the regression estimator. We select the range [0,40] because most observations (90\%) have experience levels below 40 years.

To avoid boundary bias we use the local linear estimator.

We next calculate the Fan-Gijbels rule-of-thumb bandwidth (19.9) and find $h _ {\text {rot }}=5.14$. We then calculate the cross-validation criterion using the rule-of-thumb as a baseline. The CV criterion is displayed in Figure 19.5(a). The minimizer is $h _ {\mathrm{cv}}=4.32$ which is somewhat smaller than the ROT bandwidth.

We calculate the local linear estimator using both bandwidths and display the estimates in Figure 19.5(b). The regression functions are increasing for experience levels up to 20 years and then become flat. While the functions are roughly concave they are noticably different than a traditional quadratic specification. Comparing the estimates, the smaller CV-selected bandwidth produces a regression estimate which is a bit too wavy while the ROT bandwidth produces a regression estimate which is much smoother yet captures the same essential features. Based on this inspection we select the estimate based on the ROT bandwidth (the solid line in panel (b)).

We next consider estimation of the conditional variance function. We calculate the ROT bandwidth for a regression using the squared prediction errors and find $h _ {\text {rot }}=6.77$ which is larger than the bandwidth used for conditional mean estimation. We next calculate the cross-validation functions for conditional variance estimation (regression of squared prediction errors on *experience*) using both NW and LL regression. The CV functions are displayed in Figure 19.6(a). The CV plots are quite interesting. For the LL estimator the CV function has a local minimum around $h=5$ but the global minimizer is unbounded. The CV function for the NW estimator is globally decreasing with an unbounded minimizer. The NW also achieves a considerably lower CV value than the LL estimator. This means that the CV-selected variance estimator is the NW estimator with $h=\infty$, which is the simple full-sample estimator $\widehat{\sigma}^{2}$ calculated with the prediction errors.

We next compute standard errors for the regression function estimates using formula (19.18). In Figure 19.6(b) we display the estimated regression (the same as Figure 19.5 using the ROT bandwidth) along with 95\% asymptotic confidence bands computed as in (19.20). By displaying the confidence bands we can see that there is considerable imprecision in the estimator for low experience levels. We can still see that the estimates and confidence bands show that the experience profile is increasing up to about 20 years of experience and then flattens above 20 years. The estimates imply that for this population (Black men who are high school graduates) the average wage rises for the first 20 years of work experience (from 18 to 38 years of age) and then flattens with no further increases in average wages for the next 20 years of work experience (from 38 to 58 years of age).

*[Figure 19.5: image not reproduced; see manuscript p. 693.]*
Figure 19.5: Log Wage Regression on Experience

*[Figure 19.6: image not reproduced; see manuscript p. 694.]*
Figure 19.6: Confidence Band Construction

**Referenced equations:**

$$
    h _ {\mathrm{rot}}=0.58\left(\frac{\widehat{\sigma}^{2}\left(\xi _ {2}-\xi _ {1}\right)}{n \widehat{B}}\right)^{1 / 5} . \qquad (19.9)
$$

$$
    \widehat{𝑽} _ {\widehat{\beta}}(x)=\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1}\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2} Z _ {i}(x) Z _ {i}(x)^{\prime} \widetilde{e} _ {i}^{2}\right)\left(𝒁^{\prime} 𝑲 𝒁\right)^{-1} . \qquad (19.18)
$$

$$
    \widehat{m}(x) \pm 1.96 \sqrt{\widehat{V} _ {\widehat{m}(x)}} . \qquad (19.20)
$$

**Note (addendum).** Mathematical completion: Two mathematical features of the empirical results warrant explicit note: (1) At *experience* $= 0$, estimation occurs at the hard lower boundary $\underline{x} = 0$ of regressor support $[0, \infty)$, where local linear regression retains $O(h^{2})$ bias (`Theorem 19.6`) rather than the $O(h)$ boundary bias of Nadaraya–Watson (`Theorem 19.5`), while the wider confidence band in Figure 19.6(b) near $x = 0$ reflects both lower density $f(0+)$ of young workers and the larger boundary variance constant $R _ {K}^{\ast} \approx 1.786 \gt R _ {K} \approx 0.282$ for the Gaussian kernel (a $\sqrt{R _ {K}^{\ast}/R _ {K}} \approx 2.52$-fold boundary SE factor relative to an interior point of equal density, automatically captured by the sandwich variance estimator (19.18)!). (2) In the conditional variance CV step using $\widetilde{e} _ {i}^{2}$ with a Gaussian kernel, as $h \to \infty$ the leave-one-out NW variance predictor satisfies $\lim _ {h\to\infty}\widetilde{\sigma} _ {-i}^{2}(X _ {i}, h) = \frac{1}{n-1}\sum _ {j \ne i}\widetilde{e} _ {j}^{2}$, so $h _ {\mathrm{cv}} = \infty$ means the constant homoskedastic predictor minimizes leave-one-out squared prediction error for $\widetilde{e} _ {i}^{2}$ and yields the full-sample constant estimator $\widehat{\sigma}^{2}(x, \infty) = \frac{1}{n}\sum _ {i=1}^{n}\widetilde{e} _ {i}^{2}$ across all $x$.

**Note.** Section 19.19 Application to Wage Regression. Source passage: Ch_19/Ch_19.md, lines 706-724; manuscript p. 692-694.
