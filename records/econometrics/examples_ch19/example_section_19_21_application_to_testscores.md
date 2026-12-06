[Econometrics: records](../README.md) / [`examples_ch19`](README.md)

### Example (Section 19.21 Application to Testscores)

**Depends on:** Definition (19.9 Rule-of-Thumb bandwidth), Definition (19.12 cross-validation bandwidth), Definition (19.17 pointwise confidence intervals), Definition (19.20 clustered local linear estimator and delete-cluster prediction errors), Definition (19.20 clustered variance estimator and delete-cluster cross-validation)

**Statement.**
We illustrate kernel regression with clustered observations by using the Duflo, Dupas, and Kremer (2011) investigation of the effect of student tracking on testscores. Recall that the core question was effect of the dummy variable *tracking* on the continuous variable *testscore*. A set of controls were included including a continuous variable *percentile* which recorded the student's initial test score (as a percentile). We investigate the authors' specification of this control using local linear regression.

We took the subsample of 1487 girls who experienced tracking and estimated the regression of *testscores* on *percentile*. For this application we used unstandardized ${ }^{7}$ test scores which range from 0 to about 40. We used local linear regression with a Gaussian kernel.

First consider bandwidth selection. The Fan-Ghybels ROT and conventional cross-validation bandwidths are $h _ {\text {rot }}=6.7$ and $h _ {\mathrm{cv}}=12.3$. We then calculated the clustered cross-validation criterion which has minimizer $h _ {\mathrm{cv}}=6.2$. To understand the differences we plot the standard and clustered cross-validation functions in Figure 19.7(a). In order to plot on the same graph we normalize each by subtracting their minimized value (so each is minimized at zero). What we can see from Figure 19.7(a) is that while the conventional CV criterion is sharply minimized at $h=12.3$, the clustered CV criterion is essentially flat between 5 and 11. This means that the clustered CV criterion has difficulty discriminating between these bandwidth choices.

Using the bandwidth selected by clustered cross-validation, we calculate the local linear estimator $\widehat{m} _ {\mathrm{LL}}(x)$ of the regression function. The estimate is plotted in Figure 19.7(b). We calculate the delete-cluster prediction errors $\widetilde{𝒆} _ {g}$ and use these to calculate the standard errors for the local linear estimator $\widehat{m} _ {\mathrm{LL}}(x)$ using formula (19.25). (These standard errors are roughly twice as large as those calculated using the non-clustered formula.) We use the standard errors to calculate 95\% asymptotic pointwise confidence bands as in (19.20). These are plotted in Figure 19.7(b) along with the point estimate. Also plotted for comparison is an estimated linear regression line. The local linear estimator is similar to the global linear regression for initial percentiles below 80\%. But for initial percentiles above 80\% the two lines diverge. The confidence bands suggest that these differences are statistically meaningful. Students with initial testscores at the top of the initial distribution have higher final testscores on average than predicted by a linear specification.

*[Figure 19.7: image not reproduced; see manuscript p. 696.]*
Figure 19.7: Testscore as a Function of Initial Percentile

**Referenced equations:**

$$
    \widehat{m}(x) \pm 1.96 \sqrt{\widehat{V} _ {\widehat{m}(x)}} . \qquad (19.20)
$$

$$
    \widehat{𝑽} _ {\widehat{\beta}}(x)=\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x)^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1}\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x) 𝑲 _ {g}(x) \widetilde{𝒆} _ {g} \widetilde{𝒆} _ {g}^{\prime} 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)\left(\sum _ {g=1}^{G} 𝒁 _ {g}(x) 𝑲 _ {g}(x) 𝒁 _ {g}(x)\right)^{-1} . \qquad (19.25)
$$

**Note.** Footnote 7 notes that this application uses unstandardized test scores (ranging from 0 to about 40), whereas Section 4.21 followed Duflo, Dupas, and Kremer (2011) in normalizing test scores to mean zero and unit variance. Section 19.21 Application to Testscores. Source passage: Ch_19/Ch_19.md, lines 800-809; manuscript p. 695-696.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)
