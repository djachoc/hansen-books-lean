[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (Section 10.2 CPS wage regression)

**Depends on:** Exercise 7.8

**Statement.**
To motivate our discussion we focus on the application presented in Section 3.7, which is a bivariate regression applied to the CPS subsample of married Black female wage earners with 12 years potential work experience and displayed in Table 3.1. The regression equation is

$$
    \log (\mathit{wage})=\beta _ {1} \mathit{education}+\beta _ {2}+e .
$$

The estimates as reported in (4.44) are

$$
    \log (\mathit{wage})=\underset{(0.031)}{0.155} \mathit{education}+\underset{(0.493)}{0.698}+\widehat{e}
$$

$$
    \begin{gathered}
    \widehat{\sigma}^{2}=\underset{(0.043)}{0.144} \cr
    n=20 .
    \end{gathered}
$$

We focus on four estimates constructed from this regression. The first two are the coefficient estimates $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$. The third is the variance estimate $\widehat{\sigma}^{2}$. The fourth is an estimate of the expected level of wages for an individual with 16 years of education (a college graduate), which turns out to be a nonlinear function of the parameters. Under the simplifying assumption that the error $e$ is independent of the level of education and normally distributed we find that the expected level of wages is

$$
    \begin{aligned}
    \mu & =𝔼[\mathit{wage} \mid \mathit{education}=16] \cr
    & =𝔼\left[\exp \left(16 \beta _ {1}+\beta _ {2}+e\right)\right] \cr
    & =\exp \left(16 \beta _ {1}+\beta _ {2}\right) 𝔼[\exp (e)] \cr
    & =\exp \left(16 \beta _ {1}+\beta _ {2}+\sigma^{2} / 2\right) .
    \end{aligned}
$$

The final equality is $𝔼[\exp (e)]=\exp \left(\sigma^{2} / 2\right)$ which can be obtained from the normal moment generating function. The parameter $\mu$ is a nonlinear function of the coefficients. The natural estimator of $\mu$ replaces the unknowns by the point estimators. Thus

$$
    \widehat{\mu}=\exp \left(16 \widehat{\beta} _ {1}+\widehat{\beta} _ {2}+\widehat{\sigma}^{2} / 2\right)=\underset{(2.29)}{25.80}
$$

The standard error for $\widehat{\mu}$ can be found by extending Exercise 7.8 to find the joint asymptotic distribution of $\widehat{\sigma}^{2}$ and the slope estimates, and then applying the delta method.

We are interested in calculating standard errors and confidence intervals for the four estimates described above.

**Referenced equations:**

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.031)}{0.155} \mathit{education}+\underset{(0.493)}{0.698} . \qquad (4.44)
$$

**Note (addendum).** Mathematical completion: Note two analytical and numerical points in this motivating derivation: (i) the identity $\mu = 𝔼[\mathit{wage} \mid \mathit{education} = 16] = \exp(16\beta _ 1 + \beta _ 2 + \sigma^2/2)$ relies critically on conditional normality and homoskedasticity $e \mid \mathit{education} \sim \mathrm{N}(0, \sigma^2)$ via the Gaussian moment generating function $𝔼[e^{t e} \mid \mathit{education}] = \exp(\frac{1}{2}\sigma^2 t^2)$ at $t = 1$ (if $e$ is non-normal with i.i.d. distribution $F _ e$, $𝔼[e^e] \neq e^{\sigma^2/2}$ and consistent retransformation requires Duan (1983)'s smearing estimator $\exp(16\widehat{\beta} _ 1 + \widehat{\beta} _ 2) \frac{1}{n}\sum _ {i=1}^n \exp(\widehat{e} _ i)$, while heteroskedasticity $\sigma^2(x)$ replaces $\sigma^2$ by $\sigma^2(16){}$); and (ii) evaluating $\exp(16(0.155) + 0.698 + 0.144/2) = \exp(3.25) = 25.7903$, whereas $\widehat{\mu} = 25.80$ uses the unrounded full-sample OLS estimates.

**Note.** Section 10.2 Example. Source passage: Ch_10/Ch_10.md, lines 22-60; manuscript p. 257-258.

**Note (references).** (1) Duan, Naihua (1983): “Smearing estimate: A nonparametric retransformation method,” *Journal of the American Statistical Association*, 78, 605-610. · [DOI 10.1080/01621459.1983.10478017](https://doi.org/10.1080/01621459.1983.10478017)
