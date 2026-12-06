[Econometrics: records](../README.md) / [`examples_ch26`](README.md)

### Example (26.9 Koppelman transportation general multinomial probit)

**Depends on:** Example (26.4 Koppelman transportation conditional logit), Definition (26.9 general multinomial probit and differenced utility), Definition (26.9 GHK simulated maximum likelihood)

**Statement.**
To illustrate, we estimate the general multinomial probit model for the transportation application. We set the base alternative to train and the scale alternative to air. The coefficient estimates are reported in Table 26.1 and marginal effects in Table 26.2. We see that the estimated marginal effects with respect to cost and travel time are considerably smaller than in the conditional logit model. This indicates greatly reduced price elasticity (-0.3) and travel time elasticity (-1.1). Suppose (as we considered in Section 26.4) that high-speed rail reduces train travel time by 33\%. The multinomial probit estimates imply that this increases train travel from 17\% to 24\% - about a 40\% increase. This is substantial but one-half of the increase estimated by conditional logit.

A multinomial probit model with four alternatives has five covariance parameters. The estimates for the transportation application are reported in the following ${3 \times 3}$ table. The diagonal elements are the variance estimates, the off-diagonal elements are the correlation estimates. One interesting finding is that the estimated correlation between air and car travel is 0.99, which is similar to the estimate from the nested logit model. In both frameworks the estimates indicate a high correlation between air and car travel, implying that specifications with independent errors are misspecified.

$$
    \left[\begin{array}{ccc}
    \widehat{\sigma} _ {\mathtt{Air}}^{2}=2 & & \cr
    \widehat{\rho} _ {\mathtt{Air}, \mathtt{Bus}}=0.60 & \widehat{\sigma} _ {\mathtt{Bus}}^{2}=0.41 & \cr
    \widehat{\rho} _ {\mathtt{Air}, \mathtt{Car}}=0.99 & \widehat{\rho} _ {\mathtt{Car}, \mathtt{Bus}}=0.60 & \widehat{\sigma} _ {\mathtt{Car}}^{2}=3.8
    \end{array}\right]
$$

**Note (addendum).** Mathematical completion: Three numerical and structural details clarify these estimates: (1) Using Table 26.2 (`Multi. Probit` column, divided by ${100}$) and $\bar{P} _ {\mathtt{Train}} = 0.17$, the approximate own-price elasticity is $(-0.0008/0.17)(56) = -0.264 \approx -0.3$, travel-time elasticity is $(-0.0009/0.17)(224) = -1.186$ (reported as $-1.1$ from unrounded AME), and a ${75}$-minute HSR time cut adds $(75)(0.0009) = 0.0675$ to ${0.17}$, yielding $0.2375 \approx 24{\char"25}$ (a $0.0675/0.17 \approx 39.7{\char"25} \approx 40{\char"25}$ relative increase). (2) With $J = 4$, there are $\frac{4 \times 3}{2} - 1 = 5$ free covariance parameters in the ${3 \times 3}$ *differenced* error covariance matrix $\Sigma _ {\mathtt{Train}} = \mathop{\mathrm{var}}\nolimits(\varepsilon _ {\mathtt{Air}} - \varepsilon _ {\mathtt{Train}}, \varepsilon _ {\mathtt{Bus}} - \varepsilon _ {\mathtt{Train}}, \varepsilon _ {\mathtt{Car}} - \varepsilon _ {\mathtt{Train}})$, with scale normalization $\sigma _ {\mathtt{Air},\mathtt{Train}}^{2} = 2$ matching Stata's `cmmprobit`. Crucially, under i.i.d. $\mathrm{N}(0, 1)$ structural errors (26.20), the benchmark differenced variances are $(2, 2, 2)$ and benchmark differenced correlations are $\frac{1}{\sqrt{2 \cdot 2}} = 0.50$ (not ${0}$); nonetheless, $\widehat{\rho} _ {\mathtt{Air},\mathtt{Car}} = 0.99$, heteroskedastic variances $(2, 0.41, 3.8)$, and $L R = 2(-2017.4 - (-2109.3)) = 183.8$ (${5}$ d.f.) decisively reject independent errors. (3) The reported ${3 \times 3}$ differenced correlation matrix $\widehat{R}$ has determinant $1 + 2(0.60)(0.99)(0.60) - (0.60^{2} + 0.99^{2} + 0.60^{2}) = 0.0127 \gt 0$ (and leading ${2 \times 2}$ minor $1 - 0.60^{2} = 0.64 \gt 0$), confirming $\widehat{\Sigma} _ {\mathtt{Train}} \gt 0$ is positive definite (though near-collinear between `Air` and `Car`).

**Note.** Section 26.9 General Multinomial Probit. Source passage: Ch_26/Ch_26.md, lines 468-478; manuscript p. 843.
