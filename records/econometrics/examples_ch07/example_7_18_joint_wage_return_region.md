[Econometrics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.18 joint wage return region)

**Depends on:** Result (7.18 coverage of the Wald confidence region), Example (7.11 log wage transformations)

**Statement.**
To illustrate the construction of a confidence region, consider the estimated regression (7.31) of

$$
    \widehat{\log (\mathit{wage})}=\beta _ {1} \mathit{education}+\beta _ {2} \mathit{experience}+\beta _ {3} \mathit{experience}^{2} / 100+\beta _ {4} .
$$

Suppose that the two parameters of interest are the percentage return to education $\theta _ {1}=100 \beta _ {1}$ and the percentage return to experience for individuals with 10 years experience $\theta _ {2}=100 \beta _ {2}+20 \beta _ {3}$. These two parameters are a linear transformation of the regression parameters with point estimates

$$
    \widehat{\theta}=\left(\begin{array}{cccc}
    100 & 0 & 0 & 0 \cr
    0 & 100 & 20 & 0
    \end{array}\right) \widehat{\beta}=\binom{11.8}{1.2},
$$

and have the covariance matrix estimate

$$
    \widehat{𝑽} _ {\widehat{\theta}}=\left(\begin{array}{cccc}
    0 & 100 & 0 & 0 \cr
    0 & 0 & 100 & 20
    \end{array}\right) \widehat{𝑽} _ {\widehat{\beta}}\left(\begin{array}{cc}
    0 & 0 \cr
    100 & 0 \cr
    0 & 100 \cr
    0 & 20
    \end{array}\right)=\left(\begin{array}{cc}
    0.632 & 0.103 \cr
    0.103 & 0.157
    \end{array}\right)
$$

with inverse

$$
    \widehat{𝑽} _ {\widehat{\theta}}^{-1}=\left(\begin{array}{cc}
    1.77 & -1.16 \cr
    -1.16 & 7.13
    \end{array}\right) .
$$

Thus the Wald statistic is

$$
    \begin{aligned}
    W(\theta) & =(\widehat{\theta}-\theta)^{\prime} \widehat{𝑽} _ {\widehat{\theta}}^{-1}(\widehat{\theta}-\theta) \cr
    & =\binom{11.8-\theta _ {1}}{1.2-\theta _ {2}}^{\prime}\left(\begin{array}{cc}
    1.77 & -1.16 \cr
    -1.16 & 7.13
    \end{array}\right)\binom{11.8-\theta _ {1}}{1.2-\theta _ {2}} \cr
    & =1.77\left(11.8-\theta _ {1}\right)^{2}-2.32\left(11.8-\theta _ {1}\right)\left(1.2-\theta _ {2}\right)+7.13\left(1.2-\theta _ {2}\right)^{2} .
    \end{aligned}
$$

The 90\% quantile of the $\chi _ {2}^{2}$ distribution is 4.605 (we use the $\chi _ {2}^{2}$ distribution as the dimension of $\theta$ is two) so an asymptotic 90\% confidence region for the two parameters is the interior of the ellipse $W(\theta)=$ 4.605 which is displayed in Figure 7.5. Since the estimated correlation of the two coefficient estimates is modest (about 0.3) the region is modestly elliptical.

*[Figure 7.5: image not reproduced; see manuscript p. 186.]*
Figure 7.5: Confidence Region for Return to Experience and Return to Education

**Referenced equations:**

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.008)}{0.118} \mathit{education}+\underset{(0.006)}{0.016} \mathit{experience}- \underset{(0.012)}{0.022} \mathit{experience}^{2} / 100+\underset{(0.157)}{0.947} . \qquad (7.31)
$$

**Note (printed slip).** In the display for V̂\_θ̂ the matrix multiplying V̂\_β̂ on the left is printed with rows (0, 100, 0, 0) and (0, 0, 100, 20), and its transpose is printed on the right: every entry is shifted one column to the right. The correct matrix is the one in the preceding display for θ̂, with rows (100, 0, 0, 0) and (0, 100, 20, 0). The printed result, [0.632, 0.103; 0.103, 0.157], agrees up to rounding with the correct matrix.

**Note (addendum).** Mathematical completion: From $\widehat{𝑽} _ {\widehat{\theta}} = \bigl[\substack{0.632\cr 0.103}\mkern4mu \substack{0.103\cr 0.157}\bigr]$ (with determinant $0.632(0.157) - 0.103^{2} = 0.088615 \gt 0$ and correlation $0.103/\sqrt{0.632 \times 0.157} \approx 0.327$), the ${2 \times 2}$ inverse is $0.088615^{-1}\bigl[\substack{0.157\cr -0.103}\mkern4mu \substack{-0.103\cr 0.632}\bigr] \approx \bigl[\substack{1.7717\cr -1.1623}\mkern4mu \substack{-1.1623\cr 7.1320}\bigr]$, confirming the rounded display, and for $q = 2$ the exact $\chi _ {2}^{2}$ CDF $F _ {2}(u) = 1 - e^{-u/2}$ ($u \ge 0$) gives $c _ {0.90} = -2\ln(0.10) = 2\ln(10) \approx 4.60517$. Note that the coordinate projections of the joint $90{\char"25}$ ellipse $W(\theta) \le 4.605$ onto $\theta _ {1}$ and $\theta _ {2}$ equal $\widehat{\theta} _ {j} \pm \sqrt{4.605}\thinspace s(\widehat{\theta} _ {j}) \approx \widehat{\theta} _ {j} \pm 2.146\thinspace s(\widehat{\theta} _ {j})$, strictly wider than the individual $90{\char"25}$ marginal intervals $\widehat{\theta} _ {j} \pm 1.645\thinspace s(\widehat{\theta} _ {j})$ of Section 7.13.

**Note.** Section 7.18 Confidence Regions. Source passage: Ch_07/Ch_07.md, lines 1152-1209; manuscript p. 185-186.
