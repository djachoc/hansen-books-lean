[Econometrics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.14 wage on education)

**Depends on:** Result (7.14 pointwise regression interval)

**Statement.**
To illustrate we return to the log wage regression (3.12) of Section 3.7. The estimated regression equation is

$$
    \widehat{\log (\mathit{wage})}=x^{\prime} \widehat{\beta}=0.155 x+0.698
$$

where $x=\mathit{education}$. The covariance matrix estimate from (4.43) is

$$
    \widehat{𝑽} _ {\widehat{\beta}}=\left(\begin{array}{cc}
    0.001 & -0.015 \cr
    -0.015 & 0.243
    \end{array}\right) .
$$

Thus the 95\% confidence interval for the regression is

$$
    0.155 x+0.698 \pm 1.96 \sqrt{0.001 x^{2}-0.030 x+0.243} .
$$

The estimated regression and 95\% intervals are shown in Figure 7.4(a). Notice that the confidence bands take a hyperbolic shape. This means that the regression line is less precisely estimated for large and small values of *education*.

**Referenced equations:**

$$
    \widehat{\log (\textit{wage})}=0.155 \textit{education}+0.698 . \qquad (3.12)
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2} & =\left(\begin{array}{cc}
    5010 & 314 \cr
    314 & 20
    \end{array}\right)^{-1}\left(\begin{array}{ll}
    763.26 & 48.513 \cr
    48.513 & 3.1078
    \end{array}\right)\left(\begin{array}{cc}
    5010 & 314 \cr
    314 & 20
    \end{array}\right)^{-1} \cr
    & =\left(\begin{array}{cc}
    0.001 & -0.015 \cr
    -0.015 & 0.243
    \end{array}\right) . \qquad (4.43)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Writing $z(x) = (x, 1)' \in ℝ^{2}$ for scalar $x = \mathit{education}$ (where the display writes $x'\widehat{\beta}$ as shorthand for $z(x)'\widehat{\beta}$), the estimated variance quadratic $z(x)'\widehat{𝑽} _ {\widehat{\beta}}z(x) = 0.001x^{2} - 0.030x + 0.243 = 0.001(x - 15)^{2} + 0.018$ is strictly positive for every $x \in ℝ$ (discriminant $(-0.030)^{2} - 4(0.001)(0.243) = -7.2 \times 10^{-5} \lt 0$), attaining its minimum standard error $\sqrt{0.018} \approx 0.134$ at $x = 15$ years of education and growing asymptotically linearly like $0.001^{1/2}\vert x - 15\vert$ away from ${15}$ (producing the two branches of a hyperbola).

**Note.** Section 7.14 Regression Intervals. Source passage: Ch_07/Ch_07.md, lines 1009-1030; manuscript p. 182.
