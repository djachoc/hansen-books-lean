[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.2 gamma likelihood derivatives)

**Depends on:** Definition (12.2 gradient), Definition (12.2 Hessian)

**Statement.**
As another example, take the gamma distribution. It has negative log-likelihood

$$
    f(\alpha, \beta)=n \log \Gamma(\alpha)+n \alpha \log (\beta)+(1-\alpha) \sum _ {i=1}^{n} \log \left(X _ {i}\right)+\sum _ {i=1}^{n} \frac{X _ {i}}{\beta} .
$$

The gradient is

$$
    g(\alpha, \beta)=\binom{\frac{\partial}{\partial \alpha} f(\alpha, \beta)}{\frac{\partial}{\partial \beta} f(\alpha, \beta)}=\binom{n \frac{d}{d \alpha} \log \Gamma(\alpha)+n \log (\beta)-\sum _ {i=1}^{n} \log \left(X _ {i}\right)}{\frac{n \alpha}{\beta}-\frac{1}{\beta^{2}} \sum _ {i=1}^{n} X _ {i}} .
$$

The Hessian is

$$
    𝑯(\alpha, \beta)=\left(\begin{array}{cc}
    \frac{\partial^{2}}{\partial \alpha^{2}} f(\alpha, \beta) & \frac{\partial^{2}}{\partial \alpha \partial \beta} f(\alpha, \beta) \cr
    \frac{\partial^{2}}{\partial \beta \partial \alpha} f(\alpha, \beta) & \frac{\partial}{\partial \beta^{2}} f(\alpha, \beta)
    \end{array}\right)=\left(\begin{array}{cc}
    n \frac{d^{2}}{d \alpha^{2}} \log \Gamma(\alpha) & \frac{n}{\beta} \cr
    \frac{n}{\beta} & -\frac{n \alpha}{\beta^{2}}+\frac{2}{\beta^{3}} \sum _ {i=1}^{n} X _ {i}
    \end{array}\right) .
$$

Notice that these expressions depend on $\log \Gamma(\alpha)$, its derivative, and second derivative. (The first and second derivatives of $\log \Gamma(\alpha)$ are known as the **digamma** and **trigamma** functions). None are available in closed form. However, all have been studied in numerical analysis so algorithms are coded for numerical computation. This means that the above gradient and Hessian formulas are straightforward to code. The reason this is worth mentioning at this point is that just because a symbol can be written does not mean that it is numerically convenient for computation. It may be, or may not be.

**Note (printed slip).** The lower-right operator prints ∂ over ∂β² where the second derivative on the right calls for ∂² in the numerator.

**Note (addendum).** Mathematical completion: Note first a parameterization change relative to `Definition (3.17 gamma distribution)`: here ${\beta \gt 0}$ denotes the *scale* parameter (density $\frac{1}{\Gamma(\alpha)\beta^{\alpha}}x^{\alpha-1}e^{-x/\beta}$, replacing the rate parameter $\beta$ of Section 3.17 by $1/\beta$), and well-posedness and $C^{\infty}$ smoothness of $f(\alpha, \beta)$ require $(\alpha, \beta) \in (0, \infty)^{2}$ and $X _ {i} \gt 0$ for all $i = 1, \dots, n$. Differentiating Weierstrass's series for the digamma function $\psi(\alpha) := \frac{d}{d\alpha}\log\Gamma(\alpha)$ term-by-term shows that the trigamma function $\psi _ {1}(\alpha) := \frac{d^{2}}{d\alpha^{2}}\log\Gamma(\alpha) = \sum _ {k=0}^{\infty}(\alpha + k)^{-2}$ satisfies the strict telescoping lower bound $\psi _ {1}(\alpha) \gt \sum _ {k=0}^{\infty}\frac{1}{(\alpha + k)(\alpha + k + 1)} = \frac{1}{\alpha} \gt 0$ for all ${\alpha \gt 0}$. Nevertheless, $f(\alpha, \beta)$ is not globally convex on $(0, \infty)^{2}$ because $H _ {22}(\alpha, \beta) = -\frac{n\alpha}{\beta^{2}} + \frac{2}{\beta^{3}}\sum _ {i=1}^{n}X _ {i} \lt 0$ whenever $\beta \gt 2\bar{X} _ {n}/\alpha$. Along the profile curve $\widehat{\beta}(\alpha) = \bar{X} _ {n}/\alpha$, however, $H _ {11}(\alpha, \widehat{\beta}(\alpha)) = n\psi _ {1}(\alpha) \gt 0$, $H _ {22}(\alpha, \widehat{\beta}(\alpha)) = n\alpha^{3}/\bar{X} _ {n}^{2} \gt 0$, and $\det 𝑯(\alpha, \widehat{\beta}(\alpha)) = \frac{n^{2}\alpha^{2}}{\bar{X} _ {n}^{2}}(\alpha\psi _ {1}(\alpha) - 1) \gt 0$, so $𝑯$ is strictly positive definite at every point satisfying the $\beta$ first-order condition.

**Note.** Section 3.17 introduces the gamma model. Here α and β are its shape and scale, and the sample consists of the Xᵢ in the likelihood. Section 12.2 Numerical Function Evaluation and Differentiation. Source passage: Ch_12/Ch_12.md, lines 71-95; manuscript p. 250-251.
