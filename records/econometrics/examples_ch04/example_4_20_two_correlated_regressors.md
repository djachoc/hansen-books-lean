[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.20 two correlated regressors)

**Depends on:** Definition (4.20 near multicollinearity), Theorem 4.2

**Statement.**
We can see the impact of near multicollinearity on precision in a simple homoskedastic linear regression model with two regressors

$$
    Y=X _ {1} \beta _ {1}+X _ {2} \beta _ {2}+e,
$$

and

$$
    \frac{1}{n} 𝑿^{\prime} 𝑿=\left(\begin{array}{cc}
    1 & \rho \cr
    \rho & 1
    \end{array}\right) .
$$

In this case

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\frac{\sigma^{2}}{n}\left(\begin{array}{cc}
    1 & \rho \cr
    \rho & 1
    \end{array}\right)^{-1}=\frac{\sigma^{2}}{n\left(1-\rho^{2}\right)}\left(\begin{array}{cc}
    1 & -\rho \cr
    -\rho & 1
    \end{array}\right) .
$$

The correlation $\rho$ indexes collinearity since as $\rho$ approaches 1 the matrix becomes singular. We can see the effect of collinearity on precision by observing that the variance of a coefficient estimate $\sigma^{2}\left[n\left(1-\rho^{2}\right)\right]^{-1}$ approaches infinity as $\rho$ approaches 1. Thus the more "collinear" are the regressors the worse the precision of the individual coefficient estimates.

What is happening is that when the regressors are highly dependent it is statistically difficult to disentangle the impact of $\beta _ {1}$ from that of $\beta _ {2}$. As a consequence the precision of individual estimates are reduced.

**Note (addendum).** Mathematical completion: For $\frac{1}{n}𝑿'𝑿 = \bigl[\substack{1\cr \rho}\mkern4mu \substack{\rho\cr 1}\bigr]$, the eigenvalues are $1 + \rho$ and $1 - \rho$ with determinant $1 - \rho^{2}$, so positive definiteness $𝑿'𝑿 \gt 𝟎$ holds **if and only if** $\rho \in (-1, 1)$ (both $\rho \to +1$ *and* $\rho \to -1$ cause strict multicollinearity and send $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {j} \mid 𝑿] = \frac{\sigma^{2}}{n(1 - \rho^{2})} \to +\infty$, where $\mathrm{VIF} _ {1} = \mathrm{VIF} _ {2} = (1 - \rho^{2})^{-1}$). Notice also that although individual slope variances explode as ${\rho \to 1}$, $\mathop{\mathrm{cov}}\nolimits(\widehat{\beta} _ {1}, \widehat{\beta} _ {2} \mid 𝑿) = -\frac{\rho\sigma^{2}}{n(1 - \rho^{2})}$ becomes strongly negative so the sum $\widehat{\beta} _ {1} + \widehat{\beta} _ {2}$ remains precisely estimated with $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {1} + \widehat{\beta} _ {2} \mid 𝑿] = \frac{2\sigma^{2}(1 - \rho)}{n(1 - \rho^{2})} = \frac{2\sigma^{2}}{n(1 + \rho)} \to \frac{\sigma^{2}}{n} \lt \infty$ as ${\rho \uparrow 1}$.

**Note.** Section 4.20 Multicollinearity. Source passage: Ch_04/Ch_04.md, lines 1297-1326; manuscript p. 123.
