[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.4 orthogonal polynomials)

**Depends on:** Definition (20.1 series least squares estimator), Definition (20.2 polynomial regression model)

**Statement.**
A computationally more robust implementation can be obtained by using orthogonal polynomials. These are linear combinations of the polynomial basis functions and produce identical regression estimators (20.6). The goal of orthogonal polynomials is to produce regressors which are either orthogonal or close to orthogonal and have similar variances so that $𝑿 _ {K}^{\prime} 𝑿 _ {K}$ is close to diagonal with similar diagonal elements. These orthogonalized regressors $X _ {K}^{\ast}=𝑨 _ {K} X _ {K}$ can be written as linear combinations of the original variables $X _ {K}$. If the regressors are orthogonalized then the regression estimator (20.6) is modified by replacing $X _ {K}(x)$ with $X _ {K}^{\ast}(x)=𝑨 _ {K} X _ {K}(x)$.

One approach is to use sample orthogonalization. This is done by a sequence of regressions of $X _ {i}^{j}$ on the previously orthogonalized variables and then rescaling. This will result in perfectly orthogonalized variables. This is what is implemented in many statistical packages under the label "orthogonal polynomials", for example, the function poly in R. If this is done then the least squares coefficients have no meaning outside this specific sample and it is not convenient for calculation of $\widehat{m} _ {K}(x)$ for values of $x$ other than sample values. This is the approach used for the examples presented in the previous section.

Another approach is to use an algebraic orthogonal polynomial. This is a polynomial which is orthogonal with respect to a known weight function $w(x)$. Specifically, it is a sequence $p _ {j}(x), j=0,1,2, \ldots$, with the property that $\int p _ {j}(x) p _ {\ell}(x) w(x) d x=0$ for $j \neq \ell$. This means that if $w(x)=f(x)$, the marginal density of $X$, then the basis transformations $p _ {j}(X)$ will be mutually orthogonal (in expectation). Since we do now know the density of $X$ this is not feasible in practice, but if $w(x)$ is close to the density of $X$ then we can expect that the basis transformations will be close to mutually orthogonal. To implement an algebraic orthogonal polynomial you first should rescale your $X$ variable so that it satisfies the support for the weight function $w(x)$.

The following three choices are most relevant for economic applications.

**Legendre Polynomial**. These are orthogonal with respect to the uniform density on [-1,1]. (So should be applied to regressors scaled to have support in [-1, 1].)

$$
    p _ {j}(x)=\frac{1}{2^{j}} \sum _ {\ell=0}^{j}\binom{j}{\ell}^{2}(x-1)^{j-\ell}(x+1)^{\ell} .
$$

For example, the first four are $p _ {0}(x)=1, p _ {1}(x)=x, p _ {2}(x)=\left(3 x^{2}-1\right) / 2$, and $p _ {3}(x)=\left(5 x^{3}-3 x\right) / 2$. The best computational method is the recurrence relationship

$$
    p _ {j+1}(x)=\frac{(2 j+1) x p _ {j}(x)-j p _ {j-1}(x)}{j+1} .
$$

**Laguerre Polynomial**. These are orthogonal with respect to the exponential density $e^{-x}$ on $[0, \infty)$. (So should be applied to non-negative regressors scaled if possible to have approximately unit mean and/or variance.)

$$
    p _ {j}(x)=\sum _ {\ell=0}^{j}\binom{j}{\ell} \frac{(-x)^{\ell}}{\ell!} .
$$

For example, the first four are $p _ {0}(x)=1, p _ {1}(x)=1-x, p _ {2}(x)=\left(x^{2}-4 x+2\right) / 2$, and $p _ {3}(x)=\left(-x^{3}+9 x^{2}-18 x+6\right) / 6$. The best computational method is the recurrence relationship

$$
    p _ {j+1}(x)=\frac{(2 j+1-x) p _ {j}(x)-j p _ {j-1}(x)}{j+1} .
$$

**Hermite Polynomial**. These are orthogonal with respect to the standard normal density on $(-\infty, \infty)$. (So should be applied to regressors scaled to have mean zero and variance one.)

$$
    p _ {j}(x)=j!\sum _ {\ell=0}^{\lfloor j / 2\rfloor} \frac{(-1 / 2)^{\ell} x^{\ell-2 j}}{\ell!(j-2 \ell!)} .
$$

For example, the first four are $p _ {0}(x)=1, p _ {1}(x)=x, p _ {2}(x)=x^{2}-1$, and $p _ {3}(x)=x^{3}-3 x$. The best computational method is the recurrence relationship

$$
    p _ {j+1}(x)=x p _ {j}(x)-j p _ {j-1}(x) .
$$

**Referenced equations:**

$$
    \widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K} . \qquad (20.6)
$$

**Note (printed slip).** The explicit summation formula for the Hermite polynomial prints $x^{\ell-2 j}$ in the numerator and $(j-2 \ell!)$ in the denominator; read $x^{j-2 \ell}$ and $(j-2 \ell)!$, matching the listed polynomials $p _ 0, p _ 1, p _ 2, p _ 3$ and recurrence immediately following.

**Note (addendum).** Mathematical completion: Each classical family is orthogonal with respect to a distinct reference weight $w(x)\thinspace dx$ rather than an arbitrary regressor law $P _ {X}$: Legendre polynomials $p _ {j}$ satisfy $\int _ {-1}^{1} p _ {j}(x)p _ {\ell}(x)\thinspace dx = \frac{2}{2j+1}\delta _ {j\ell}$ (Tsybakov (2009, eq. (1.11)); with endpoint normalization $p _ {j}(1) = 1$, $p _ {j}(-1) = (-1)^{j}$, and $\sup _ {x \in [-1,1]}\vert p _ {j}(x)\vert = 1$), Chebyshev polynomials of the first kind $T _ {j}(\cos\theta) = \cos(j\theta)$ satisfy $\int _ {-1}^{1} T _ {j}(x)T _ {\ell}(x)(1 - x^{2})^{-1/2}\thinspace dx = \frac{\pi}{2}\delta _ {j\ell}$ for $j \ge 1$ ($\pi$ for $j = \ell = 0$) with $\sup _ {x \in [-1,1]}\vert T _ {j}(x)\vert = 1$, Laguerre polynomials satisfy $\int _ {0}^{\infty} L _ {j}(x)L _ {\ell}(x)e^{-x}\thinspace dx = \delta _ {j\ell}$, and probabilists' Hermite polynomials $He _ {j}(x) = (-1)^{j}e^{x^{2}/2}\frac{d^{j}}{dx^{j}}e^{-x^{2}/2}$ satisfy $\int _ {-\infty}^{\infty} He _ {j}(x)He _ {\ell}(x)(2\pi)^{-1/2}e^{-x^{2}/2}\thinspace dx = j!\thinspace\delta _ {j\ell}$. Even when $P _ {X}$ differs from $w(x)\thinspace dx$ so $𝔼[Z _ {K}(X)Z _ {K}(X)^{\prime}] \ne 𝑰 _ {K}$, affine rescaling onto $[-1, 1]$ and expanding in Chebyshev or Legendre polynomials reduces the design condition number $\kappa(𝑸 _ {K}) = \lambda _ {\max}(𝑸 _ {K})/\lambda _ {\min}(𝑸 _ {K})$ relative to the raw monomial Hilbert matrix $H _ {K} = (\frac{1}{j+\ell+1}) _ {0 \le j,\ell \le p}$ on $[0, 1]$, whose condition number grows exponentially at rate $\kappa(H _ {K}) \asymp (1 + \sqrt{2})^{4K}/\sqrt{K}$.

**Note.** Defines orthogonalized polynomial regressors $X _ K^\ast = 𝑨 _ K X _ K$ (which leave the fitted regression estimator (20.6) invariant), contrasting sample orthogonalization with algebraic orthogonal polynomials (Legendre on $[-1, 1]$, Laguerre on $[0, \infty)$, and probabilists' Hermite on $(-\infty, \infty){}$) and giving their three-term recurrences. Section 20.4 Orthogonal Polynomials. Source passage: Ch_20/Ch_20.md, lines 124-166; manuscript p. 710-711.

**Note (references).** (1) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
