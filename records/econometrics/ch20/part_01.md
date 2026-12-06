[Econometrics: records](../README.md) / [`ch20`](../ch20.md) / part 1 of 6

### Definition (20.1 linear series regression model and projection approximation)

**Depends on:** none

**Statement.**
The basic model is identical to that examined in Chapter 19. We assume that there are random variables ( $Y, X$ ) such that $𝔼\left[Y^{2}\right]\lt\infty$ and satisfy the regression model

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2}(X) .
    \end{aligned}
    \qquad (20.1)
$$

The goal is to estimate the CEF $m(x)$. We start with the simple setting where $X$ is scalar and consider more general cases later.

A series regression model is a sequence $K=1,2, \ldots$, of approximating models $m _ {K}(x)$ with $K$ parameters. In this chapter we exclusively focus on linear series models, and in particular polynomials and splines. This is because these are simple, convenient, and cover most applications of series methods in applied economics. Other series models include trigonometric polynomials, wavelets, orthogonal wavelets, B-splines, and neural networks. For a detailed review see Chen (2007).

Linear series regression models take the form

$$
    Y=X _ {K}^{\prime} \beta _ {K}+e _ {K} \qquad (20.2)
$$

where $X _ {K}=X _ {K}(X)$ is a vector of regressors obtained by making transformations of $X$ and $\beta _ {K}$ is a coefficient vector. There are multiple possible definitions of the coefficient $\beta _ {K}$. We define ${ }^{1}$ it by projection

$$
    \beta _ {K}=𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} Y\right]=𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} m(X)\right] . \qquad (20.3)
$$

The series regression error $e _ {K}$ is defined by (20.2) and (20.3), is distinct from the regression error $e$ in (20.1), and is indexed by $K$ because it depends on the regressors $X _ {K}$. The series approximation to $m(x)$ is

$$
    m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K} . \qquad (20.4)
$$

**Note (addendum).** Mathematical completion: Well-posedness of the $L^{2}(P _ {X})$ linear projection coefficient $\beta _ {K} = 𝑸 _ {K}^{-1}𝔼[X _ {K}Y]$ in (20.3) requires Borel measurability of $X _ {K} : 𝒳 \to ℝ^{K}$, finite second moments $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X _ {K}\Vert _ {2}^{2} = \mathop{\mathrm{tr}}\nolimits(𝑸 _ {K}) \lt \infty$, and strict positive definiteness $𝑸 _ {K} = 𝔼[X _ {K}X _ {K}^{\prime}] \gt 0$ (`Theorem 2.5`; when $𝑸 _ {K}$ is singular, $\beta _ {K}$ is non-unique on $\ker(𝑸 _ {K})$, though the orthogonal projection $m _ {K}(X) = X _ {K}^{\prime}\beta _ {K}$ in $L^{2}(P _ {X})$ remains $P _ {X}$-a.s. unique via any generalized inverse $𝑸 _ {K}^{-}$). Because $Y = m(X) + e$ with $𝔼[e \mid X] = 0$, the law of iterated expectations (`Theorem 2.3`) gives $𝔼[X _ {K}e] = 0$ and $\beta _ {K} = 𝑸 _ {K}^{-1}𝔼[X _ {K}m(X)]$, so $m _ {K}(x) = X _ {K}(x)^{\prime}\beta _ {K}$ is the $L^{2}(P _ {X})$ orthogonal projection of $m$ onto $\mathop{\mathrm{span}}\nolimits(X _ {K})$; the composite projection error $e _ {K} = Y - X _ {K}^{\prime}\beta _ {K} = r _ {K}(X) + e$ (with approximation error $r _ {K}(x) = m(x) - m _ {K}(x){}$) satisfies $𝔼[X _ {K}e _ {K}] = 0$ and $𝔼[X _ {K}r _ {K}(X)] = 0$, whereas $𝔼[e _ {K} \mid X] = r _ {K}(X)$ is generally nonzero unless $m \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ $P _ {X}$-a.s.

**Note.** Defines the nonparametric CEF regression model (20.1), the $K$-term linear series regression model (20.2), the population projection coefficient $\beta _ K$ in (20.3), the series regression error $e _ K$, and the series projection approximation $m _ K(x) = X _ K(x)^{\prime} \beta _ K$ in (20.4). A footnote notes that $\beta _ K$ can alternatively be defined via best uniform approximation as in (20.8). Section 20.1 Introduction. Source passage: Ch_20/Ch_20.md, lines 9-40; manuscript p. 707.

**Note (references).** (1) Chen, Xiaohong (2007): “Large sample sieve estimation of semi-nonparametric models,” in James J. Heckman and Edward E. Leamer, (editors) *Handbook of Econometrics*, Volume 6B, 5549-5632, North Holland. · [DOI 10.1016/s1573-4412(07)06076-x](https://doi.org/10.1016/s1573-4412%2807%2906076-x)

---

### Definition (20.1 series least squares estimator)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
The coefficient is typically ${ }^{2}$ estimated by least squares

$$
    \widehat{\beta} _ {K}=\left(\sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {K i} Y _ {i}\right)=\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(𝑿 _ {K}^{\prime} 𝒀\right) . \qquad (20.5)
$$

The estimator for $m(x)$ is

$$
    \widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K} . \qquad (20.6)
$$

**Note (addendum).** Mathematical completion: For sample observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$, uniqueness of $\widehat{\beta} _ {K} = (𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}(𝑿 _ {K}^{\prime}𝒀)$ requires $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K$ (necessitating $n \ge K$, and for univariate polynomial degree $p = K - 1$ at least $K$ distinct sample values $X _ {i}$ by Vandermonde nonsingularity). On the singular event $\lbrace\det(𝑿 _ {K}^{\prime}𝑿 _ {K}) = 0\rbrace$, the least-squares problem $\min _ {b \in ℝ^{K}}\Vert 𝒀 - 𝑿 _ {K}b\Vert _ {2}^{2}$ still admits the minimum-norm measurable solution $\widehat{\beta} _ {K} = (𝑿 _ {K}^{\prime}𝑿 _ {K})^{-}𝑿 _ {K}^{\prime}𝒀$ via the Moore-Penrose pseudoinverse, while under `Assumption 20.1` (`Theorem 20.5`) the event $\lbrace\lambda _ {\min}(n^{-1}𝑿 _ {K}^{\prime}𝑿 _ {K}) \gt 0\rbrace$ holds with probability approaching ${1}$ as $n \to \infty$.

**Note.** Defines the least squares coefficient estimator $\widehat{\beta} _ K$ in (20.5) using the stacked sample design matrix $𝑿 _ K$ and outcome vector $𝒀$, together with the plug-in series CEF estimator $\widehat{m} _ K(x) = X _ K(x)^{\prime} \widehat{\beta} _ K$ in (20.6). Section 20.1 Introduction. Source passage: Ch_20/Ch_20.md, lines 42-52; manuscript p. 708.

---

### Definition (20.2 polynomial regression model)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
The prototypical series regression model for $m(x)$ is a $p^{\text {th }}$ order polynomial

$$
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}+\cdots+\beta _ {p} x^{p} .
$$

We can write it in vector notation as (20.4) where

$$
    X _ {K}(x)=\left(\begin{array}{c}
    1 \cr
    x \cr
    \vdots \cr
    x^{p}
    \end{array}\right) .
$$

The number of parameters is $K=p+1$. Notice that we index $X _ {K}(x)$ and $\beta _ {K}$ by $K$ as their dimensions and values vary with $K$.

The implied **polynomial regression model** for the random pair $(Y, X)$ is (20.2) with

$$
    X _ {K}=X _ {K}(X)=\left(\begin{array}{c}
    1 \cr
    X \cr
    \vdots \cr
    X^{p}
    \end{array}\right) .
$$

**Referenced equations:**

$$
    Y=X _ {K}^{\prime} \beta _ {K}+e _ {K} \qquad (20.2)
$$

$$
    m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K} . \qquad (20.4)
$$

**Note (addendum).** Mathematical completion: For scalar $X$ with finite moments $𝔼[X^{2p}] \lt \infty$, the $(p+1) \times (p+1)$ Hankel moment matrix $𝑸 _ {p+1} = (𝔼[X^{j+\ell}]) _ {0 \le j, \ell \le p}$ is strictly positive definite if and only if the support of $P _ {X}$ has cardinality $\vert\mathop{\mathrm{supp}}\nolimits(P _ {X})\vert \ge p + 1$: indeed, for $c = (c _ {0}, \dots, c _ {p})^{\prime} \ne 0$, $c^{\prime}𝑸 _ {p+1}c = 𝔼[(\sum _ {j=0}^{p}c _ {j}X^{j})^{2}] = 0$ if and only if the nonzero $\text{degree-}\le p$ polynomial $P(x) = \sum _ {j=0}^{p}c _ {j}x^{j}$ vanishes $P _ {X}$-a.s., and $P$ has at most $p$ real roots. Conversely, for discrete regressors taking $M$ distinct values, polynomial orders $p \ge M$ violate $𝑸 _ {p+1} \gt 0$, whereas $p = M - 1$ saturates the conditional expectation $m(x)$ on $\mathop{\mathrm{supp}}\nolimits(P _ {X})$ identically.

**Note.** Defines the $p^{\text{th}}$-order polynomial series approximation with $K = p + 1$ parameters and power regressor vector $X _ K(x) = (1, x, \ldots, x^p)^{\prime}$. Section 20.2 Polynomial Regression. Source passage: Ch_20/Ch_20.md, lines 62-90; manuscript p. 708.

---

### Definition (20.2 basis transformations and linear series expansion)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
In general, a **linear series regression model** takes the form

$$
    m _ {K}(x)=\beta _ {1} \tau _ {1}(x)+\beta _ {2} \tau _ {2}(x)+\cdots+\beta _ {K} \tau _ {K}(x)
$$

where the functions $\tau _ {j}(x)$ are called the **basis transformations**. The polynomial regression model uses the power basis $\tau _ {j}(x)=x^{j-1}$. The model $m _ {K}(x)$ is called a series regression because it is obtained by sequentially adding the series of variables $\tau _ {j}(x)$.

**Note (addendum).** Mathematical completion: For any nonsingular $K \times K$ matrix $𝑨$ ($\det(𝑨) \ne 0$) and transformed basis $Z _ {K}(x) = 𝑨X _ {K}(x)$, both the population $L^{2}(P _ {X})$ projection $m _ {K}(x)$ and—whenever $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K$—the sample fitted regression $\widehat{m} _ {K}(x)$, residual vector $\widehat{𝒆} _ {K}$, leverage scores $h _ {Kii} = Z _ {Ki}^{\prime}(𝒁 _ {K}^{\prime}𝒁 _ {K})^{-1}Z _ {Ki}$, cross-validation criterion $\mathop{\mathrm{CV}}\nolimits(K)$, and HC/CR standard errors $\widehat{s} _ {K}(x)$ are algebraically invariant: $𝒁 _ {K} = 𝑿 _ {K}𝑨^{\prime}$ satisfies $(𝒁 _ {K}^{\prime}𝒁 _ {K})^{-1} = (𝑨^{\prime})^{-1}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}𝑨^{-1}$, so $\widehat{\gamma} _ {K} = (𝑨^{\prime})^{-1}\widehat{\beta} _ {K}$ and $Z _ {K}(x)^{\prime}\widehat{\gamma} _ {K} = X _ {K}(x)^{\prime}\widehat{\beta} _ {K}$ identically for all $x$. In particular, whenever $𝟎 \lt 𝑸 _ {K} \lt \infty$, setting $𝑨 = 𝑸 _ {K}^{-1/2}$ (`Definition (A.13 matrix square root)`) orthonormalizes the basis in $L^{2}(P _ {X})$ so $𝔼[Z _ {K}(X)Z _ {K}(X)^{\prime}] = 𝑰 _ {K}$ without altering any estimator or test statistic (Newey (1997, Section 2)).

**Note.** Defines general basis transformations $\tau _ 1(x), \ldots, \tau _ K(x)$ spanning a linear series regression model $m _ K(x) = \sum _ {j=1}^K \beta _ j \tau _ j(x)$. Section 20.2 Polynomial Regression. Source passage: Ch_20/Ch_20.md, lines 94-100; manuscript p. 708.

**Note (references).** (1) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0)

---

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

---

### Definition (20.5 spline regression model and sieve basis)

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition (20.2 basis transformations and linear series expansion)

**Statement.**
A **spline** is a piecewise polynomial. Typically the order of the polynomial is pre-selected to be linear, quadratic, or cubic. The flexibility of the model is determined by the number of polynomial segments. The join points between the segments are called **knots**.

To impose smoothness and parsimony it is common to constrain the spline function to have continuous derivatives up to the order of the spline. Thus a linear spline is constrained to be continuous, a quadratic spline is constrained to have a continuous first derivative, and a cubic spline is constrained to have continuous first and second derivatives.

A simple way to construct a regression spline is as follows. A linear spline with one knot $\tau$ is

$$
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2}(x-\tau) \mathbb{1}\lbrace x \geq \tau\rbrace .
$$

To see that this is a linear spline, observe that for $x \leq \tau$ the function $m _ {K}(x)=\beta _ {0}+\beta _ {1} x$ is linear with slope $\beta _ {1}$; for $x \geq \tau$ the function $m _ {K}(x)$ is linear with slope $\beta _ {1}+\beta _ {2}$; and the function is continuous at $x=\tau$. Note that $\beta _ {2}$ is the change in the slope at $\tau$. A linear spline with two knots $\tau _ {1}\lt\tau _ {2}$ is

$$
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2}\left(x-\tau _ {1}\right) \mathbb{1}\left\lbrace x \geq \tau _ {2}\right\rbrace+\beta _ {3}\left(x-\tau _ {2}\right) \mathbb{1}\left\lbrace x \geq \tau _ {2}\right\rbrace .
$$

A quadratic spline with one knot is

$$
    m _ {K}(x)=\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}+\beta _ {3}(x-\tau)^{2} \mathbb{1}\lbrace x \geq \tau\rbrace .
$$

To see that this is a quadratic spline, observe that for $x \leq \tau$ the function is the quadratic $\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}$ with second derivative $m _ {K}^{\prime \prime}(\tau)=2 \beta _ {2}$; for $x \geq \tau$ the second derivative is $m _ {K}^{\prime \prime}(\tau)=2\left(\beta _ {2}+\beta _ {3}\right)$; so $2 \beta _ {3}$ is the
change in the second derivative at $\tau$. The first derivative at $x=\tau$ is the continuous function $m _ {K}^{\prime}(\tau)=$ $\beta _ {1}+2 \beta _ {2} \tau$.

In general, a $p^{\text {th }}$-order spline with $N$ knots $\tau _ {1}\lt\tau _ {2}\lt\cdots\lt\tau _ {N}$ is

$$
    m _ {K}(x)=\sum _ {j=0}^{p} \beta _ {j} x^{j}+\sum _ {k=1}^{N} \beta _ {p+k}\left(x-\tau _ {k}\right)^{p} \mathbb{1}\left\lbrace x \geq \tau _ {k}\right\rbrace
$$

which has $K=N+p+1$ coefficients.

The implied **spline regression model** for the random pair $(Y, X)$ is (20.2) where

$$
    X _ {K}=X _ {K}(X)=\left(\begin{array}{c}
    1 \cr
    X \cr
    \vdots \cr
    X^{p} \cr
    \left(X-\tau _ {1}\right)^{p} \mathbb{1}\left\lbrace X \geq \tau _ {1}\right\rbrace \cr
    \vdots \cr
    \left(X-\tau _ {N}\right)^{p} \mathbb{1}\left\lbrace X \geq \tau _ {N}\right\rbrace
    \end{array}\right) .
$$

In practice a spline will depend critically on the choice of the knots $\tau _ {k}$. When $X$ is bounded with an approximately uniform distribution it is common to space the knots evenly so all segments have the same length. When the distribution of $X$ is not uniform an alternative is to set the knots at the quantiles $j /(N+1)$ so that the probability mass is equalized across segments. A third alternative is to set the knots at the points where $m(x)$ has the greatest change in curvature (see Schumaker (2007), Chapter 7). In all cases the set of knots $\tau _ {j}$ can change with $K$. Therefore a spline is a special case of an approximation of the form

$$
    m _ {K}(x)=\beta _ {1} \tau _ {1 K}(x)+\beta _ {2} \tau _ {2 K}(x)+\cdots+\beta _ {K} \tau _ {K K}(x)
$$

where the **basis transformations** $\tau _ {j K}(x)$ depend on both $j$ and $K$. Many authors call such approximations a **sieve** rather than a series because the basis transformations change with $K$. This distinction is not critical to our treatment so for simplicity we refer to splines as series regression models.

**Referenced equations:**

$$
    Y=X _ {K}^{\prime} \beta _ {K}+e _ {K} \qquad (20.2)
$$

**Note (printed slip).** The display for a linear spline with two knots $\tau _ 1 \lt \tau _ 2$ prints $\beta _ 2 (x - \tau _ 1) \mathbb{1}\lbrace x \geq \tau _ 2\rbrace$ in the first truncated linear term; read $\beta _ 2 (x - \tau _ 1) \mathbb{1}\lbrace x \geq \tau _ 1\rbrace$.

**Note (addendum).** Mathematical completion: On $[a, b]$ with strictly ordered interior knots $a \lt \tau _ {1} \lt \cdots \lt \tau _ {N} \lt b$, the space $𝒮 _ {p}(\tau _ {1}, \dots, \tau _ {N})$ of functions $g : [a, b] \to ℝ$ that are $\text{degree-}\le p$ polynomials on each subinterval $[\tau _ {m-1}, \tau _ {m}]$ ($\tau _ {0} := a$, $\tau _ {N+1} := b$) and belong to $C^{p-1}([a, b])$ (for $p \ge 1$) has vector-space dimension $K = p + 1 + N$ and is spanned by the truncated-power basis $(1, x, \dots, x^{p}, (x - \tau _ {1}) _ {+}^{p}, \dots, (x - \tau _ {N}) _ {+}^{p})^{\prime}$ where $(u) _ {+}^{p} := u^{p}\mathbb{1}\lbrace u \ge 0\rbrace$ (for $p = 0$, interpret $0^{0} := 1$ so $(u) _ {+}^{0} = \mathbb{1}\lbrace u \ge 0\rbrace$): indeed, $(x - \tau _ {m}) _ {+}^{p} \in C^{p-1}(ℝ)$ has $p$-th derivative jump $p!$ across $\tau _ {m}$, and linear independence follows inductively from $\tau _ {1} \lt \cdots \lt \tau _ {N}$. By `Definition (20.2 basis transformations and linear series expansion)`, an invertible linear change of basis maps the truncated-power basis to the normalized Curry-Schoenberg B-spline basis $(B _ {1,p+1}(x), \dots, B _ {K,p+1}(x))^{\prime}$ (Li and Racine (2007, Section 15.1); Schumaker (2007, Theorem 4.9)), which satisfies $B _ {j,p+1}(x) \ge 0$, $\sum _ {j=1}^{K} B _ {j,p+1}(x) = 1$ on $[a, b]$, and compact support on at most $p + 1$ adjacent knot intervals, yielding banded well-conditioned Gram matrices without changing $\widehat{m} _ {K}(x)$.

**Note.** Defines $p^{\text{th}}$-order regression splines with $N$ knots $\tau _ 1 \lt \cdots \lt \tau _ N$ in the truncated power basis ($K = N + p + 1$ coefficients), knot placement rules (uniform, quantile, curvature-based), and sieve expansions whose basis transformations $\tau _ {j K}(x)$ vary with $K$. Section 20.5 Splines. Source passage: Ch_20/Ch_20.md, lines 172-225; manuscript p. 711-712.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Schumaker, Larry L. (2007): *Spline Functions: Basic Theory*, Third Edition, Cambridge University Press. · [DOI 10.1017/cbo9780511618994](https://doi.org/10.1017/cbo9780511618994)

---

### Definition (20.7 series weight functions and kernel representation)

**Depends on:** Definition (20.1 series least squares estimator)

**Statement.**
To see this, observe that we can write the estimator as

$$
    \begin{aligned}
    \hat{m} _ {K}(x) & =X _ {K}(x)^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(𝑿 _ {K}^{\prime} 𝒀\right) \cr
    & =\frac{1}{n} \sum _ {i=1}^{n} X _ {K}(x)^{\prime} \widehat{𝑸} _ {K}^{-1} X _ {K}\left(X _ {i}\right) Y _ {i} \cr
    & =\frac{1}{n} \sum _ {i=1}^{n} \widehat{w} _ {K}\left(x, X _ {i}\right) Y _ {i}
    \end{aligned}
$$

where $\widehat{𝑸} _ {K}=n^{-1} 𝑿 _ {K}^{\prime} 𝑿 _ {K}$ and $\widehat{w} _ {K}(x, u)=x _ {K}(x)^{\prime} \widehat{𝑸} _ {K}^{-1} x _ {K}(u)$. Thus $\widehat{m} _ {K}(x)$ is a weighted average of $Y _ {i}$ using the weights $\widehat{w} _ {K}\left(x, X _ {i}\right)$. The weight function $\widehat{w} _ {K}\left(x, X _ {i}\right)$ appears to be maximized at $X _ {i}=x$, so $\widehat{m}(x)$ puts more weight on observations for which $X _ {i}$ is close to $x$, similarly to kernel regression.

To see this more precisely, observe that because $\widehat{𝑸} _ {K}$ will be close in large samples to $𝑸 _ {K}=𝔼\left[X _ {K} X _ {K}^{\prime}\right]$, $\widehat{w} _ {K}(x, u)$ will be close to the deterministic weight function

$$
    w _ {K}(x, u)=X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}(u) .
$$

**Note (printed slip).** The inline definition of the sample weight function prints lowercase $x _ K$ in $\widehat{w} _ K(x, u) = x _ K(x)^{\prime} \widehat{𝑸} _ K^{-1} x _ K(u)$; read $X _ K(x)^{\prime} \widehat{𝑸} _ K^{-1} X _ K(u)$, matching the display above it and the population weight function $w _ K(x, u)$.

**Note (addendum).** Mathematical completion: Assuming $𝑸 _ {K} \gt 0$, the population reproducing kernel $w _ {K}(x, u) = X _ {K}(x)^{\prime}𝑸 _ {K}^{-1}X _ {K}(u)$ on $𝒳 \times 𝒳$ is symmetric ($w _ {K}(x, u) = w _ {K}(u, x){}$), positive semidefinite ($\sum _ {j,\ell=1}^{m} c _ {j}c _ {\ell}w _ {K}(x _ {j}, x _ {\ell}) = \Vert\sum _ {j=1}^{m} c _ {j}𝑸 _ {K}^{-1/2}X _ {K}(x _ {j})\Vert _ {2}^{2} \ge 0$), invariant to nonsingular basis changes $Z _ {K} = 𝑨X _ {K}$, and satisfies the reproducing property $𝔼[w _ {K}(x, X)g(X)] = g(x)$ for every $g \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ (in particular $𝔼[w _ {K}(x, X)] = 1$ and $𝔼[w _ {K}(x, X)(X - x)^{j}] = 0$ for $1 \le j \le p$ whenever $1, X, \dots, X^{p} \in \mathop{\mathrm{span}}\nolimits(X _ {K})$, making $w _ {K}$ an automatic boundary-adapting higher-order kernel of order $p$ that necessarily takes negative values for $p \ge 2$; cf. Tsybakov (2009, Proposition 1.3)) as well as $𝔼[w _ {K}(x, X)^{2}] = w _ {K}(x, x) = \zeta _ {K}(x)^{2}$. Analogously, on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K\rbrace$, $\widehat{w} _ {K}(x, u) = X _ {K}(x)^{\prime}\widehat{𝑸} _ {K}^{-1}X _ {K}(u)$ reproduces every $g \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ under the empirical measure $P _ {n}$, so $n^{-1}\sum _ {i=1}^{n}\widehat{w} _ {K}(x, X _ {i}) = 1$ whenever $1 \in \mathop{\mathrm{span}}\nolimits(X _ {K})$.

**Note.** Expresses the series estimator as a sample weighted average $n^{-1} \sum _ {i=1}^n \widehat{w} _ K(x, X _ i) Y _ i$ and defines the sample design matrix $\widehat{𝑸} _ K = n^{-1} 𝑿 _ K^{\prime} 𝑿 _ K$, the population design matrix $𝑸 _ K = 𝔼[X _ K X _ K^{\prime}]$, the sample weight function $\widehat{w} _ K(x, u)$, and its deterministic counterpart $w _ K(x, u) = X _ K(x)^{\prime} 𝑸 _ K^{-1} X _ K(u)$. Section 20.7 The Global/Local Nature of Series Regression. Source passage: Ch_20/Ch_20.md, lines 254-264, 269-273; manuscript p. 714.

**Note (references).** (1) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

---

### Result (20.8 Stone-Weierstrass Theorem)

**Depends on:** Definition (20.2 polynomial regression model)

**Regime.** deterministic; m(x) continuous on compact set S, polynomial basis X_K(x)

**Delivers.** uniform polynomial approximation on S to arbitrary accuracy epsilon > 0 for sufficiently large K

**Statement.**
An elegant and famous theorem is the **Stone-Weierstrass Theorem** (Weierstrass, 1885, Stone, 1948) which states that any continuous function can be uniformly well approximated by a polynomial of sufficiently high order. Specifically, the theorem states that if $m(x)$ is continuous on a compact set $S$ then for any ${\epsilon\gt0}$ there is some $K$ sufficiently large such that

$$
    \inf _ {\beta} \sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta\right\vert \leq \epsilon . \qquad (20.7)
$$

Thus the true unknown $m(x)$ can be arbitrarily well approximated by selecting a suitable polynomial.

**Proof.** Not proved in source. Stated with attribution to Weierstrass (1885) and Stone (1948).

**Note (addendum).** Mathematical completion (omitted proof of Weierstrass approximation): The statement implicitly requires $S \subset ℝ$ to be compact (closed and bounded) and $X _ {K}(x) = (1, x, \dots, x^{K-1})^{\prime}$ to be the univariate polynomial basis (for compact $S \subset ℝ^{d}$ with $d \ge 2$, univariate powers of one coordinate fail to separate points, so one must replace $X _ {K}$ by the multivariate polynomial algebra of `Definition (20.24 multivariate tensor-product series model)` as in Stone (1948)); compactness of $S$ is indispensable because $m(x) = e^{x}$ on non-compact $S = ℝ$ satisfies $\sup _ {x \in ℝ}\vert e^{x} - X _ {K}(x)^{\prime}\beta\vert = +\infty$ for every $K \ge 1$ and $\beta \in ℝ^{K}$. To prove the result on nonempty compact $S \subset ℝ$, if $S = \lbrace x _ {0}\rbrace$ is a singleton take $K = 1$ and $\beta _ {0} = m(x _ {0})$; otherwise let $a := \min S \lt b := \max S$, extend $m \in C(S)$ to $\bar{m} \in C([a, b])$ via the Tietze Extension Theorem (Bass (2024, Theorem 20.35)), and rescale to $g(u) := \bar{m}(a + u(b - a)) \in C([0, 1])$. By compactness of $[0, 1]$, $\vert g(u)\vert \le M \lt \infty$ and $g$ is uniformly continuous: given ${\epsilon \gt 0}$, choose ${\delta \gt 0}$ such that $\vert u - v\vert \lt \delta \implies \vert g(u) - g(v)\vert \le \epsilon/2$. For degree $p = K - 1 \ge 1$, form the Bernstein polynomial $B _ {p}(u) := \sum _ {j=0}^{p} g(j/p)\binom{p}{j}u^{j}(1 - u)^{p-j} = 𝔼[g(S _ {p}/p)]$ where $S _ {p} \sim \mathop{\mathrm{Binomial}}\nolimits(p, u)$ has $𝔼[S _ {p}/p] = u$ and $\mathop{\mathrm{var}}\nolimits(S _ {p}/p) = u(1 - u)/p \le 1/(4p)$. Splitting on $\lbrace\vert S _ {p}/p - u\vert \lt \delta\rbrace$ and using Chebyshev's inequality (`hansen_2022_probabilitystatistics :: Theorem 7.1`) gives $\vert B _ {p}(u) - g(u)\vert \le 𝔼\vert g(S _ {p}/p) - g(u)\vert \le \epsilon/2 + 2Mℙ[\vert S _ {p}/p - u\vert \ge \delta] \le \epsilon/2 + 2M\delta^{-2}/(4p) \le \epsilon$ uniformly in $u \in [0, 1]$ for all $p \ge M/(\epsilon\delta^{2})$; setting $P _ {K}(x) := B _ {K-1}(\frac{x - a}{b - a}) = X _ {K}(x)^{\prime}\beta$ yields $\sup _ {x \in S}\vert m(x) - X _ {K}(x)^{\prime}\beta\vert \le \sup _ {u \in [0, 1]}\vert g(u) - B _ {K-1}(u)\vert \le \epsilon$ (Weierstrass (1885); Lorentz (1986, Theorem 1.1.1)).

**Note.** Section 20.8 Stone-Weierstrass and Jackson Approximation Theory. Source passage: Ch_20/Ch_20.md, lines 284-290; manuscript p. 715.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Lorentz, George G. (1986): *Approximation of Functions*, Second Edition, Chelsea. · [ISBN 0-8284-0322-8](https://openlibrary.org/books/OL2558418M/Approximation_of_functions) (4) Stone, Marshall H. (1948): “The generalized Weierstrass approximation theorem,” *Mathematics Magazine*, 21, 167-184. · [DOI 10.2307/3029750](https://doi.org/10.2307/3029750) (5) Weierstrass, Karl (1885): “Über die analytische Darstellbarkeit sogenannter willkürlicher Functionen einer reellen Veränderlichen,” *Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften zu Berlin*.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesProjections.lean#L16-L38)

---

### Definition (20.8 best uniform approximation error)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
Define the $\beta$ which minimizes the left-side of (20.7) as

$$
    \beta _ {K}^{\ast}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} \sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta\right\vert, \qquad (20.8)
$$

define the approximation error

$$
    r _ {K}^{\ast}(x)=m(x)-X _ {K}(x)^{\prime} \beta _ {K}^{\ast}, \qquad (20.9)
$$

and define the minimized value of (20.7)

$$
    \delta _ {K}^{\ast} \stackrel{\text { def }}{=} \inf _ {\beta} \sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta\right\vert=\sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta _ {K}^{\ast}\right\vert=\sup _ {x \in S}\left\vert r _ {K}^{\ast}(x)\right\vert . \qquad (20.10)
$$

**Referenced equations:**

$$
    \inf _ {\beta} \sup _ {x \in S}\left\vert m(x)-X _ {K}(x)^{\prime} \beta\right\vert \leq \epsilon . \qquad (20.7)
$$

**Note (addendum).** Mathematical completion: Assume $S$ is nonempty and compact and both $m$ and the components of $X _ {K}$ belong to the Banach space $(C(S), \Vert\cdot\Vert _ {\infty})$ where $\Vert g\Vert _ {\infty} := \sup _ {x \in S}\vert g(x)\vert$. Because the finite-dimensional linear subspace $𝒱 _ {K} := \lbrace X _ {K}(\cdot)^{\prime}\beta : \beta \in ℝ^{K}\rbrace \subset C(S)$ is closed and every closed ball in $𝒱 _ {K}$ is compact, the distance $\delta _ {K}^{\ast} = \inf _ {g \in 𝒱 _ {K}}\Vert m - g\Vert _ {\infty}$ is finite and actually attained at a minimax-optimal function $g _ {K}^{\ast} = X _ {K}^{\prime}\beta _ {K}^{\infty} \in 𝒱 _ {K}$ ($\delta _ {K}^{\ast} = \min _ {\beta \in ℝ^{K}}\sup _ {x \in S}\vert m(x) - X _ {K}(x)^{\prime}\beta\vert$, uniquely so whenever $𝒱 _ {K}$ satisfies the Haar Chebyshev-alternation condition on $[a, b]$ as polynomials and fixed-knot splines do; Lorentz (1986, Section 2.2)), and $\delta _ {K}^{\ast}$ is invariant under nonsingular basis transformations $Z _ {K} = 𝑨X _ {K}$. Whenever $𝒱 _ {K} \subset 𝒱 _ {K+1}$ is nested (as for polynomials, though not necessarily for redistributed uniform-knot splines unless knots are dyadically refined), $\delta _ {K+1}^{\ast} \le \delta _ {K}^{\ast}$ is non-increasing in $K$.

**Note.** Defines the best uniform approximation coefficient $\beta _ K^\ast$ in (20.8), the uniform approximation error function $r _ K^\ast(x)$ in (20.9), and the worst-case sup-norm approximation error $\delta _ K^\ast$ on $S$ in (20.10). Section 20.8 Stone-Weierstrass and Jackson Approximation Theory. Source passage: Ch_20/Ch_20.md, lines 293-309; manuscript p. 715.

**Note (references).** (1) Lorentz, George G. (1986): *Approximation of Functions*, Second Edition, Chelsea. · [ISBN 0-8284-0322-8](https://openlibrary.org/books/OL2558418M/Approximation_of_functions)

---

[Next part](part_02.md)
