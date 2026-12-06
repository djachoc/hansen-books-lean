[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.11 integrated squared error)

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition (20.1 series least squares estimator)

**Statement.**
For series regression it turns out to be simplest to describe convergence with respect to **integrated squared error (ISE)**. We define the latter as

$$
    \mathop{\mathrm{ISE}}\nolimits(K)=\int\left(\hat{m} _ {K}(x)-m(x)\right)^{2} d F(x) \qquad (20.22)
$$

where $F$ is the marginal distribution of $X$. $\mathop{\mathrm{ISE}}\nolimits(K)$ is the average squared distance between $\widehat{m} _ {K}(x)$ and $m(x)$, weighted by the marginal distribution of $X$. The ISE is random, depends on both sample size $n$ and model complexity $K$, and its distribution is determined by the joint distribution of $(Y, X)$.

**Note (addendum).** Mathematical completion: In $\mathop{\mathrm{ISE}}\nolimits = \int (\widehat{m} _ {K}(x) - m(x))^{2}\thinspace dF(x)$, the integral is taken over $x$ with respect to the marginal regressor law $F = P _ {X}$ while holding the sample-dependent function $\widehat{m} _ {K}(\cdot)$ fixed, so $\mathop{\mathrm{ISE}}\nolimits = 𝔼 _ {X^{\ast}}[(\widehat{m} _ {K}(X^{\ast}) - m(X^{\ast}))^{2} \mid (Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n})]$ for an independent test draw $X^{\ast} \sim P _ {X}$ is a non-negative random variable (distinct from the deterministic integrated mean squared error $\mathop{\mathrm{IMSE}}\nolimits = 𝔼[\mathop{\mathrm{ISE}}\nolimits]$). Expanding $\widehat{m} _ {K}(x) - m(x) = X _ {K}(x)^{\prime}(\widehat{\beta} _ {K} - \beta _ {K}) - r _ {K}(x)$ and using population projection orthogonality $\int X _ {K}(x)r _ {K}(x)\thinspace dF(x) = 𝔼[X _ {K}r _ {K}(X)] = 0$ (`Definition (20.1 linear series regression model and projection approximation)`) immediately yields the exact sample-wise Pythagorean identity (20.23), $\mathop{\mathrm{ISE}}\nolimits = \delta _ {K}^{2} + (\widehat{\beta} _ {K} - \beta _ {K})^{\prime}𝑸 _ {K}(\widehat{\beta} _ {K} - \beta _ {K})$, for every realization of $\widehat{\beta} _ {K} \in ℝ^{K}$.

**Note.** Defines the random integrated squared error $\mathop{\mathrm{ISE}}\nolimits(K) = \int (\widehat{m} _ K(x) - m(x))^2 d F(x)$ weighted by the marginal distribution $F$ of $X$. Section 20.11 Consistent Estimation. Source passage: Ch_20/Ch_20.md, lines 474-480; manuscript p. 720.
