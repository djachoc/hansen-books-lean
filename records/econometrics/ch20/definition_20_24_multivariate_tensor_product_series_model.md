[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.24 multivariate tensor-product series model)

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition (20.2 basis transformations and linear series expansion)

**Statement.**
Suppose $X \in ℝ^{d}$ is vector-valued and continuously distributed. A multivariate series approximation can be obtained as follows. Construct a set of basis transformations for each variable separately. Take their tensor cross-products. Use these as regressors. For example, a $p^{\text {th }}$-order polynomial is

$$
    m _ {K}(x)=\beta _ {0}+\sum _ {j _ {1}=1}^{p} \cdots \sum _ {j _ {d}=1}^{p} x _ {1}^{j _ {1}} \cdots x _ {d}^{j _ {d}} \beta _ {j _ {1}, \ldots, j _ {d} K} .
$$

This includes all powers and cross-products. The coefficient vector has dimension $K=1+p^{d}$.

**Note (addendum).** The displayed multivariate polynomial writes $m _ K(x) = \beta _ 0 + \sum _ {j _ 1=1}^{p} \cdots \sum _ {j _ d=1}^{p} x _ 1^{j _ 1} \cdots x _ d^{j _ d} \beta _ {j _ 1, \ldots, j _ d K}$ and states that the coefficient vector has dimension $K = 1 + p^d$. Starting every summation index $j _ \ell$ at ${1}$ omits all univariate powers and lower-order cross-products in which one or more exponents equal ${0}$, whereas a tensor-product polynomial basis containing all powers and cross-products up to degree $p$ in each coordinate runs over $j _ \ell \in \lbrace0, \ldots, p\rbrace$ and has $(1 + p)^d$ coefficients.

**Note (addendum).** Mathematical completion: For $x = (x _ {1}, \dots, x _ {d})^{\prime} \in S = \prod _ {\ell=1}^{d}[a _ {\ell}, b _ {\ell}] \subset ℝ^{d}$ and univariate bases $Z _ {\ell,k _ {\ell}}(x _ {\ell})$ of dimensions $k _ {1}, \dots, k _ {d}$ (for $\text{degree-}p$ coordinate polynomials, $k _ {\ell} = p + 1$ and the full Kronecker tensor-product basis $Z _ {K}(x) = Z _ {1,k _ {1}}(x _ {1}) \otimes \cdots \otimes Z _ {d,k _ {d}}(x _ {d})$ has total dimension $K = \prod _ {\ell=1}^{d}k _ {\ell} = (1 + p)^{d}$; alternatively, the $\text{total-degree-}p$ polynomial space $\lbrace\prod _ {\ell=1}^{d}x _ {\ell}^{j _ {\ell}} : \sum _ {\ell=1}^{d}j _ {\ell} \le p\rbrace$ has dimension $\binom{p + d}{d}$), if $m$ lies in the $d$-variate Hölder ball $\Lambda^{s}(S)$ ($s \gt 0$) and $k _ {1} \asymp \cdots \asymp k _ {d} \asymp K^{1/d}$, multivariate Jackson / tensor B-spline theory (Lorentz (1966); Schumaker (2007, Theorem 12.7); Newey (1997, Section 2)) yields $\delta _ {K}^{\ast} = O(k _ {1}^{-s}) = O(K^{-s/d})$—the curse of dimensionality, reducing the effective approximation exponent from $s$ to $\alpha = s/d$. Meanwhile, if $f(x) \ge \underline{f} \gt 0$ on $S$, Kronecker factorization of the Lebesgue Gram matrix $𝑮 _ {K} = \bigotimes _ {\ell=1}^{d}𝑮 _ {\ell,k _ {\ell}}$ gives $\zeta _ {K}^{2} \le \underline{f}^{-1}\prod _ {\ell=1}^{d}\sup _ {x _ {\ell}}Z _ {\ell,k _ {\ell}}(x _ {\ell})^{\prime}𝑮 _ {\ell,k _ {\ell}}^{-1}Z _ {\ell,k _ {\ell}}(x _ {\ell})$, so $\zeta _ {K} = O(\prod _ {\ell=1}^{d}k _ {\ell}) = O(K)$ for tensor polynomials and $\zeta _ {K} = O(\prod _ {\ell=1}^{d}k _ {\ell}^{1/2}) = O(K^{1/2})$ for quasi-uniform tensor B-splines independently of $d$.

**Note.** Section 20.24 Multiple Regressors. Source passage: Ch_20/Ch_20.md, lines 811-817; manuscript p. 730.

**Note (references).** (1) Lorentz, George G. (1966): *Approximation of Functions*, Holt, Rinehart and Winston. · No DOI, ISBN or JSTOR identifier found. (2) Newey, Whitney K. (1997): “Convergence rates and asymptotic normality for series estimators,” *Journal of Econometrics*, 79, 147-168. · [DOI 10.1016/s0304-4076(97)00011-0](https://doi.org/10.1016/s0304-4076%2897%2900011-0) (3) Schumaker, Larry L. (2007): *Spline Functions: Basic Theory*, Third Edition, Cambridge University Press. · [DOI 10.1017/cbo9780511618994](https://doi.org/10.1017/cbo9780511618994)
