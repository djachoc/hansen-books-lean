[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.25 additively separable series model)

**Depends on:** Definition (20.1 linear series regression model and projection approximation), Definition (20.24 multivariate tensor-product series model)

**Statement.**
As discussed in the previous section, when $X \in ℝ^{d}$ a full series expansion requires a large number of coefficients, which means that estimation precision will be low unless the sample size is quite large. A common simplification is to treat the regression function $m(x)$ as additively separable in the individual regressors. This means that

$$
    m(x)=m _ {1}\left(x _ {1}\right)+m _ {2}\left(x _ {2}\right)+\cdots+m _ {d}\left(x _ {d}\right) .
$$

We then apply series expansions (polynomials or splines) separately for each component $m _ {j}\left(x _ {j}\right)$. Essentially, this is the same as the expansions discussed in the previous section but omitting the interaction terms.

The advantage of additive separability is the reduction in dimensionality. While an unconstrained $p^{\text {th }}$ order polynomial has $1+p^{d}$ coefficients, an additively separable polynomial model has only ${1}+d p$ coefficients. This is a major reduction.

**Note (printed slip).** The dimensionality comparison prints $1 + p^d$ coefficients for an unconstrained $p^{\text{th}}$ order $d$-variate tensor-product polynomial; read $(1 + p)^d$ (including all univariate powers and lower-order interactions), compared against ${1} + d p$ under additive separability.

**Note (addendum).** Mathematical completion: In $m(x) = m _ {1}(x _ {1}) + \cdots + m _ {d}(x _ {d})$, the component functions $(m _ {1}, \dots, m _ {d})$ are identified from $m$ only up to $d - 1$ free additive shifts $(m _ {1} + c _ {1}, \dots, m _ {d} + c _ {d})$ with $\sum _ {\ell=1}^{d}c _ {\ell} = 0$ (resolved in population by centering $𝔼[m _ {\ell}(X _ {\ell})] = 0$ for $\ell = 1, \dots, d$ plus overall intercept $\mu _ {0} = 𝔼[Y]$, or anchoring $m _ {\ell}(x _ {\ell,0}) = 0$). Likewise, to attain dimension $K = 1 + d p$ (or $1 + \sum _ {\ell=1}^{d}(k _ {\ell} - 1)$ for splines) with nonsingular $𝑸 _ {K} \gt 0$, each coordinate sub-basis $\widetilde{Z} _ {\ell}(x _ {\ell})$ ($\ell = 1, \dots, d$) MUST drop its constant term so a single shared intercept ${1}$ appears in $X _ {K}(x) = (1, \widetilde{Z} _ {1}(x _ {1})^{\prime}, \dots, \widetilde{Z} _ {d}(x _ {d})^{\prime})^{\prime}$ (and the joint support of $X$ must not lie on an additive manifold $\sum _ {\ell=1}^{d}g _ {\ell}(X _ {\ell}) = c$ a.s.). When each $m _ {\ell} \in \Lambda^{s}([a _ {\ell}, b _ {\ell}])$ and the joint density satisfies $0 \lt \underline{f} \le f(x) \le \bar{f} \lt \infty$ on $\prod _ {\ell=1}^{d}[a _ {\ell}, b _ {\ell}]$ (ensuring $\lambda _ {\min}(𝑸 _ {K})$ stays bounded away from ${0}$ in $L^{2}$-orthonormalized coordinate bases), $\delta _ {K}^{\ast} \le \sum _ {\ell=1}^{d}\delta _ {k _ {\ell}}^{\ast}(m _ {\ell}) = O(p^{-s}) = O((K/d)^{-s})$ and choosing $p \asymp n^{1/(2s + 1)}$ achieves the univariate dimension-free optimal rate $\mathop{\mathrm{ISE}}\nolimits = O _ {p}(n^{-2s/(2s + 1)})$ (Stone (1985, Theorem 1)).

**Note.** Defines the additively separable nonparametric model $m(x) = m _ 1(x _ 1) + \cdots + m _ d(x _ d)$ and componentwise series expansion without interaction terms. Section 20.25 Additively Separable Models. Source passage: Ch_20/Ch_20.md, lines 823-831; manuscript p. 730.

**Note (references).** (1) Stone, Charles J. (1985): “Additive regression and other nonparametric models,” *The Annals of Statistics*, 13, 689-705. · [DOI 10.1214/aos/1176349548](https://doi.org/10.1214/aos/1176349548)
