[Econometrics: records](../README.md) / [`ch20`](../ch20.md) / part 6 of 6

### Definition (20.23 panel fixed effects series estimator)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
The one-way error components nonparametric regression model is

$$
    Y _ {i t}=m\left(X _ {i t}\right)+u _ {i}+\varepsilon _ {i t}
$$

for $i=1, \ldots, N$ and $t=1, \ldots, T$. It is standard to treat the individual effect $u _ {i}$ as a fixed effect. This model can be interpreted as a special case of the partially linear model from the previous section though the dimension of $u _ {i}$ is increasing with $N$.

A series estimator approximates the function $m(x)$ with $m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K}$ as in (20.4). This leads to the series regression model $Y _ {i t}=X _ {K i t}^{\prime} \beta _ {K}+u _ {i}+\varepsilon _ {K i t}$ where $X _ {K i t}=X _ {K}\left(X _ {i t}\right)$.

The fixed effects estimator is the same as in linear panel data regression. First, the within transformation is applied to $Y _ {i t}$ and to the elements of the basis transformations $X _ {K i t}$. These are $\dot{Y} _ {i t}=Y _ {i t}-\bar{Y} _ {i}$
and $\dot{X} _ {K i t}=X _ {K i t}-\bar{X} _ {K i t}$. The transformed regression equation is $\dot{Y} _ {i t}=\dot{X} _ {K i t}^{\prime} \beta _ {K}+\dot{\varepsilon} _ {K i t}$. What is important about the within transformation for the regressors is that it is applied to the transformed variables $\dot{X} _ {K i t}$ not the original regressor $X _ {i t}$. For example, in a polynomial regression the within transformation is applied to the powers $X _ {i t}^{j}$. It is inappropriate to apply the within transformation to $X _ {i t}$ and then construct the basis transformations.

The coefficient is estimated by least squares on the within transformed variables

$$
    \widehat{\beta} _ {K}=\left(\sum _ {i=1}^{n} \mkern0mu \sum _ {t=1}^{T} \dot{X} _ {K i t} \dot{X} _ {K i t}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \sum _ {t=1}^{T} \dot{X} _ {K i t} \dot{Y} _ {i t}\right) .
$$

**Referenced equations:**

$$
    m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K} . \qquad (20.4)
$$

**Note (printed slip).** The within-transformation formula for the series regressors prints $\dot{X} _ {K i t} = X _ {K i t} - \bar{X} _ {K i t}$; read $\dot{X} _ {K i t} = X _ {K i t} - \bar{X} _ {K i}$ where $\bar{X} _ {K i} = T^{-1} \sum _ {t=1}^{T} X _ {K i t}$ is the individual time-mean.

**Note (printed slip).** The within least-squares display indexes the cross-sectional sum as $\sum _ {i=1}^{n}$ whereas the model specifies $i = 1, \ldots, N$; read the upper limit as $N$.

**Note (addendum).** Mathematical completion: Because the within transformation $\dot{X} _ {Kit} = X _ {Kit} - \bar{X} _ {Ki}$ ($\bar{X} _ {Ki} = T^{-1}\sum _ {s=1}^{T}X _ {Kis}$) annihilates any time-invariant function, $X _ {K}(x)$ MUST omit a constant intercept (so for a $\text{degree-}p$ polynomial $X _ {K}(x) = (x, x^{2}, \dots, x^{p})^{\prime}$ has $K = p$, and $m(x)$ is identified only up to an additive constant, e.g., normalized by $m(x _ {0}) = 0$, while differences $m(x _ {2}) - m(x _ {1})$ and derivatives $m^{\prime}(x)$ are point-identified). Crucially, consistency as $N \to \infty$ with fixed $T \ge 2$ requires **strict exogeneity** $𝔼[\varepsilon _ {it} \mid X _ {i1}, \dots, X _ {iT}, u _ {i}] = 0$ rather than contemporaneous exogeneity $𝔼[\varepsilon _ {it} \mid X _ {it}, u _ {i}] = 0$ (since $\dot{X} _ {Kit}$ depends on all $t = 1, \dots, T$, contemporaneous exogeneity alone fails if $X _ {i s}$ responds to past shocks $\varepsilon _ {it}$, inducing $\text{fixed-}T$ Nickell bias), together with within-individual regressor variation $𝔼[\sum _ {t=1}^{T}\dot{X} _ {Kit}\dot{X} _ {Kit}^{\prime}] \gt 0$ (which requires support points with $X _ {it} \ne X _ {is}$ for some $t \ne s$) and series rate $\frac{\zeta _ {K}^{2}\log K}{N} \to 0$ as $N \to \infty$, with inference clustered at the individual level $i = 1, \dots, N$ (`Definition (20.19 clustered series regression and CR1 CR3 variance estimators)`).

**Note.** Defines the one-way fixed-effects nonparametric panel model $Y _ {i t} = m(X _ {i t}) + u _ i + \varepsilon _ {i t}$ and the within series OLS estimator obtained by demeaning each basis transformation $X _ {K i t} = X _ K(X _ {i t})$ across $t$ before least squares. Section 20.23 Panel Fixed Effects. Source passage: Ch_20/Ch_20.md, lines 786-803; manuscript p. 729-730.

---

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

---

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

---

### Definition (20.26 NPIV model and series 2SLS estimator)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
The basic **nonparametric instrumental variables (NPIV)** model takes the form

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    𝔼[e \mid Z] & =0
    \end{aligned}
    \qquad (20.34)
$$

where $Y, X$, and $Z$ are real valued. Here, $Z$ is an instrumental variable and $X$ an endogenous regressor.

In recent years there have been many papers in the econometrics literature examining the NPIV model, exploring identification, estimation, and inference. Many of these papers are mathematically advanced. Two important and accessible contributions are Newey and Powell (2003) and Horowitz (2011). Here we describe some of the primary results.

A series estimator approximates the function $m(x)$ with $m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K}$ as in (20.4). This leads to the series structural equation

$$
    Y=X _ {K}^{\prime} \beta _ {K}+e _ {K} \qquad (20.35)
$$

where $X _ {K}=X _ {K}(X)$. For example, if a polynomial basis is used then $X _ {K}=\left(1, X, \ldots, X^{K-1}\right)$.

Since $X$ is endogenous so is the entire vector $X _ {K}$. Thus we need at least $K$ instrumental varibles. It is useful to consider the reduced form equation for $X$. A nonparametric specification is

$$
    \begin{aligned}
    X & =g(Z)+u \cr
    𝔼[u \mid Z] & =0 .
    \end{aligned}
$$

We can appropriate $g(z)$ by the series expansion

$$
    g(z) \simeq g _ {L}(z)=Z _ {L}(z)^{\prime} \gamma _ {L}
$$

where $Z _ {L}(z)$ is an $L \times 1$ vector of basis transformations and $\gamma _ {L}$ is an $L \times 1$ coefficient vector. For example, if a polynomial basis is used then $Z _ {L}(z)=\left(1, z, \ldots, z^{L-1}\right)$. Most of the literature for simplicity focuses on the case $L=K$, but this is not essential to the method.

If $L \geq K$ we can then use $Z _ {L}=Z _ {L}(Z)$ as instruments for $X _ {K}$. The 2SLS estimator $\widehat{\beta} _ {K, L}$ of $\beta _ {K}$ is

$$
    \widehat{\beta} _ {K, L}=\left(𝑿 _ {K}^{\prime} 𝒁 _ {L}\left(𝒁 _ {L}^{\prime} 𝒁 _ {L}\right)^{-1} 𝒁 _ {L}^{\prime} 𝑿 _ {K}\right)^{-1}\left(𝑿 _ {K}^{\prime} 𝒁 _ {L}\left(𝒁 _ {L}^{\prime} 𝒁 _ {L}\right)^{-1} 𝒁 _ {L}^{\prime} 𝒀\right) .
$$

The estimator of $m(x)$ is $\widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K, L}$. If $L\gt K$ the linear GMM estimator can be similarly defined.

One way to think about the choice of instruments is to realize that we are actually estimating reduced form equations for each element of $X _ {K}$. The reduced form system is

$$
    \begin{aligned}
    X _ {K} & =\Gamma _ {K}^{\prime} Z _ {L}+u _ {K} \cr
    \Gamma _ {K} & =𝔼\left[Z _ {L} Z _ {L}^{\prime}\right]^{-1} 𝔼\left[Z _ {L} X _ {K}^{\prime}\right] .
    \end{aligned}
$$

**Referenced equations:**

$$
    m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K} . \qquad (20.4)
$$

**Note (addendum).** Mathematical completion: Unlike exogenous series OLS where $\beta _ {K}$ minimizes $𝔼[(Y - X _ {K}^{\prime}b)^{2}]$, in the NPIV approximating equation (20.35) $Y = X _ {K}^{\prime}\beta _ {K} + e _ {K}$ there are two distinct $\text{finite-}K$ pseudo-true objects when $m \notin \mathop{\mathrm{span}}\nolimits(X _ {K})$: if one sets $m _ {K}(x) = X _ {K}(x)^{\prime}\beta _ {K}^{\text{proj}}$ for any fixed approximation $\beta _ {K}^{\text{proj}}$, then $e _ {K} = r _ {K}(X) + e$ has $𝔼[Z _ {L}e _ {K}] = 𝔼[Z _ {L}r _ {K}(X)] \ne 0$ in general; conversely, the population limit targeted by the series 2SLS estimator $\widehat{\beta} _ {K}$ ($L \ge K$) is the 2SLS pseudo-true vector $\beta _ {K}^{\text{2SLS}} := (\boldsymbol{\Gamma} _ {KL}^{\prime}𝑸 _ {ZL}^{-1}\boldsymbol{\Gamma} _ {KL})^{-1}\boldsymbol{\Gamma} _ {KL}^{\prime}𝑸 _ {ZL}^{-1}𝔼[Z _ {L}Y]$ where $𝑸 _ {ZL} := 𝔼[Z _ {L}Z _ {L}^{\prime}]$ and $\boldsymbol{\Gamma} _ {KL} := 𝔼[Z _ {L}X _ {K}^{\prime}]$ (note Hansen writes $\Gamma _ {K} = 𝔼[Z _ {L}Z _ {L}^{\prime}]^{-1}𝔼[Z _ {L}X _ {K}^{\prime}]$ as $L \times K$). Well-posedness of $\beta _ {K}^{\text{2SLS}}$ requires $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X _ {K}\Vert _ {2}^{2} \lt \infty$, $𝟎 \lt 𝑸 _ {ZL} \lt \infty$, the order condition $L \ge K$, and the $\text{finite-}K$ rank condition $\mathop{\mathrm{rank}}\nolimits(\boldsymbol{\Gamma} _ {KL}) = K$, while finite-sample existence of $\widehat{\beta} _ {K}$ requires $\mathop{\mathrm{rank}}\nolimits(𝒁 _ {L}) = L$ and $\mathop{\mathrm{rank}}\nolimits(𝒁 _ {L}^{\prime}𝑿 _ {K}) = K$ (Newey and Powell (2003); Darolles, Fan, Florens, and Renault (2011)).

**Note.** Defines the nonparametric instrumental variables (NPIV) structural model $Y = m(X) + e$ with $𝔼[e \mid Z] = 0$ in (20.34), the $K$-term structural series equation (20.35), the $L$-term instrument basis $Z _ L = Z _ L(Z)$ with $L \geq K$, the series 2SLS estimator $\widehat{\beta} _ {K, L}$ and $\widehat{m} _ K(x) = X _ K(x)^{\prime} \widehat{\beta} _ {K, L}$, and the population reduced-form projection system $X _ K = \Gamma _ K^{\prime} Z _ L + u _ K$. Section 20.26 Nonparametric Instrumental Variables Regression. Source passage: Ch_20/Ch_20.md, lines 839-893; manuscript p. 731.

**Note (references).** (1) Darolles, Serge, Yanqin Fan, Jean-Pierre Florens, and Eric Renault (2011): “Nonparametric instrumental regression,” *Econometrica*, 79, 1541-1565. · [DOI 10.3982/ecta6539](https://doi.org/10.3982/ecta6539) (2) Horowitz, Joel (2011): “Applied nonparametric instrumental variables estimation,” *Econometrica*, 79, 347-394. · [DOI 10.3982/ecta8662](https://doi.org/10.3982/ecta8662) (3) Newey, Whitney K. and James L. Powell (2003): “Instrumental variable estimation of nonparametric models,” *Econometrica*, 71, 1565-1578. · [DOI 10.1111/1468-0262.00459](https://doi.org/10.1111/1468-0262.00459)

---

### Definition (20.27 NPIV integral equation and ill-posed inverse problem)

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator)

**Statement.**
To understand how the function $m(x)$ is determined, apply the expectation operator $𝔼[\cdot \mid Z=z]$ to (20.34). We find

$$
    𝔼[Y \mid Z=z]=𝔼[m(X) \mid Z=z]
$$

with the remainder equal to zero because $𝔼[e \mid Z]=0$. We can write this equation as

$$
    \mu(z)=\int m(x) f(x \mid z) d x \qquad (20.37)
$$

where $\mu(z)=𝔼[Y \mid Z=z]$ is the CEF of $Y$ given $Z=z$ and $f(x \mid z)$ is the conditional density of $X$ given $Z$. These two functions are identified ${ }^{8}$ from the joint distribution of $(Y, X, Z)$. This means that the unknown function $m(x)$ is the solution to the **integral equation** (20.37). Conceptually, you can imagine estimating $\mu(z)$ and $f(x \mid z)$ using standard techniques and then finding the solution $m(x)$. In essence, this is how $m(x)$ is defined and is the nonparametric analog of the classical relationship between the structural and reduced forms.

Unfortunately the solution $m(x)$ may not be unique even in situations where a linear IV model is strongly identified. It is related to what is known as the **ill-posed inverse problem**. The latter means that the solution $m(x)$ is not necessarily a continuous function of $\mu(z)$. Identification requires restricting the class of allowable functions $f(x \mid z)$. This is analogous to the linear IV model where identification requires restrictions on the reduced form equations. Specifying and understanding the needed restrictions is more subtle than in the linear case.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    𝔼[e \mid Z] & =0
    \end{aligned}
    \qquad (20.34)
$$

**Note (addendum).** Mathematical completion: Formulated in $L^{2}$ Hilbert spaces without requiring a conditional Lebesgue density $f(x \mid z)$ (Darolles, Fan, Florens, and Renault (2011)), assume $𝔼[Y^{2}] \lt \infty$ and define the bounded linear conditional-expectation operator $T : L^{2}(P _ {X}) \to L^{2}(P _ {Z})$ by $(Tg)(Z) := 𝔼[g(X) \mid Z]$ (contractive since $\Vert Tg\Vert _ {L^{2}(P _ {Z})}^{2} = 𝔼[(𝔼[g(X) \mid Z])^{2}] \le 𝔼[g(X)^{2}] = \Vert g\Vert _ {L^{2}(P _ {X})}^{2}$ by conditional Jensen's inequality `Theorem 2.3`). Then $\mu(Z) = 𝔼[Y \mid Z] \in L^{2}(P _ {Z})$ satisfies the Fredholm operator equation of the first kind $Tm = \mu$. Whenever $T$ is compact on infinite-dimensional $L^{2}(P _ {X})$—which holds under Hilbert-Schmidt integrability $\iint \frac{f _ {X,Z}(x, z)^{2}}{f _ {X}(x)f _ {Z}(z)}\thinspace dx\thinspace dz \lt \infty$ (Horowitz (2011, Section 2))—its singular values $\sigma _ {1} \ge \sigma _ {2} \ge \cdots \gt 0$ satisfy $\sigma _ {j} \to 0$ as $j \to \infty$, so the range $\mathop{\mathrm{ran}}\nolimits(T)$ is non-closed and the generalized inverse $T^{-1} : \mathop{\mathrm{ran}}\nolimits(T) \to (\ker T)^{\perp}$ is unbounded in $L^{2}$: small perturbations $\widehat{\mu} - \mu$ in $L^{2}(P _ {Z})$ blow up unless $T^{-1}$ is regularized (here by truncating the series dimension $K = K _ {n} \to \infty$ slowly enough that the sieve ill-posedness factor stays controlled).

**Note.** Derives the Fredholm integral equation of the first kind $\mu(z) = \int m(x) f(x \mid z) d x$ in (20.37) characterizing $m(x)$ from the identified reduced-form objects $\mu(z) = 𝔼[Y \mid Z = z]$ and $f(x \mid z)$, and defines the associated ill-posed inverse problem (discontinuity of the inverse mapping from $\mu$ to $m$). Section 20.27 NPIV Identification. Source passage: Ch_20/Ch_20.md, lines 942-956; manuscript p. 732.

**Note (references).** (1) Darolles, Serge, Yanqin Fan, Jean-Pierre Florens, and Eric Renault (2011): “Nonparametric instrumental regression,” *Econometrica*, 79, 1541-1565. · [DOI 10.3982/ecta6539](https://doi.org/10.3982/ecta6539) (2) Horowitz, Joel (2011): “Applied nonparametric instrumental variables estimation,” *Econometrica*, 79, 347-394. · [DOI 10.3982/ecta8662](https://doi.org/10.3982/ecta8662)

---

### Proposition 20.1

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator), Definition (20.27 NPIV integral equation and ill-posed inverse problem)

**Regime.** NPIV model Y = m(X) + e with E[e &#124; Z] = 0 and conditional density f(x &#124; z) of X given Z satisfying (20.37)

**Delivers.** necessary and sufficient condition (completeness of f(x &#124; z)) for nonparametric identification of m(x)

**Statement.**
**Proposition 20.1 Completeness**. $m(x)$ is identified if (and only if) the completeness condition holds: (20.38) for all $z$ implies $\delta(x)=0$.

**Referenced equations:**

$$
    \mu(z)=\int m(x) f(x \mid z) d x \qquad (20.37)
$$

**Proof.**
The function $m(x)$ is identified if it is the unique solution to (20.37). Equivalently, $m(x)$ is not identified if we can replace $m(x)$ in (20.37) with $m(x)+\delta(x)$ for some non-trivial function $\delta(x)$ yet the solution does not change. The latter occurs when

$$
    \int \delta(x) f(x \mid z) d x=0 \qquad (20.38)
$$

for all $z$. Equivalently, $m(x)$ is identified if (and only if) (20.38) holds only for the trivial function $\delta(x)=0$.

Newey and Powell (2003) defined this fundamental condition as **completeness**.

**Note (addendum).** Mathematical completion: No conditional Lebesgue density $f(x \mid z)$ is needed: fix a linear function class $ℳ \subseteq L^{1}(P _ {X})$ containing the true structural function $m$ (with $𝔼\vert Y\vert \lt \infty$), so $(Tg)(Z) := 𝔼[g(X) \mid Z] \in L^{1}(P _ {Z})$ is well-defined for every $g \in ℳ$. By $𝔼[e \mid Z] = 0$, another candidate $\widetilde{m} \in ℳ$ is observationally equivalent to $m$ under the conditional moment restriction $𝔼[Y - \widetilde{m}(X) \mid Z] = 0$ $P _ {Z}$-a.s. if and only if $\delta := \widetilde{m} - m \in ℳ$ (using that $ℳ$ is a vector space—if $ℳ$ is merely a nonlinear or shape-restricted subset, identification requires $𝔼[\delta(X) \mid Z] = 0\nobreakspace P _ {Z}\text{-a.s.} \implies \delta = 0\nobreakspace P _ {X}\text{-a.s.}$ for differences $\delta \in ℳ - ℳ$) satisfies $𝔼[\delta(X) \mid Z] = 0$ $P _ {Z}$-a.s.; thus $m$ is identified in $ℳ$ up to $P _ {X}$-null sets if and only if $\ker(T\vert _ {ℳ}) = \lbrace0\rbrace$ in $L^{1}(P _ {X})$ (Newey and Powell (2003, Theorem 2.1)), and if $ℳ \subseteq C(\mathop{\mathrm{supp}}\nolimits(P _ {X}))$, $P _ {X}$-a.s. equality upgrades automatically to pointwise equality everywhere on $\mathop{\mathrm{supp}}\nolimits(P _ {X})$! Note carefully that completeness depends on the function space $ℳ$: bounded completeness ($ℳ = L^{\infty}(P _ {X}){}$) is strictly weaker than $L^{2}$-completeness ($ℳ = L^{2}(P _ {X}){}$), which is weaker than $L^{1}$-completeness ($ℳ = L^{1}(P _ {X}){}$). Standard sufficient conditions for $L^{1}\text{/}L^{2}$-completeness include full-rank conditional exponential families $f(x \mid z) = h(x)c(z)\exp(\tau(z)^{\prime}t(x))$ where $t : \mathop{\mathrm{supp}}\nolimits(P _ {X}) \to ℝ^{d}$ is injective and $\tau(\mathop{\mathrm{supp}}\nolimits(P _ {Z}))$ contains an open ball in $ℝ^{d}$ (Newey and Powell (2003, Theorem 2.2)), or additive location-instrument models $X = g(Z) + u$ ($u \perp Z$ and $g(Z)$ has support $ℝ$) where the characteristic function $\varphi _ {u}(t) = 𝔼[e^{itu}]$ vanishes nowhere on $ℝ$ (such as Gaussian or Laplace $u$, in contrast to Uniform $u$ in `Example (20.27 uniform reduced form failing completeness)` where $\varphi _ {u}(t) = \frac{\sin t}{t}$ vanishes at $t \in \pi ℤ \setminus \lbrace0\rbrace$; Andrews (2017)).

**Note.** The equivalence proof and the definition of completeness (attributed to Newey and Powell, 2003) appear in the running text immediately preceding the proposition box, showing that $m(x) + \delta(x)$ solves (20.37) if and only if $\delta(x)$ satisfies the orthogonality condition (20.38) for all $z$. Section 20.27 NPIV Identification. Source passage: Ch_20/Ch_20.md, lines 968-968; proof lines 958-966; manuscript p. 733.

**Note (references).** (1) Andrews, Donald W. K. (2017), “Examples of $L^2$-complete and boundedly-complete distributions,” *Journal of Econometrics*, 199, 213-220. · [DOI 10.1016/j.jeconom.2017.05.011](https://doi.org/10.1016/j.jeconom.2017.05.011) (2) Newey, Whitney K. and James L. Powell (2003): “Instrumental variable estimation of nonparametric models,” *Econometrica*, 71, 1565-1578. · [DOI 10.1111/1468-0262.00459](https://doi.org/10.1111/1468-0262.00459)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesProjections.lean#L40-L58)

---

### Result (20.28 NPIV pointwise convergence rate)

**Depends on:** Definition (20.26 NPIV model and series 2SLS estimator), Definition (20.27 NPIV integral equation and ill-posed inverse problem)

**Regime.** NPIV series estimator under Horowitz (2011) regularity conditions; structural smoothness s of m(x) and joint density smoothness r of f\_{XZ}(x, z); n, K -> infinity

**Delivers.** pointwise error rate &#124;m_hat_K(x) - m(x)&#124; = O_p(K^{-s} + K^r (K / n)^{1/2}) and rate-optimal choice K ~ n^{1/(2r + 2s + 1)} yielding O_p(n^{-s/(2r + 2s + 1)})

**Statement.**
As described in Horowitz (2011), the convergence rate of $\widehat{m} _ {K}(x)$ for $m(x)$ is

$$
    \left\vert\widehat{m} _ {K}(x)-m(x)\right\vert=O _ {p}\left(K^{-s}+K^{r}\left(\frac{K}{n}\right)^{1 / 2}\right) \qquad (20.39)
$$

where $s$ is the smoothness ${ }^{11}$ of $m(x)$ and $r$ is the smoothness of the joint density $f _ {X Z}(x, z)$ of $(X, Z)$. The first term $K^{-s}$ is the bias due to the approximation of $m(x)$ by $m _ {K}(x)$ and takes the same form as for series regression. The second term $K^{r}(K / n)^{1 / 2}$ is the standard deviation of $\widehat{m} _ {K}(x)$. The component $(K / n)^{1 / 2}$ is the same as for series regression. The extra component $K^{r}$ is due to the ill-posed inverse problem (see the previous section).

From the rate (20.39) we can calculate that the optimal number of series terms is $K \sim n^{1 /(2 r+2 s+1)}$. Given this rate the best possible convergence rate in (20.39) is $O _ {p}\left(n^{-s /(2 r+2 s+1)}\right)$. For $r\gt0$ these rates are slower than for series regression. If we consider the case $s=2$ these rates are $K \sim n^{1 /(2 r+5)}$ and $O _ {p}\left(n^{-2 /(2 r+5)}\right)$, which are slower than the $K \sim n^{1 / 5}$ and $O _ {p}\left(n^{-2 / 5}\right)$ rates obtained by series regression.

**Proof.** Not proved in source. Stated from Horowitz (2011).

**Note (addendum).** Mathematical completion (omitted derivation of NPIV convergence rate and mild vs severe ill-posedness): Let $T : L^{2}(P _ {X}) \to L^{2}(P _ {Z})$, $(Tg)(Z) = 𝔼[g(X) \mid Z]$ be injective ($L^{2}$-complete) and orthonormalize $X _ {K}$ in $L^{2}(P _ {X})$ ($𝔼[X _ {K}X _ {K}^{\prime}] = 𝑰 _ {K}$) and $Z _ {L}$ in $L^{2}(P _ {Z})$ ($𝔼[Z _ {L}Z _ {L}^{\prime}] = 𝑰 _ {L}$, $L \ge K$). Following Blundell, Chen, and Kristensen (2007, Section 3) and Chen and Reiss (2011, Theorem 1), define the **sieve measure of ill-posedness** $\tau _ {K} := \sup _ {g \in \mathop{\mathrm{span}}\nolimits(X _ {K}) \setminus \lbrace0\rbrace} \frac{\Vert g\Vert _ {L^{2}(P _ {X})}}{\Vert Tg\Vert _ {L^{2}(P _ {Z})}} \ge 1$; assuming the Riesz-projection stability condition $\Vert\mathop{\mathrm{proj}}\nolimits _ {\mathop{\mathrm{span}}\nolimits(Z _ {L})}(Tg)\Vert _ {L^{2}(P _ {Z})} \ge c _ {0}\Vert Tg\Vert _ {L^{2}(P _ {Z})}$ ($c _ {0} \gt 0$) on $\mathop{\mathrm{span}}\nolimits(X _ {K})$, the $L \times K$ cross-moment matrix $\boldsymbol{\Gamma} _ {KL} = 𝔼[Z _ {L}X _ {K}^{\prime}]$ has smallest singular value $\sigma _ {\min}(\boldsymbol{\Gamma} _ {KL}) = \inf _ {\Vert b\Vert _ {2}=1}\Vert\boldsymbol{\Gamma} _ {KL}b\Vert _ {2} = \inf _ {g \in \mathop{\mathrm{span}}\nolimits(X _ {K}), \Vert g\Vert _ {L^{2}}=1}\Vert\mathop{\mathrm{proj}}\nolimits _ {\mathop{\mathrm{span}}\nolimits(Z _ {L})}(Tg)\Vert _ {L^{2}(P _ {Z})} \ge c _ {0}\tau _ {K}^{-1}$ (so $(\boldsymbol{\Gamma} _ {KL}^{\prime}\boldsymbol{\Gamma} _ {KL})^{-1}$ has spectral norm $\le c _ {0}^{-2}\tau _ {K}^{2}$!). Assuming the sieve link condition $\Vert T(m - m _ {K}^{\ast})\Vert _ {L^{2}(P _ {Z})} \lesssim \tau _ {K}^{-1}\Vert m - m _ {K}^{\ast}\Vert _ {L^{2}(P _ {X})} \lesssim \tau _ {K}^{-1}K^{-s}$ (which holds in the singular-value basis $\lbrace\phi _ {j}\rbrace _ {j\ge 1}$ of $T^{\ast}\negthinspace T$ when $m$ has Sobolev smoothness $s$, $\Vert m - m _ {K}^{\ast}\Vert _ {L^{2}} \lesssim K^{-s}$, and singular values decay as $\sigma _ {j}$), $\mathop{\mathrm{var}}\nolimits(e \mid Z) \le \bar{\sigma}^{2}$, and the sample Gram concentration rate $\tau _ {K}(\zeta _ {K,X} + \zeta _ {L,Z})\sqrt{\log(L)/n} \to 0$ (so $\Vert\widehat{𝑸} _ {ZL} - 𝑰 _ {L}\Vert = o _ {p}(1)$ and $\Vert(\widehat{\boldsymbol{\Gamma}} _ {KL}^{\prime}\widehat{𝑸} _ {ZL}^{-1}\widehat{\boldsymbol{\Gamma}} _ {KL})^{-1}\Vert = O _ {p}(\tau _ {K}^{2})$ w.p.a. 1), decomposing $\widehat{\beta} _ {K} - \beta _ {K}^{\ast} = (\widehat{\boldsymbol{\Gamma}} _ {KL}^{\prime}\widehat{𝑸} _ {ZL}^{-1}\widehat{\boldsymbol{\Gamma}} _ {KL})^{-1}\widehat{\boldsymbol{\Gamma}} _ {KL}^{\prime}\widehat{𝑸} _ {ZL}^{-1}(n^{-1}𝒁 _ {L}^{\prime}𝒆 + n^{-1}𝒁 _ {L}^{\prime}𝒓 _ {K}^{\ast})$ yields $\Vert\widehat{m} _ {K} - m\Vert _ {L^{2}(P _ {X})}^{2} \le 2(\Vert\widehat{\beta} _ {K} - \beta _ {K}^{\ast}\Vert _ {2}^{2} + \Vert r _ {K}^{\ast}\Vert _ {L^{2}(P _ {X})}^{2})$ by the triangle inequality, with the sharper orthogonal sum when $m _ K^\ast$ is the $L^2$ projection where the stochastic term has leading conditional second moment $\frac{1}{n}\mathop{\mathrm{tr}}\nolimits\bigl((\boldsymbol{\Gamma} _ {KL}^{\prime}\boldsymbol{\Gamma} _ {KL})^{-1}\boldsymbol{\Gamma} _ {KL}^{\prime}𝔼[Z _ {L}Z _ {L}^{\prime}\sigma^{2}(Z)]\boldsymbol{\Gamma} _ {KL}(\boldsymbol{\Gamma} _ {KL}^{\prime}\boldsymbol{\Gamma} _ {KL})^{-1}\bigr) \le \frac{\bar{\sigma}^{2}}{n}\mathop{\mathrm{tr}}\nolimits((\boldsymbol{\Gamma} _ {KL}^{\prime}\boldsymbol{\Gamma} _ {KL})^{-1}) \le \frac{\bar{\sigma}^{2}}{n}\sum _ {j=1}^{K}\sigma _ {j}(\boldsymbol{\Gamma} _ {KL})^{-2} \le \frac{\bar{\sigma}^{2}}{c _ {0}^{2}}\frac{K\tau _ {K}^{2}}{n}$ and the link-condition bias satisfies $\Vert(\boldsymbol{\Gamma} _ {KL}^{\prime}\boldsymbol{\Gamma} _ {KL})^{-1}\boldsymbol{\Gamma} _ {KL}^{\prime}𝔼[Z _ {L}r _ {K}^{\ast}(X)]\Vert _ {2} \le \sigma _ {\min}(\boldsymbol{\Gamma} _ {KL})^{-1}\Vert T(r _ {K}^{\ast})\Vert _ {L^{2}(P _ {Z})} \lesssim \tau _ {K}\cdot \tau _ {K}^{-1}K^{-s} = K^{-s}$, giving $\Vert\widehat{m} _ {K} - m\Vert _ {L^{2}(P _ {X})} = O _ {p}(K^{-s} + \tau _ {K}\sqrt{K/n})$. **Pointwise form of (20.39).** Horowitz (2011, Section 4.1, equations (4.5) and (4.6)) gives a rate for the integrated norm. A bounded basis controls the variance of a fixed evaluation direction but allows the absolute value of a coefficient bias to grow by a factor of $\sqrt K$ when evaluated at a point. For example, take $X=Z$ with independent Rademacher coordinates $\phi _ j(X)$ and evaluate at the all-ones support point. For $m=\sum _ {j\ge1}j^{-3/2}\phi _ j$, the population projection has an $L^2$ tail of order $K^{-1}$ and a pointwise tail of order $K^{-1/2}$. Adding $K^{-1}\sum _ {j\gt K}j^{-3/2}$ to each of the first $K$ coefficients matches $m(x)$ exactly while keeping approximation and conditional link errors of order $K^{-1}$. Even with zero outcome noise the sample fit retains the larger pointwise bias when $K=\lfloor n^{1/8}\rfloor$ since $\Vert\widehat Q _ {XX}-I\Vert _ F=O _ p(K/\sqrt n)$ and the centered residual moment has Euclidean order $O _ p(K^{-1}\sqrt{K/n})$. A sufficient pointwise version of (20.39) uses the population series IV projection $\beta _ K$ with $\vert X _ K(x)'\beta _ K-m(x)\vert\lesssim K^{-s}$ and the population residual instrument moment $g _ K=𝔼[Z _ L(Y-X _ K'\beta _ K)]$ with $\Vert g _ K\Vert _ 2\lesssim K^{-s-r}$. Let $w _ K'$ and $\widehat w _ K'$ be the evaluations at $x$ of the population and sample weighted left inverses used by 2SLS. Require $\Vert w _ K\Vert _ 2\lesssim K^r\sqrt K$, and with probability converging to one require a nonsingular sample normal matrix and $\Vert\widehat w _ K-w _ K\Vert _ 2\lesssim K^r$. Suppose the centered sample residual instrument moment $U _ {n,K}$ has second moment at most $C\Vert v\Vert _ 2^2/n$ in each deterministic direction $v\in ℝ^L$, with $L\lesssim K$. The population normal equation gives $w _ K'g _ K=0$. The terms $w _ K'U _ {n,K}$ and $(\widehat w _ K-w _ K)'U _ {n,K}$ have order $O _ p(K^r\sqrt{K/n})$ by the directional second-moment bound and its trace bound, respectively, and $\vert(\widehat w _ K-w _ K)'g _ K\vert\lesssim K^{-s}$ on the same event. Thus under these conditions the absolute pointwise error is $O _ p(K^{-s}+K^r\sqrt{K/n})$, and balancing at $K\asymp n^{1/(2r+2s+1)}$ yields $O _ p(n^{-s/(2r+2s+1)})$. (1) *Mildly ill-posed regime* (polynomially decaying singular values $\sigma _ {j} \asymp j^{-r}$ with $r \gt 0$, so $\tau _ {K} = \sigma _ {K}^{-1} \asymp K^{r}$ in the singular-value basis): the integrated rate above becomes $\Vert\widehat{m} _ {K} - m\Vert _ {L^{2}(P _ {X})} = O _ {p}(K^{-s} + K^{r}\sqrt{K/n})$, the $L^{2}$ analogue of (20.39), and $K \asymp n^{1/(2r+2s+1)}$ gives $O _ {p}(n^{-s/(2r+2s+1)})$ in $L^{2}(P _ {X})$. (2) *Severely ill-posed regime* (exponentially decaying singular values $\sigma _ {j} \asymp e^{-\gamma j}$ or $\vert\rho\vert^{j}$, as when $(X, Z)$ are jointly standard normal with correlation $\rho \in (-1, 1) \setminus \lbrace0\rbrace$, where Mehler's formula diagonalizes $T(He _ {j}/\sqrt{j!})(Z) = \rho^{j}He _ {j}(Z)/\sqrt{j!}$ so $\sigma _ {j} = \vert\rho\vert^{j}$ and $\tau _ {K} = \vert\rho\vert^{-(K-1)}$!): here $\tau _ {K}\sqrt{K/n} = \vert\rho\vert^{-(K-1)}\sqrt{K/n}$ explodes exponentially in $K$, forcing logarithmic truncation $K = \lfloor c\log n\rfloor$ for a fixed $0 \lt c \lt \frac{1}{2\vert\log\vert\rho\vert\vert}$ and slowing the integrated convergence rate to the logarithmic rate $O _ {p}((\log n)^{-s})$ (Blundell, Chen, and Kristensen (2007, Theorem 2); Chen and Reiss (2011, Corollary 2)).

**Note.** Section 20.28 NPIV Convergence Rate. Source passage: Ch_20/Ch_20.md, lines 988-996; manuscript p. 733-734.

**Note (references).** (1) Blundell, Richard, Xiaohong Chen, and Dennis Kristensen (2007): “Semi-nonparametric IV estimation of shape-invariant Engel curves,” *Econometrica*, 75, 1613-1669. · [DOI 10.1111/j.1468-0262.2007.00808.x](https://doi.org/10.1111/j.1468-0262.2007.00808.x) (2) Chen, Xiaohong and Markus Reiss (2011): “On rate optimality for ill-posed inverse problems in econometrics,” *Econometric Theory*, 27, 497-521. · [DOI 10.1017/s0266466610000381](https://doi.org/10.1017/s0266466610000381) (3) Horowitz, Joel (2011): “Applied nonparametric instrumental variables estimation,” *Econometrica*, 79, 347-394. · [DOI 10.3982/ecta8662](https://doi.org/10.3982/ecta8662)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch20/NPIVPointwiseResult.lean#L21-L121). Added: a bound on the bias of the population projection at the point, stability of the sample row at that point, and bounds on centered second moments in each direction. The rate cited from Horowitz (2011) is an integrated one.

---

[Previous part](part_05.md) · End of [`ch20`](../ch20.md)
