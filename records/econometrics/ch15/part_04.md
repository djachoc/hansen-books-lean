[Econometrics: records](../README.md) / [`ch15`](../ch15.md) / part 4 of 4

### Definition (15.20 orthogonalized impulse response estimator)

**Depends on:** Definition (15.9 VAR least squares estimator), Definition (15.15 plug-in VAR impulse response estimator), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions)

**Statement.**
We first estimate the VAR(p) model by least squares. This gives us the coefficient matrices $\widehat{𝑨}$ and the error covariance matrix $\widehat{\Sigma}$. From the latter we apply the Cholesky decomposition $\widehat{𝑩}=\mathop{\mathrm{chol}}\nolimits(\widehat{\Sigma})$ so that $\widehat{\Sigma}=\widehat{𝑩} \widehat{𝑩}^{\prime}$. (See Section A.16 for the algorithm.) The orthogonalized impulse response estimators are

$$
    \widehat{\mathrm{OIRF}}(h)=\widehat{\Theta} _ {h} \widehat{𝑩}=\widehat{\theta} _ {i h}^{\prime} \widehat{b} _ {j} .
$$

The estimator $\widehat{\mathop{\mathrm{OIRF}}\nolimits}(h)$ is a nonlinear function of $\widehat{𝑨}$ and $\widehat{\Sigma}$. It is asymptotically normally distributed by the delta method. This allows for explicit calculation of asymptotic standard errors. These can be used to form asymptotic confidence intervals for the impulse responses.

**Referenced equations:**

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

$$
    𝑩=\mathop{\mathrm{chol}}\nolimits(\Sigma) . \qquad (15.16)
$$

**Note (printed slip).** The display prints $\widehat{\mathrm{OIRF}}(h) = \widehat{\Theta} _ h \widehat{𝑩} = \widehat{\theta} _ {ih}^{\prime} \widehat{b} _ j$, equating the $m \times m$ matrix estimator $\widehat{\Theta} _ h \widehat{𝑩}$ to its scalar $(i, j)$ element $\widehat{\mathrm{OIRF}} _ {ij}(h) = \widehat{\theta} _ {ih}^{\prime} \widehat{b} _ j$.

**Note (addendum).** Mathematical completion: Existence and differentiability of $\widehat{𝑩} = \mathop{\mathrm{chol}}\nolimits(\widehat{\Sigma})$ require $\widehat{\Sigma} \gt 0$, which holds with probability approaching ${1}$ whenever ${\Sigma \gt 0}$ (`Theorem 15.9`) because the positive definite cone $\mathrm{Sym} _ {++}^m$ is open in $\mathrm{Sym}^m$ and $\mathop{\mathrm{chol}}\nolimits : \mathrm{Sym} _ {++}^m \to ℒ _ {++}^m$ is $C^{\infty}$ with Fréchet differential solving $(\mathrm{d}𝑩)𝑩^{\prime} + 𝑩(\mathrm{d}𝑩)^{\prime} = \mathrm{d}\Sigma$ (Lütkepohl (2005, Proposition 3.6)). Applying the Delta method (`Theorem 6.8`) to $\widehat{\mathop{\mathrm{OIRF}}\nolimits}(h) = g _ h(\widehat{𝑨})\mathop{\mathrm{chol}}\nolimits(\widehat{\Sigma})$ requires the **joint** asymptotic normality of $(\sqrt{n}(\widehat{\boldsymbol{\alpha}} - \boldsymbol{\alpha}), \sqrt{n}\thinspace\mathop{\mathrm{vech}}\nolimits(\widehat{\Sigma} - \Sigma))$ (necessitating finite fourth moments $𝔼\Vert e _ t\Vert^4 \lt \infty$ so $\widehat{\Sigma}$ is $\sqrt{n}$-asymptotically normal): under i.i.d. innovations (or MDS innovations with constant conditional second, third, and fourth moments and zero conditional third moments), the slope estimator $\widehat{\boldsymbol{\alpha}} = \mathop{\mathrm{vec}}\nolimits([\widehat{𝑨} _ 1, \dots, \widehat{𝑨} _ p])$ and $\mathop{\mathrm{vech}}\nolimits(\widehat{\Sigma})$ are asymptotically independent (Lütkepohl (2005, Proposition 3.2)—note the intercept $\widehat{a} _ 0$ can covary with $\mathop{\mathrm{vech}}\nolimits(\widehat{\Sigma})$ under skewed innovations, as in Kilian (1998, Section III), but $\widehat{\Theta} _ h$ does not depend on $\widehat{a} _ 0$), whereas under conditional heteroskedasticity $\widehat{\boldsymbol{\alpha}}$ and $\mathop{\mathrm{vech}}\nolimits(\widehat{\Sigma})$ have nonzero asymptotic covariance and require a joint GMM/MDS Delta method or recursive wild bootstrap (Gonçalves and Kilian (2004, Theorem 3.1)). Rank-degeneracy also occurs at $h = 0$ for strictly upper-triangular Cholesky entries $\widehat{b} _ {ij} \equiv 0$ ($i \lt j$), which have identically zero variance.

**Note.** Stata's `irf graph oirf` and `irf graph coirf` commands plot orthogonalized and cumulative orthogonalized impulse responses scaled to a one-standard-deviation shock. Section 15.20 Orthogonalized Impulse Response Estimation. Source passage: Ch_15/Ch_15.md, lines 721-727; manuscript p. 529.

**Note (references).** (1) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030) (2) Kilian, L. (1998). "Small-sample confidence intervals for impulse response functions." The Review of Economics and Statistics 80(2), 218–230. · [DOI 10.1162/003465398557465](https://doi.org/10.1162/003465398557465) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

### Definition (15.22 forecast error decomposition)

**Depends on:** Definition (15.4 multivariate Wold lag polynomial), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions)

**Statement.**
An alternative tool to investigate an estimated VAR is the **forecast error decomposition** which decomposes multi-step forecast error variances by the component shocks. The forecast error decomposition indicates which shocks contribute towards the fluctuations of each variable in the system.

It is defined as follows. Take the moving average representation of the $i^{t h}$ variable $Y _ {i, t+h}$ written as a function of the orthogonalized shocks

$$
    Y _ {i, t+h}=\mu _ {i}+\sum _ {\ell=0}^{\infty} \theta _ {i}(\ell)^{\prime} 𝑩 \varepsilon _ {t+h-\ell} .
$$

The best linear forecast of $Y _ {t+h}$ at time $t$ is

$$
    Y _ {i, t+h \mid t}=\mu _ {i}+\sum _ {\ell=h}^{\infty} \theta _ {i}(\ell)^{\prime} 𝑩 \varepsilon _ {t+h-\ell} .
$$

The $h$-step forecast error is the difference

$$
    Y _ {i, t+h}-Y _ {i, t+h \mid t}=\sum _ {\ell=0}^{h-1} \theta _ {i}(\ell)^{\prime} 𝑩 \varepsilon _ {t+h-\ell} .
$$

The variance of this forecast error is

$$
    \mathop{\mathrm{var}}\nolimits\left[Y _ {i, t+h}-Y _ {i, t+h \mid t}\right]=\sum _ {\ell=0}^{h-1} \mathop{\mathrm{var}}\nolimits\left[\theta _ {i}(\ell)^{\prime} 𝑩 \varepsilon _ {t+h-\ell}\right]=\sum _ {\ell=0}^{h-1} \theta _ {i}(\ell)^{\prime} 𝑩 𝑩^{\prime} \theta _ {i}(\ell) . \qquad (15.18)
$$

To isolate the contribution of the $j^{t h}$ shock, notice that

$$
    e _ {t}=𝑩 \varepsilon _ {t}=b _ {1} \varepsilon _ {1 t}+\cdots+b _ {m} \varepsilon _ {m t} .
$$

Thus the contribution of the $j^{t h}$ shock is $b _ {j} \varepsilon _ {j t}$. Now imagine replacing $𝑩 \varepsilon _ {t}$ in the variance calculation by the $j^{t h}$ contribution $b _ {j} \varepsilon _ {j t}$. This is

$$
    \mathop{\mathrm{var}}\nolimits\left[Y _ {i t+h}-Y _ {i, t+h \mid t}\right]=\sum _ {\ell=0}^{h-1} \mathop{\mathrm{var}}\nolimits\left[\theta _ {i}(\ell)^{\prime} b _ {j} \varepsilon _ {j t+h-\ell}\right]=\sum _ {\ell=0}^{h-1}\left(\theta _ {i}(\ell)^{\prime} b _ {j}\right)^{2} . \qquad (15.19)
$$

Examining (15.18) and using $𝑩=\left[b _ {1}, \ldots, b _ {m}\right]$ we can write (15.18) as

$$
    \mathop{\mathrm{var}}\nolimits\left[Y _ {i, t+h}-Y _ {i, t+h \mid t}\right]=\sum _ {j=1}^{m} \sum _ {\ell=0}^{h-1}\left(\theta _ {i}(\ell)^{\prime} b _ {j}\right)^{2} . \qquad (15.20)
$$

The forecast error decomposition is defined as the ratio of the $j^{t h}$ contribution to the total which is the ratio of (15.19) to (15.20):

$$
    \mathrm{FE} _ {i j}(h)=\frac{\sum _ {\ell=0}^{h-1}\left(\theta _ {i}(\ell)^{\prime} b _ {j}\right)^{2}}{\sum _ {j=1}^{m} \sum _ {\ell=0}^{h-1}\left(\theta _ {i}(\ell)^{\prime} b _ {j}\right)^{2}} .
$$

The $\mathrm{FE} _ {i j}(h)$ lies in $[0,1]$ and varies across $h$. Small values indicate that $\varepsilon _ {j t}$ contributes only a small amount to the variance of $Y _ {i t}$. Large values indicate that $\varepsilon _ {j t}$ contributes a major amount of the variance of $\varepsilon _ {i t}$.

A forecast error decomposition requires orthogonalized innovations. There is no non-orthogonalized version.

The forecast error decomposition can be calculated and displayed in Stata using the `irf` command. The command `irf graph fevd` produces graphs of the forecast error decomposition along with 95\% asymptotic confidence intervals.

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

$$
    e _ {t}=𝑩 \varepsilon _ {t} . \qquad (15.15)
$$

**Note (printed slip).** Following the definition of $\mathrm{FE} _ {ij}(h)$, the text prints "Large values indicate that $\varepsilon _ {jt}$ contributes a major amount of the variance of $\varepsilon _ {it}$"; read "variance of $Y _ {i t}$" (more precisely, the $h$-step forecast error variance of $Y _ {i,t+h}$).

**Note (addendum).** Mathematical completion: Well-posedness of $\mathrm{FE} _ {ij}(h) \in [0, 1]$ for every horizon $h \ge 1$ and variable $i \in \lbrace1, \dots, m\rbrace$ requires strict positivity of the $h$-step forecast error variance $\mathop{\mathrm{var}}\nolimits[Y _ {i,t+h} - Y _ {i,t+h\vert t}] = \sum _ {\ell=0}^{h-1} \theta _ i(\ell)^{\prime}\Sigma\theta _ i(\ell) \gt 0$, which is guaranteed for all $h \ge 1$ and $i \in \lbrace1, \dots, m\rbrace$ whenever ${\Sigma \gt 0}$ because the $\ell = 0$ term equals $𝒆 _ i^{\prime}\Sigma 𝒆 _ i = \Sigma _ {ii} \gt 0$ (even if ${\Sigma \ge 0}$ has $\Sigma _ {ii} \gt 0$ for all $i$, $\mathrm{FE} _ {ij}(h)$ is well-defined). Because $𝑩𝑩^{\prime} = \sum _ {j=1}^m b _ j b _ j^{\prime} = \Sigma$, summing the numerators over $j = 1, \dots, m$ gives $\sum _ {j=1}^m \sum _ {\ell=0}^{h-1} (\theta _ i(\ell)^{\prime}b _ j)^2 = \sum _ {\ell=0}^{h-1} \theta _ i(\ell)^{\prime}(\sum _ {j=1}^m b _ j b _ j^{\prime})\theta _ i(\ell) = \sum _ {\ell=0}^{h-1} \theta _ i(\ell)^{\prime}\Sigma\theta _ i(\ell)$, confirming the exact partition of unity $\sum _ {j=1}^m \mathrm{FE} _ {ij}(h) = 1$ with $0 \le \mathrm{FE} _ {ij}(h) \le 1$. Notice that $\mathrm{FE} _ {ij}(h)$ is invariant to column sign flips $b _ j \mapsto -b _ j$ (since $(\theta _ i(\ell)^{\prime}b _ j)^2$ is quadratic), whereas replacing $𝑩$ by $𝑩𝑸$ for a non-signed-permutation orthogonal matrix $𝑸 \in O(m)$ changes $\mathrm{FE} _ {ij}(h)$; by contrast, the ordering-invariant Generalized FEVD of Pesaran and Shin (1998) uses $(\theta _ i(\ell)^{\prime}\Sigma 𝒆 _ j)^2/\sigma _ {jj}$ in the numerator, whose shares generally sum to ${\ne 1}$ across $j$ when $\Sigma$ is non-diagonal. Under stationary $\mathop{\mathrm{VAR}}\nolimits(p)$ stability (`Theorem 15.7`), $\lim _ {h \to \infty} \mathrm{FE} _ {ij}(h) = \big(\sum _ {\ell=0}^{\infty} (\theta _ i(\ell)^{\prime}b _ j)^2\big) / \mathop{\mathrm{var}}\nolimits[Y _ {it}]$ decomposes the unconditional variance of $Y _ {i t}$.

**Note.** Here $\theta _ i(\ell)^{\prime}$ denotes the $i^{t h}$ row of $\Theta _ {\ell}$ (written $\theta _ {i\ell}^{\prime}$ in Section 15.19). Section 15.22 Forecast Error Decomposition. Source passage: Ch_15/Ch_15.md, lines 741-741, 746-798; manuscript p. 529-531.

**Note (references).** (1) Pesaran, H. H. and Shin, Y. (1998). "Generalized impulse response analysis in linear multivariate models." Economics Letters 58(1), 17–29. · [DOI 10.1016/S0165-1765(97)00214-0](https://doi.org/10.1016/S0165-1765(97)00214-0)

---

### Definition (15.25 structural VAR with short-run restrictions and structural IRF)

**Depends on:** Definition (15.9 VAR least squares estimator), Definition (15.15 plug-in VAR impulse response estimator), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.22 forecast error decomposition)

**Statement.**
Recursive models do not allow for simultaneity between the elements of $e _ {t}$ and thus the variables $Y _ {t}$ cannot be contemporeneously endogenous. This is highly restrictive and may not credibly describe many economic systems. There is a general preference in the economics community for **structural vector autoregressive models** (SVARs) which use alternative identification restrictions which do not rely exclusively on recursiveness. Two popular categories of structural VAR models are those based on short-run (contemporeneous) restrictions and those based on long-run (cumulative) restrictions. In this section we review SVARs based on short-run restrictions.

When we introduced methods to orthogonalize the VAR errors we pointed out that we can represent the relationship between the errors and shocks using either the equation $e _ {t}=𝑩 \varepsilon _ {t}$ (15.15) or the equation $𝑨 e _ {t}=\varepsilon _ {t}$ (15.17). Equation (15.15) writes the errors as a function of the shocks. Equation (15.17) writes the errors as a simultaneous system. A broader class of models can be captured by the equation system

$$
    𝑨 e _ {t}=𝑩 \varepsilon _ {t} \qquad (15.21)
$$

where (in the ${3 \times 3}$ case)

$$
    𝑨=\left[\begin{array}{ccc}
    1 & a _ {12} & a _ {13} \cr
    a _ {21} & 1 & a _ {23} \cr
    a _ {31} & a _ {32} & 1
    \end{array}\right], \quad 𝑩=\left[\begin{array}{lll}
    b _ {11} & b _ {12} & b _ {13} \cr
    b _ {21} & b _ {22} & b _ {23} \cr
    b _ {31} & b _ {32} & b _ {33}
    \end{array}\right] . \qquad (15.22)
$$

(Note: This matrix $𝑨$ has nothing to do with the regression coefficient matrix $𝑨$. I apologize for the double use of $𝑨$, but I use the notation (15.21) to be consistent with the notation elsewhere in the literature.)

Written out,

$$
    \begin{aligned}
    & e _ {1 t}=-a _ {12} e _ {2 t}-a _ {13} e _ {3 t}+b _ {11} \varepsilon _ {1 t}+b _ {12} \varepsilon _ {2 t}+b _ {13} \varepsilon _ {3 t} \cr
    & e _ {2 t}=-a _ {21} e _ {1 t}-a _ {23} e _ {3 t}+b _ {21} \varepsilon _ {1 t}+b _ {22} \varepsilon _ {2 t}+b _ {23} \varepsilon _ {3 t} \cr
    & e _ {3 t}=-a _ {31} e _ {1 t}-a _ {32} e _ {2 t}+b _ {31} \varepsilon _ {1 t}+b _ {32} \varepsilon _ {2 t}+b _ {33} \varepsilon _ {3 t} .
    \end{aligned}
$$

The diagonal elements of the matrix $𝑨$ are set to 1 as normalizations. This normalization allows the shocks $\varepsilon _ {i t}$ to have unit variance which is convenient for impulse response calculations.

The system as written is under-identified. In this three-equation example, the matrix $\Sigma$ provides only six moments, but the above system has 15 free parameters! To achieve identification we need nine restrictions.

In most applications, it is common to start with the restriction that for each common non-diagonal element of $𝑨$ and $𝑩$ at most one can be non-zero. That is, for any pair $i \neq j$, either $b _ {j i}=0$ or $a _ {j i}=0$.

Taking the variance of the variables on each side of (15.21) we find

$$
    𝑨 \Sigma 𝑨^{\prime}=𝑩 𝑩^{\prime} . \qquad (15.23)
$$

This is a system of quadratic equations in the free parameters. If the model is just identified it can be solved numerically to find the coefficients of $𝑨$ and $𝑩$ given $\Sigma$. Similarly, given the least squares error covariance matrix $\widehat{\Sigma}$ we can numerically solve for the coefficients of $\widehat{𝑨}$ and $\widehat{𝑩}$.

While most applications use just-identified models, if the model is over-identified (if there are fewer free parameters than estimated components of $\Sigma$ ) then the coefficients of $\widehat{𝑨}$ and $\widehat{𝑩}$ can be found using minimum distance. The implementation in Stata uses MLE (which simultaneously estimates the VAR coefficients). The latter is appropriate when the model is correctly specified (including normality) but otherwise an unclear choice.

Given the parameter estimates the **structural impulse response function** is

$$
    \widehat{\mathop{\mathrm{SIRF}}\nolimits}(h)=\widehat{\Theta}(h) \widehat{𝑨}^{-1} \widehat{𝑩} .
$$

The structural forecast error decompositions are calculated as before with $b _ {j}$ replaced by the $j^{t h}$ column of $\widehat{𝑨}^{-1} \widehat{𝑩}$.

The structural impulse responses are nonlinear functions of the VAR coefficient and covariance matrix estimators so by the delta method are asymptotically normal. Thus asymptotic standard errors can be calculated (using numerical derivatives if convenient). As for orthogonalized impulse responses the asymptotic normal approximation is unlikely to be a good approximation so bootstrap methods are an attractive alternative.

Structural VARs should be interpreted similarly to instrumental variable estimators. Their interpretation relies on valid exclusion restrictions which can only be justified by external information.

Structural vector autoregressions can be estimated in Stata using the `svar` command. Short-run restrictions of the form (15.21) can be imposed using the `aeq` and `beq` options. Structural impulse responses can be displayed using `irf graph sirf` and structural forecast error decompositions using `irf graph sfevd`. Unfortunately, Stata does not provide a convenient way to display cumulative structural impulse response functions. The same limitations for standard error and confidence interval construction in Stata hold for structural impulse responses as for non-structural impulse responses.

**Referenced equations:**

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

$$
    e _ {t}=𝑩 \varepsilon _ {t} . \qquad (15.15)
$$

$$
    𝑨 e _ {t}=\varepsilon _ {t} \qquad (15.17)
$$

**Note (addendum).** Mathematical completion: In the general AB-model $𝑨e _ t = 𝑩\varepsilon _ t$ with $\mathop{\mathrm{var}}\nolimits[\varepsilon _ t] = 𝑰 _ m$ and $\Sigma = 𝔼[e _ t e _ t^{\prime}] \gt 0$, well-posedness of the structural mapping $e _ t = 𝑨^{-1}𝑩\varepsilon _ t$ and $\mathop{\mathrm{SIRF}}\nolimits(h) = \Theta _ h 𝑨^{-1}𝑩$ requires **nonsingularity** $\det 𝑨 \ne 0$ (which automatically implies $\det 𝑩 \ne 0$ since $𝑩𝑩^{\prime} = 𝑨\Sigma 𝑨^{\prime} \gt 0$). With $\mathop{\mathrm{diag}}\nolimits(𝑨) = 𝟏 _ m$ fixed, $(𝑨, 𝑩)$ contains $2m^2 - m$ free real entries while symmetry of ${\Sigma \gt 0}$ provides $m(m + 1)/2$ distinct second-moment equations $\mathop{\mathrm{vech}}\nolimits(𝑨^{-1}𝑩𝑩^{\prime}𝑨^{-1\prime}) = \mathop{\mathrm{vech}}\nolimits(\Sigma)$, so the **order condition** requires at least $(2m^2 - m) - \frac{1}{2}m(m + 1) = \frac{3}{2}m(m - 1)$ independent equality restrictions (e.g., ${9}$ when $m = 3$, or $\frac{1}{2}m(m - 1)$ in a pure A-model with diagonal $𝑩$ or pure B-model with $𝑨 = 𝑰 _ m$). Three identification subtleties are essential for formal verification: (1) **Sign normalization**: because $(𝑩\boldsymbol{\Lambda})(𝑩\boldsymbol{\Lambda})^{\prime} = 𝑩𝑩^{\prime}$ for every diagonal sign matrix $\boldsymbol{\Lambda} = \mathop{\mathrm{diag}}\nolimits(\pm 1, \dots, \pm 1)$, zero restrictions alone leave $2^m$ column sign flips undetermined unless sign normalizations such as $b _ {ii} \gt 0$ ($i = 1, \dots, m$) are imposed (Lütkepohl (2005, Section 9.1.2)); (2) **Local vs. global identification**: full column rank of the Jacobian of $\mathop{\mathrm{vech}}\nolimits(𝑨^{-1}𝑩𝑩^{\prime}𝑨^{-1\prime})$ under linear constraints characterizes *local* identification (Rothenberg (1971, Theorem 6), Lütkepohl (2005, Proposition 9.3)), whereas *global* uniqueness modulo shock signs requires the stronger rank condition of Rubio-Ramírez, Waggoner, and Zha (2010, Theorem 1) (even in a pure A-model with unit diagonal, non-recursive zero restrictions satisfying the order and local rank conditions can admit multiple isolated global solutions); and (3) **Set identification via sign restrictions**: imposing fewer than $m(m - 1)/2$ zero restrictions alongside inequality sign restrictions on IRFs only *set-identifies* $𝑨^{-1}𝑩 = \mathop{\mathrm{chol}}\nolimits(\Sigma)𝑸$ over a subset of $O(m)$ (Arias, Rubio-Ramírez, and Waggoner (2018, Section 2.2)), where Bayesian posteriors remain sensitive to the Haar/rotation prior even as $n \to \infty$ (Baumeister and Hamilton (2015, Proposition 2)). Finally, for Gaussian QMLE under non-normality, concentrating out $(𝑨 _ 1, \dots, 𝑨 _ p)$ shows that maximizing the Gaussian log-likelihood over $(𝑨, 𝑩)$ minimizes $\log\det(𝑨^{-1}𝑩𝑩^{\prime}𝑨^{-1\prime}) + \mathop{\mathrm{tr}}\nolimits((𝑨^{-1}𝑩𝑩^{\prime}𝑨^{-1\prime})^{-1}\widehat{\Sigma})$, which remains consistent under fourth moments when the covariance structure is correctly specified, though its standard Fisher-information covariance requires adjustment under non-Gaussian kurtosis (Lütkepohl (2005, Section 9.3)).

**Note.** Section 15.25 Structural VARs. Source passage: Ch_15/Ch_15.md, lines 838-838, 843-879, 913-933, 944-944; manuscript p. 533-537.

**Note (references).** (1) Arias, J. E., Rubio-Ramírez, J. F. and Waggoner, D. F. (2018). "Inference based on structural vector autoregressions identified with sign and zero restrictions: Theory and applications." Econometrica 86(2), 685–720. · [DOI 10.3982/ECTA14468](https://doi.org/10.3982/ECTA14468) (2) Baumeister, C. and Hamilton, J. D. (2015). "Sign Restrictions, Structural Vector Autoregressions, and Useful Prior Information." Econometrica 83(5), 1963–1999. · [DOI 10.3982/ECTA12356](https://doi.org/10.3982/ECTA12356) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (4) Rothenberg, Thomas J. (1971): “Identification in parametric models,” *Econometrica*, 39, 577-591. · [DOI 10.2307/1913267](https://doi.org/10.2307/1913267) (5) Rubio-Ramírez, Juan F., Daniel F. Waggoner, and Tao Zha (2010): “Structural vector autoregressions: Theory of identification and algorithms for inference,” *Review of Economic Studies*, 77, 665-696. · [DOI 10.1111/j.1467-937x.2009.00578.x](https://doi.org/10.1111/j.1467-937x.2009.00578.x)

---

### Procedure (15.26 sequential IV check for SVAR identification)

**Depends on:** Definition (15.25 structural VAR with short-run restrictions and structural IRF)

**Statement.**
The coefficient matrices $𝑨$ and $𝑩$ in (15.21) are identified if they can be uniquely solved from (15.23). This is a set of $m(m+1) / 2$ unique equations so the total number of free coefficients in $𝑨$ and $𝑩$ cannot be larger than $m(m+1) / 2$, e.g., 6 when $m=3$. This is the order condition for identification. It is necessary, but not sufficient. It is easy to write down restrictions which satisfy the order condition but do not produce an identified system.

It is difficult to see if the system is identified simply by looking at the restrictions (except in the recursive case, which is relatively straightforward to identify). An intuitive way of verifying identification is to use our knowledge of instrumental variables. We can identify the equations sequentially, one at a time, or in blocks, using the metaphor of instrumental variables.

The general technique is as follows. Start by writing out the system imposing all restrictions and absorbing the diagonal elements of $𝑩$ into the shocks (so that they are still uncorrelated but have non-unit variances). For the Blanchard-Perotti (2002) example, this is

$$
    \begin{aligned}
    & e _ {1 t}=\varepsilon _ {1 t} \cr
    & e _ {2 t}=2.08 e _ {3 t}+b _ {21} \varepsilon _ {1 t}+\varepsilon _ {2 t} \cr
    & e _ {3 t}=-a _ {31} e _ {1 t}-a _ {32} e _ {2 t}+\varepsilon _ {3 t} .
    \end{aligned}
$$

Take the equations one at a time and ask if they can be estimated by instrumental variables using the excluded variables as instruments. Once an equation has been verified as identified then its shock is identified and can be used as an instrument since it is uncorrelated with the shocks in the other equations.

In this example take the equations as ordered. The first equation is identified as there are no coefficients to estimate. Thus $\varepsilon _ {1 t}$ is identified. For the second equation there is one free parameter which can be estimated by least squares of $e _ {2 t}-2.08 e _ {3 t}$ on $\varepsilon _ {1 t}$, which is valid because $\varepsilon _ {1 t}$ and $\varepsilon _ {2 t}$ are uncorrelated. This identifies the second equation and the shock $\varepsilon _ {2 t}$. The third equation has two free parameters and two endogenous regressors so we need two instruments. We can use the shocks $\varepsilon _ {1 t}$ and $\varepsilon _ {2 t}$ as they are uncorrelated with $\varepsilon _ {3 t}$ and are correlated with the variables $e _ {1 t}$ and $e _ {2 t}$. Thus this equation is identified. We deduce that the system is identified.

**Referenced equations:**

$$
    𝑨 e _ {t}=𝑩 \varepsilon _ {t} \qquad (15.21)
$$

$$
    𝑨 \Sigma 𝑨^{\prime}=𝑩 𝑩^{\prime} . \qquad (15.23)
$$

**Note (addendum).** Mathematical completion: Write the restricted system after absorbing $b _ {ii} \ne 0$ into $\widetilde{\varepsilon} _ {it} := b _ {ii}\varepsilon _ {it}$ ($\Sigma _ {\widetilde{\varepsilon}} = \mathop{\mathrm{diag}}\nolimits(\sigma _ 1^2, \dots, \sigma _ m^2) \gt 0$, fixing $b _ {ii} \gt 0$ to recover unit-variance $\varepsilon _ {it} = \widetilde{\varepsilon} _ {it}/\sqrt{\sigma _ i^2}$ without sign ambiguity). Suppose the equations can be ordered $j = 1, \dots, m$ so that equation $j$ takes the form $y _ {(j)t} = \boldsymbol{\theta} _ j^{\prime}W _ {(j)t} + \widetilde{\varepsilon} _ {jt}$, where $y _ {(j)t}$ is a known linear combination of $e _ t$, $W _ {(j)t} \in ℝ^{k _ j}$ stacks the $k _ j$ unrestricted right-hand-side variables (components of $e _ t$ and/or previously identified shocks), and $Z _ {(j)t} := (\widetilde{\varepsilon} _ {1t}, \dots, \widetilde{\varepsilon} _ {j-1,t})^{\prime} \in ℝ^{j-1}$ stacks the already-identified shocks ($k _ 1 = 0$, $k _ j \le j - 1$). Because $𝔼[Z _ {(j)t}\widetilde{\varepsilon} _ {jt}] = 𝟎$ by mutual uncorrelatedness of $\varepsilon _ t$, $\boldsymbol{\theta} _ j$ (and hence $\widetilde{\varepsilon} _ {jt} = y _ {(j)t} - \boldsymbol{\theta} _ j^{\prime}W _ {(j)t}$ and $\sigma _ j^2 = 𝔼[\widetilde{\varepsilon} _ {jt}^2] \gt 0$) is **globally uniquely identified** at step $j$ if and only if the $(j - 1) \times k _ j$ population cross-moment matrix satisfies the full-column-rank relevance condition $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {(j)t}W _ {(j)t}^{\prime}]) = k _ j$ (together with overall nonsingularity $\det 𝑨 \ne 0$). Note the scope boundary: this sequential IV algorithm applies whenever there exists a permutation of equations with $k _ j \le j - 1$ for every $j = 1, \dots, m$ (matching the triangularly ordered zero-restriction condition of Rubio-Ramírez, Waggoner, and Zha (2010, Theorem 2)), whereas fully coupled systems in which every equation has at least one free endogenous parameter ($k _ j \ge 1$ for all $j$) have no parameter-free starting equation and must be checked via the system-wide Jacobian rank condition of Lütkepohl (2005, Proposition 9.3) and global uniqueness analysis (Rubio-Ramírez, Waggoner, and Zha (2010, Theorem 1)).

**Note.** Section 15.26 Identification of Structural VARs. Source passage: Ch_15/Ch_15.md, lines 948-964; manuscript p. 537.

**Note (references).** (1) Blanchard, Olivier and Roberto Perotti (2002): “An empirical characterization of the dynamic effects of changes in government spending and taxes on output,” *Quarterly Journal of Economics*, 117, 1329-1368. · [DOI 10.1162/003355302320935043](https://doi.org/10.1162/003355302320935043) (2) Blanchard, Olivier Jean and Roberto Perotti (2002): “An empirical characterization of the dynamic effects of changes in government spending and taxes on output,” *Quarterly Journal of Economics*, 117, 1329-1368. · [DOI 10.1162/003355302320935043](https://doi.org/10.1162/003355302320935043) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (4) Rubio-Ramírez, Juan F., Daniel F. Waggoner, and Tao Zha (2010): “Structural vector autoregressions: Theory of identification and algorithms for inference,” *Review of Economic Studies*, 77, 665-696. · [DOI 10.1111/j.1467-937x.2009.00578.x](https://doi.org/10.1111/j.1467-937x.2009.00578.x)

---

### Definition (15.27 structural VAR with long-run restrictions)

**Depends on:** Definition (15.5 cumulative and long-run impulse response), Definition (15.7 p-th order vector autoregression and characteristic roots), Definition (15.9 VAR least squares estimator), Definition (15.15 plug-in VAR impulse response estimator), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.25 structural VAR with short-run restrictions and structural IRF)

**Statement.**
One important class of such structural VARs are those based on long-run restrictions. Some economic hypotheses imply restrictions on long-run impulse responses. These can provide a compelling case for identification.

An influential example of a structural VAR based on a long-run restriction is Blanchard and Quah (1989). They were interested in decomposing the effects of demand and supply shocks on output. Their hypothesis is that demand shocks are long-run neutral, meaning that the long-run impact of a demand shock on output is zero. This implies that the long-run impulse response of output with respect to demand is zero. This can be used as an identifying restriction.

The long-run structural impulse response is the cumulative sum of all impulse responses

$$
    𝑪=\sum _ {\ell=1}^{\infty} \Theta _ {\ell} 𝑩=\Theta(1) 𝑩=𝑨(1)^{-1} 𝑩 .
$$

A long-run restriction is a restriction placed on the matrix $𝑪$. Since the sum $𝑨(1)$ is identified this provides identifying information on the matrix $𝑩$.

Blanchard and Quah (1989) suggest a bivariate VAR for the first-differenced logarithm of real GDP and the unemployment rate. Blanchard-Quah assume that the structural shocks are aggregate supply and aggregate demand. They adopt the hypothesis that aggregate demand has no long-run impact on GDP. This means that the long-run impulse response matrix satisfies

$$
    𝑪=\left[\begin{array}{cc}
    c _ {11} & 0 \cr
    c _ {21} & c _ {22}
    \end{array}\right] . \qquad (15.24)
$$

Another way of thinking about this is that Blanchard-Quah label "aggregate supply" as the long-run component of GDP and label "aggregate demand" as the transitory component of GDP.

The relations $𝑪=𝑨(1)^{-1} 𝑩$ and $𝑩 𝑩^{\prime}=\Sigma$ imply

$$
    𝑪 𝑪^{\prime}=𝑨(1)^{-1} 𝑩 𝑩^{\prime} 𝑨(1)^{-1 \prime}=𝑨(1)^{-1} \Sigma 𝑨(1)^{-1 \prime} . \qquad (15.25)
$$

This is a set of $m^{2}$ equations but because the matrices are positive semi-definite there are $m(m+1) / 2$ independent equations. If the matrix $𝑪$ has $m(m+1) / 2$ free coefficients then the system is identified. This requires $m(m-1) / 2$ restrictions. In the Blanchard-Quah example, $m=2$ so one restriction is sufficient for identification.

In many applications, including Blanchard-Quah, the matrix $𝑪$ is lower triangular which permits the following elegant solution. Examining (15.25) we see that $𝑪$ is a matrix square root of $𝑨(1)^{-1} \Sigma 𝑨(1)^{-1 \prime}$, and because $𝑪$ is lower triangular it is the Cholesky decomposition. We deduce $𝑪=\mathop{\mathrm{chol}}\nolimits\left(𝑨(1)^{-1} \Sigma 𝑨(1)^{-1}\right)$.

The plug-in estimator for $𝑪$ is $\widehat{𝑪}=\mathop{\mathrm{chol}}\nolimits\left(\widehat{𝑨}(1)^{-1} \widehat{\Sigma} \widehat{𝑨}(1)^{-1}\right)$ where $\widehat{𝑨}(1)=𝑰 _ {m}-\widehat{𝑨} _ {1}-\cdots-\widehat{𝑨} _ {p}$. By construction the solution $\widehat{𝑪}$ will be lower triangular and satisfy the desired restriction.

More generally if the restrictions on $𝑪$ do not take a lower triangular form then the estimator can be found by numerically solving the system of quadratic equations

$$
    \widehat{𝑪} \widehat{𝑪}^{\prime}=\widehat{𝑨}(1)^{-1} \widehat{\Sigma} \widehat{𝑨}(1)^{-1 \prime} .
$$

In either case the estimator is $\widehat{𝑩}=\widehat{𝑨}(1) \widehat{𝑪}$ and the estimator of the structural impulse response is

$$
    \widehat{\mathop{\mathrm{SIRF}}\nolimits}(h)=\widehat{\Theta} _ {h} \widehat{𝑩}=\widehat{\Theta} _ {h} \widehat{𝑨}(1) \widehat{𝑪} .
$$

Notice that by construction the long-run impulse response is

$$
    \sum _ {\ell=1}^{\infty} \widehat{\mathop{\mathrm{SIRF}}\nolimits}(h)=\sum _ {\ell=1}^{\infty} \widehat{\Theta} _ {h} \widehat{𝑨}(1) \widehat{𝑪}=\widehat{𝑨}(1)^{-1} \widehat{𝑨}(1) \widehat{𝑪}=\widehat{𝑪}
$$

so indeed $\widehat{𝑪}$ is the estimated long-run impulse response and satisfies the desired restriction.

Long-run structural vector autoregressions can be estimated in Stata using the `svar` command using the `lreq` option. Structural impulse responses can be displayed using `irf graph sirf` and structural forecast error decompositions using `irf graph sfevd`. This Stata option does not produce asymptotic standard errors when imposing long-run restrictions so for confidence intervals bootstrapping is recommended. The same limitations for such intervals constructed in Stata hold for structural impulse response functions as the other cases discussed.

Unfortunately, a limitation of the Stata `svar` command is that it does not display cumulative structural impulse response functions. In order to display these one needs to cumulate the impulse response estimates. This can be done but then standard errors and confidence intervals are not available. This means that for serious applied work programming needs to be done outside of Stata.

**Referenced equations:**

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

$$
    e _ {t}=𝑩 \varepsilon _ {t} . \qquad (15.15)
$$

$$
    𝑩=\mathop{\mathrm{chol}}\nolimits(\Sigma) . \qquad (15.16)
$$

**Note (printed slip).** The display for the long-run structural impulse response prints $𝑪 = \sum _ {\ell=1}^{\infty} \Theta _ {\ell} 𝑩 = \Theta(1) 𝑩 = 𝑨(1)^{-1} 𝑩$, omitting the $\ell = 0$ impact term $\Theta _ 0 𝑩 = 𝑩$ from $\Theta(1) 𝑩 = \sum _ {\ell=0}^{\infty} \Theta _ {\ell} 𝑩$.

**Note (printed slip).** The Cholesky formulas print $𝑪 = \mathop{\mathrm{chol}}\nolimits(𝑨(1)^{-1} \Sigma 𝑨(1)^{-1})$ and $\widehat{𝑪} = \mathop{\mathrm{chol}}\nolimits(\widehat{𝑨}(1)^{-1} \widehat{\Sigma} \widehat{𝑨}(1)^{-1})$, omitting the transpose prime on the trailing factors $𝑨(1)^{-1 \prime}$ and $\widehat{𝑨}(1)^{-1 \prime}$ (compare equation (15.25) and the numerical calculation in Section 15.28).

**Note (printed slip).** The display verifying the long-run restriction prints $\sum _ {\ell=1}^{\infty} \widehat{\mathop{\mathrm{SIRF}}\nolimits}(h) = \sum _ {\ell=1}^{\infty} \widehat{\Theta} _ h \widehat{𝑨}(1) \widehat{𝑪}$; read summand index $\ell$ in place of $h$ and lower summation limit $\ell = 0$ in place of $\ell = 1$.

**Note (addendum).** Mathematical completion: Well-posedness of the Blanchard-Quah long-run structural representation $𝑪 = \Theta(1)𝑩 = 𝑨(1)^{-1}𝑩$ (with $\Theta(1) = \sum _ {\ell=0}^{\infty} \Theta _ {\ell}$ starting at $\ell = 0$, per the printed-slip notes) requires three population conditions (Kilian and Lütkepohl (2017, Section 10.1)): (1) **causal stationarity** $\vert r\vert \gt 1$ for all roots of $\det 𝑨(z) = 0$ (`Theorem 15.7`), ensuring both absolute convergence of $\Theta(1) = \sum _ {\ell=0}^{\infty} \Theta _ {\ell}$ and **invertibility** $\det 𝑨(1) \ne 0$ (which also requires that the transformed variables in $Y _ t$ are neither $I(1)$/cointegrated in levels without imposing VECM restrictions nor over-differenced stationary series for which $\Theta(1)$ is singular); (2) **positive definite innovation covariance** ${\Sigma \gt 0}$, which together with $\det 𝑨(1) \ne 0$ guarantees that the long-run covariance matrix $\boldsymbol{\Omega} _ {\mathrm{LR}} := 𝑨(1)^{-1}\Sigma 𝑨(1)^{-1\prime}$ is symmetric strictly positive definite ($\boldsymbol{\Omega} _ {\mathrm{LR}} \gt 0$); and (3) **sign normalization**: when $𝑪$ is restricted to be lower triangular ($m(m - 1)/2$ upper-triangular zeros), imposing strictly positive diagonal entries $c _ {ii} \gt 0$ ($i = 1, \dots, m$) uniquely identifies $𝑪 = \mathop{\mathrm{chol}}\nolimits(\boldsymbol{\Omega} _ {\mathrm{LR}})$ globally (`Definition (A.16 Cholesky decomposition)`) and recovers $𝑩 = 𝑨(1)𝑪$ (which is generally *non-triangular*). For non-triangular restrictions on $𝑪$, $m(m - 1)/2$ restrictions are only a necessary order condition, requiring local/global rank conditions and $m$ sign normalizations to eliminate the $2^m$ column sign flips $𝑪\mathop{\mathrm{diag}}\nolimits(\pm 1, \dots, \pm 1)$ (Rubio-Ramírez, Waggoner, and Zha (2010, Theorem 1)). In finite samples, $\widehat{𝑪} = \mathop{\mathrm{chol}}\nolimits(\widehat{𝑨}(1)^{-1}\widehat{\Sigma}\widehat{𝑨}(1)^{-1\prime})$ requires $\det\widehat{𝑨}(1) \ne 0$ and $\widehat{\Sigma} \gt 0$ (both holding w.p.a. 1 by `Theorem 15.9`), though near-unit-root persistence makes $\widehat{𝑨}(1)$ poorly conditioned and sensitive to finite-lag truncation (Faust and Leeper (1997)).

**Note.** Section 15.27 Long-Run Restrictions. Source passage: Ch_15/Ch_15.md, lines 989-1046; manuscript p. 538-539.

**Note (references).** (1) Blanchard, Olivier Jean and Danny Quah (1989): “The dynamic effects of aggregate demand and supply disturbances,” *American Economic Review*, 79, 655-673. · [Working-paper DOI 10.3386/w2737](https://doi.org/10.3386/w2737) (2) Faust, Jon and Eric M. Leeper (1997): “When do long-run identifying restrictions give reliable results?,” *Journal of Business and Economic Statistics*, 15, 345-353. · [DOI 10.1080/07350015.1997.10524712](https://doi.org/10.1080/07350015.1997.10524712) (3) Kilian, Lutz and Helmut Lütkepohl: (2017): *Structural Vector Autoregressive Analysis*, Cambridge University Press. · [DOI 10.1017/9781108164818](https://doi.org/10.1017/9781108164818) (4) Rubio-Ramírez, Juan F., Daniel F. Waggoner, and Tao Zha (2010): “Structural vector autoregressions: Theory of identification and algorithms for inference,” *Review of Economic Studies*, 77, 665-696. · [DOI 10.1111/j.1467-937x.2009.00578.x](https://doi.org/10.1111/j.1467-937x.2009.00578.x)

---

### Definition (15.29 proxy SVAR with external instruments)

**Depends on:** Definition (15.9 VAR least squares estimator), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.25 structural VAR with short-run restrictions and structural IRF)

**Statement.**
Structural VARs can also be identified and estimated using **external instrumental variables**. This method is also called **Proxy SVARs**. Consider the three-variable system for the innovations

$$
    e _ {1 t}+a _ {12} e _ {2 t}+a _ {13} e _ {3 t}=\varepsilon _ {1 t} \qquad (15.26)
$$

$$
    a _ {21} e _ {1 t}+e _ {2 t}=\varepsilon _ {2 t}+b _ {23} \varepsilon _ {3 t}=u _ {2 t} \qquad (15.27)
$$

$$
    a _ {31} e _ {1 t}+e _ {3 t}=b _ {32} \varepsilon _ {2 t}+\varepsilon _ {3 t}=u _ {3 t} . \qquad (15.28)
$$

In this system we have used the normalization $b _ {11}=b _ {22}=b _ {33}=1$ rather than normalizing the variances of the shocks.

Suppose we have an external instrumental variable $Z _ {t}$ which satisfies the properties

$$
    𝔼\left[Z _ {t} \varepsilon _ {1 t}\right] \neq 0 \qquad (15.29)
$$

$$
    𝔼\left[Z _ {t} \varepsilon _ {2 t}\right]=0 \qquad (15.30)
$$

$$
    𝔼\left[Z _ {t} \varepsilon _ {3 t}\right]=0 . \qquad (15.31)
$$

Equation (15.29) is the relevance condition - that the instrument and the shock $\varepsilon _ {1 t}$ are correlated. Equations (15.30)-(15.31) are the exogeneity condition - that the instrument is uncorrelated with the shocks $\varepsilon _ {2 t}$ and $\varepsilon _ {3 t}$. Identification rests on the validity of these assumptions.

Suppose $e _ {1 t}, e _ {2 t}$ and $e _ {3 t}$ were observed. Then the coefficient $a _ {21}$ in (15.27) can be estimated by instrumental variables regression of $e _ {2 t}$ on $e _ {1 t}$ using the instrumental variable $Z _ {t}$. This is valid because $Z _ {t}$ is uncorrelated with $u _ {2 t}=\varepsilon _ {2 t}+b _ {23} \varepsilon _ {3 t}$ under the assumptions (15.30)-(15.31) yet is correlated with $e _ {1 t}$ under (15.29). Given this estimator we obtain a residual $\widehat{u} _ {2 t}$. Similarly we can estimate $a _ {31}$ in (15.27) by instrumental variables regression of $e _ {3 t}$ on $e _ {1 t}$ using the instrumental variable $Z _ {t}$, obtaining a residual $\widehat{u} _ {3 t}$. We can then estimate $a _ {12}$ and $a _ {13}$ in in (15.26) by instrumental variables regression of $e _ {1 t}$ on ( $e _ {2 t}, e _ {3 t}$ ) using the instrumental variables $\left(\widehat{u} _ {2 t}, \widehat{u} _ {3 t}\right)$. The latter are valid instruments because $𝔼\left[u _ {2 t} \varepsilon _ {1 t}\right]=0$ and $𝔼\left[u _ {3 t} \varepsilon _ {1 t}\right]=0$ as the structural errors are uncorrelated, and because ( $u _ {2 t}, u _ {3 t}$ ) is correlated with ( $e _ {2 t}, e _ {3 t}$ ) by construction. This regression also produces a residual $\widehat{\varepsilon} _ {1 t}$ which is an appropriate estimator for the shock $\varepsilon _ {1 t}$.

This estimation method is not special for a three-variable system; it can be applied for any $m$. The identified coefficients are those in the first equation (15.26), the structural shock $\varepsilon _ {1 t}$, and the impacts ( $a _ {21}$ and $\alpha _ {31}$ ) of this shock on the other variables. The other shocks $\varepsilon _ {2 t}$ and $\varepsilon _ {3 t}$ are not separately identified, and their correlation structure ( $b _ {23}$ and $b _ {32}$ ) is not identified. An exception arises when $m=2$, in which case all coefficients and shocks are identified.

While $e _ {1 t}, e _ {2 t}$ and $e _ {3 t}$ are not observed we can replace their values by the residuals $\widehat{e} _ {1 t}, \widehat{e} _ {2 t}$ and $\widehat{e} _ {3 t}$ from the estimated VAR(p) model. All of the coefficient estimates are then two-step estimators with generated regressors. This affects the asymptotic distribution so conventional asymptotic standard errors should not be used. Bootstrap confidence intervals are appropriate.

The structure (15.26)-(15.28) is convenient as four coefficients can be identified. Other structures can also be used. Consider the structure

$$
    \begin{aligned}
    & e _ {1 t}=\varepsilon _ {1 t}+b _ {12} \varepsilon _ {2 t}+b _ {23} \varepsilon _ {3 t} \cr
    & e _ {2 t}=b _ {21} \varepsilon _ {1 t}+\varepsilon _ {2 t}+b _ {23} \varepsilon _ {3 t} \cr
    & e _ {3 t}=b _ {31} \varepsilon _ {1 t}+b _ {32} \varepsilon _ {2 t}+\varepsilon _ {3 t}
    \end{aligned}
$$

If the same procedure is applied we can identify the coefficients $b _ {21}$ and $b _ {31}$ and the shock $\varepsilon _ {1 t}$ but no other coefficients or shocks. In this structure the coefficients $b _ {12}$ and $b _ {23}$ cannot be separately identified because the shocks $\varepsilon _ {2 t}$ and $\varepsilon _ {3 t}$ are not separately identified.

For more details see Stock and Watson (2012) and Mertens and Ravn (2013).

**Referenced equations:**

$$
    e _ {t}=𝑩 \varepsilon _ {t} . \qquad (15.15)
$$

$$
    𝑨 e _ {t}=𝑩 \varepsilon _ {t} \qquad (15.21)
$$

**Note (printed slip).** In the instrumental variables estimation paragraph, the text prints "estimate $a _ {31}$ in (15.27)"; read "(15.28)".

**Note (printed slip).** In the identification summary for general $m$, the text prints "impacts ($a _ {21}$ and $\alpha _ {31}$)"; read $\text{"}a _ {31}$" in place of $\alpha _ {31}$.

**Note (printed slip).** In the alternative three-variable structure $e _ t = 𝑩 \varepsilon _ t$, the first equation prints $e _ {1t} = \varepsilon _ {1t} + b _ {12} \varepsilon _ {2t} + b _ {23} \varepsilon _ {3t}$ (and the following sentence repeats $b _ {23}$); read $b _ {13} \varepsilon _ {3t}$ (and $b _ {13}$) for the $(1, 3)$ coefficient.

**Note (addendum).** Mathematical completion: Formalize population identification in (15.26)-(15.31) (for general dimension $m \ge 2$ with external proxy $Z _ t \in ℝ$, $𝔼[Z _ t] = 0$ or demeaned, $𝔼[Z _ t^2] \lt \infty$, and mutually uncorrelated structural shocks $\varepsilon _ t$ with $\mathop{\mathrm{var}}\nolimits[\varepsilon _ {it}] = \sigma _ i^2 \gt 0$ and $\Sigma = 𝔼[e _ t e _ t^{\prime}] \gt 0$) as follows (Stock and Watson (2012), Mertens and Ravn (2013), Kilian and Lütkepohl (2017, Section 15.2)). Partition $e _ t = (e _ {1t}, e _ {2:m,t}^{\prime})^{\prime}$ and write (15.26)-(15.28) as $e _ {1t} + a _ {1,2:m}^{\prime}e _ {2:m,t} = \varepsilon _ {1t}$ and $a _ {2:m,1}e _ {1t} + e _ {2:m,t} = u _ {2:m,t} := 𝑩 _ {22}\varepsilon _ {2:m,t}$, so $𝑨$ has first row $(1, a _ {1,2:m}^{\prime})$ and lower block $[a _ {2:m,1}, 𝑰 _ {m-1}]$ with Schur determinant $\det 𝑨 = 1 - a _ {1,2:m}^{\prime}a _ {2:m,1}$. **Nonsingularity $\det 𝑨 \ne 0$** (and $\det 𝑩 _ {22} \ne 0$, automatic from ${\Sigma \gt 0}$) is required and yields $e _ {1t} = (\det 𝑨)^{-1}(\varepsilon _ {1t} - a _ {1,2:m}^{\prime}u _ {2:m,t})$ and $e _ {2:m,t} = -a _ {2:m,1}(\det 𝑨)^{-1}\varepsilon _ {1t} + (𝑰 _ {m-1} + (\det 𝑨)^{-1}a _ {2:m,1}a _ {1,2:m}^{\prime})u _ {2:m,t}$. Under relevance $𝔼[Z _ t \varepsilon _ {1t}] = \phi \ne 0$ (15.29) and exogeneity $𝔼[Z _ t \varepsilon _ {2:m,t}] = 𝟎$ (15.30)-(15.31), $𝔼[Z _ t u _ {2:m,t}] = 𝟎$ and $𝔼[Z _ t e _ {1t}] = (\det 𝑨)^{-1}\phi \ne 0$, so first-stage IV uniquely identifies $a _ {2:m,1} = -𝔼[Z _ t e _ {2:m,t}]/𝔼[Z _ t e _ {1t}]$ and $u _ {2:m,t} = e _ {2:m,t} + a _ {2:m,1}e _ {1t}$ (equivalently, since $e _ t = 𝑯\varepsilon _ t$ with $𝑯 = 𝑨^{-1}𝑩$, $𝔼[Z _ t e _ t] = \phi 𝒉 _ 1$ directly identifies the relative unit-effect impact vector $\widetilde{𝒉} _ 1 := 𝒉 _ 1/h _ {11} = (1, -a _ {2:m,1}^{\prime})^{\prime}$). In the second IV step, $𝔼[u _ {2:m,t}\varepsilon _ {1t}] = 𝟎$ and $𝔼[e _ {2:m,t}u _ {2:m,t}^{\prime}] = (𝑰 _ {m-1} + (\det 𝑨)^{-1}a _ {2:m,1}a _ {1,2:m}^{\prime})\mathop{\mathrm{var}}\nolimits[u _ {2:m,t}]$, whose determinant by Sylvester's determinant identity $\det(𝑰 _ {m-1} + vw^{\prime}) = 1 + w^{\prime}v$ equals $(1 + (\det 𝑨)^{-1}a _ {1,2:m}^{\prime}a _ {2:m,1})\det(\mathop{\mathrm{var}}\nolimits[u _ {2:m,t}]) = (\det 𝑨)^{-1}\det(\mathop{\mathrm{var}}\nolimits[u _ {2:m,t}]) \ne 0$, uniquely identifying $a _ {1,2:m} = -(𝔼[u _ {2:m,t}e _ {2:m,t}^{\prime}])^{-1}𝔼[u _ {2:m,t}e _ {1t}]$ and $\varepsilon _ {1t} = e _ {1t} + a _ {1,2:m}^{\prime}e _ {2:m,t}$ (with unit-standard-deviation impact vector $𝒉 _ 1\sqrt{\sigma _ 1^2} = \widetilde{𝒉} _ 1/(\widetilde{𝒉} _ 1^{\prime}\Sigma^{-1}\widetilde{𝒉} _ 1)^{1/2}$ also recoverable directly from $\Sigma$, as in Mertens and Ravn (2013)). When $\widehat{e} _ t$ replaces $e _ t$ and $Z _ t$ may be weak ($𝔼[Z _ t \varepsilon _ {1t}] = O(n^{-1/2}){}$), weak-instrument-robust Anderson-Rubin confidence sets (Montiel Olea, Stock, and Watson (2021)) and moving-block bootstraps (Jentsch and Lunsford (2019), noting wild bootstrap fails to replicate the sampling distribution of $\widehat{\Sigma}$ for unit-SD scaled proxy-SVAR IRFs) provide valid inference.

**Note.** Section 15.29 External Instruments. Source passage: Ch_15/Ch_15.md, lines 1100-1132, 1137-1153; manuscript p. 541-543.

**Note (references).** (1) Jentsch, Carsten and Kurt G. Lunsford (2019): “The dynamic effects of personal and corporate income tax changes in the United States: Comment,” *American Economic Review*, 109, 2655-2678. · [DOI 10.1257/aer.20162011](https://doi.org/10.1257/aer.20162011) (2) Kilian, Lutz and Helmut Lütkepohl: (2017): *Structural Vector Autoregressive Analysis*, Cambridge University Press. · [DOI 10.1017/9781108164818](https://doi.org/10.1017/9781108164818) (3) Mertens, Karel and Morten O. Ravn (2013): “The dynamic effects of personal and corporate income tax changes in the United States,” *American Economic Review*, 103, 1212-1247. · [DOI 10.1257/aer.103.4.1212](https://doi.org/10.1257/aer.103.4.1212) (4) Montiel Olea, José Luis, James H. Stock, and Mark W. Watson (2021): “Inference in structural vector autoregressions identified with an external instrument,” *Journal of Econometrics*, 225, 74-87. · [DOI 10.1016/j.jeconom.2020.05.014](https://doi.org/10.1016/j.jeconom.2020.05.014) (5) Stock, James H. and Mark W. Watson (2012): “Disentangling the channels of the 2007-09 recession,” *Brookings Papers on Economic Activity*, 81-135. · [DOI 10.1353/eca.2012.0005](https://doi.org/10.1353/eca.2012.0005)

---

### Definition (15.30 dynamic factor model)

**Depends on:** Definition (15.7 p-th order vector autoregression and characteristic roots)

**Statement.**
In Sections 11.13-11.16 we introduced the standard multi-factor model (11.23):

$$
    X _ {t}=\Lambda F _ {t}+u _ {t} \qquad (15.32)
$$

where $X _ {t}$ and $u _ {t}$ are $k \times 1, \Lambda$ is $k \times r$ with $r\lt k$, and $F _ {t}$ is $r \times 1$. The elements of $F _ {t}$ are called the common factors as they affect all elements of $X _ {t}$. The columns of $\Lambda$ are called the factor loadings. The variables $u _ {t}$ are called the idiosyncratic errors. It is often assumed that the elements of $X _ {t}$ have been transformed to be mean zero and have common variances.

In the time-series case it is natural to augment the model to allow for dynamic relationships. In particular we would like to allow $F _ {t}$ and $u _ {t}$ to be serially correlated. It is convenient to consider vector autoregressive models which can be written using lag operator notation as

$$
    𝑨(\mathrm{L}) F _ {t}=v _ {t} \qquad (15.33)
$$

$$
    𝑩(\mathrm{L}) u _ {t}=e _ {t} \qquad (15.34)
$$

where $𝑨(\mathrm{L})$ and $𝑩(\mathrm{L})$ are lag polynomials with $p$ and $q$ lags, respectively. Equations (15.32)-(15.33)-(15.34) together make the standard **dynamic factor model**. To simplify the model and aid identification, further restrictions are often imposed, in particular that the lag polynomial $𝑩(\mathrm{L})$ is diagonal.

Furthermore we may wish to generalize (15.32) to allow $F _ {t}$ to impact $X _ {t}$ via a distributed lag relationship. This generalization can be written as

$$
    X _ {t}=\Lambda(\mathrm{L}) F _ {t}+u _ {t} \qquad (15.35)
$$

where $\Lambda(\mathrm{L})$ is an $\ell^{th}$ order distributed lag of dimension $k \times r$. Equation (15.35), however, is not fundamentally different from (15.32). That is, if we define the stacked factor vector $\bar{F} _ {t}=\left(F _ {t}^{\prime}, F _ {t-1}^{\prime}, \ldots, F _ {t-\ell}^{\prime}\right)^{\prime}$ then (15.35) can be written in the form (15.32) with $\bar{F} _ {t}$ replacing $F _ {t}$ and the matrix $\Lambda$ replaced by $\left(\Lambda _ {1}, \Lambda _ {2}, \ldots, \Lambda _ {\ell}\right)$. Hence we will focus on the standard model (15.32)-(15.33)-(15.34).

**Referenced equations:**

$$
    X=\Lambda F+u \qquad (11.23)
$$

**Note (printed slip).** In rewriting the $\ell^{th}$-order distributed lag factor model (15.35) in the form (15.32) with $\bar{F} _ t = (F _ t^{\prime}, F _ {t-1}^{\prime}, \ldots, F _ {t-\ell}^{\prime})^{\prime}$, the loading matrix is printed as $(\Lambda _ 1, \Lambda _ 2, \ldots, \Lambda _ {\ell})$ with $\ell$ blocks; read $(\Lambda _ 0, \Lambda _ 1, \ldots, \Lambda _ {\ell})$ to match the $\ell + 1$ stacked factor blocks in $\bar{F} _ t$.

**Note (addendum).** Mathematical completion: In the dynamic factor system $X _ t = \Lambda F _ t + u _ t$, $𝑨(\mathrm{L})F _ t = v _ t$, $𝑩(\mathrm{L})u _ t = e _ t$ ($X _ t, u _ t, e _ t \in ℝ^k$, $F _ t, v _ t \in ℝ^r$ with $1 \le r \lt k$, $𝑨(z) = 𝑰 _ r - \sum _ {j=1}^p 𝑨 _ j z^j$, $𝑩(z) = 𝑰 _ k - \sum _ {j=1}^q 𝑩 _ j z^j$), existence of causal covariance-stationary factor and idiosyncratic processes requires all roots of $\det 𝑨(z) = 0$ and $\det 𝑩(z) = 0$ to lie strictly outside the unit circle ($\vert z\vert \gt 1$, `Theorem 15.7`), with white-noise innovations $(v _ t, e _ t)$ satisfying $𝔼[v _ t e _ s^{\prime}] = 𝟎$ for all $t, s \in ℤ$ so that common and idiosyncratic components are mutually orthogonal ($𝔼[F _ t u _ s^{\prime}] = 𝟎$ for all $t, s \in ℤ$). As in Chapter 11 (`Assumption 11.1`, `Theorem 11.9`), $(\Lambda, F _ t)$ is subject to rotational indeterminacy $\Lambda F _ t = (\Lambda 𝑹^{-1})(𝑹F _ t)$ for any nonsingular $𝑹 \in ℝ^{r \times r}$ (leaving $\mathop{\mathrm{span}}\nolimits(\Lambda)$ invariant while transforming $𝑨(z) \mapsto 𝑹𝑨(z)𝑹^{-1}$), requiring $r^2$ normalization restrictions (e.g., $\mathop{\mathrm{var}}\nolimits[F _ t] = 𝑰 _ r$ with diagonal positive-ordered $\Lambda^{\prime}\Lambda$, or unit lower-triangular leading $r \times r$ block of $\Lambda$) alongside diagonal or weakly cross-correlated $\Sigma _ e$ (Stock and Watson (2016)).

**Note.** Section 15.30 Dynamic Factor Models. Source passage: Ch_15/Ch_15.md, lines 1159-1185; manuscript p. 543.

**Note (references).** (1) Stock, James H. and Mark W. Watson (2016): “Factor models and structural vector autoregressions in macroeconomics,” in John B. Taylor and Harald Uhlig (editors), *Handbook of Macroeconomics*, Volume 2, Elsevier. · [DOI 10.1016/bs.hesmac.2016.04.002](https://doi.org/10.1016/bs.hesmac.2016.04.002)

---

### Definition (15.30 static form of dynamic factor model)

**Depends on:** Definition (15.30 dynamic factor model)

**Statement.**
Define the inverse lag operators $𝑫(\mathrm{L})=𝑨(\mathrm{L})^{-1}$ and $𝑪(\mathrm{L})=𝑩(\mathrm{L})^{-1}$. Then by applying $𝑪(\mathrm{L})$ to (15.32) and $𝑫(\mathrm{L})$ to (15.33) we obtain

$$
    \begin{aligned}
    𝑪(\mathrm{L}) X _ {t} & =𝑪(\mathrm{L}) \Lambda F _ {t}+𝑪(\mathrm{L}) u _ {t} \cr
    & =𝑪(\mathrm{L}) \Lambda 𝑫(\mathrm{L}) v _ {t}+e _ {t} \cr
    & =\Lambda(\mathrm{L}) v _ {t}+e _ {t}
    \end{aligned}
$$

where $\Lambda(\mathrm{L})=𝑪(\mathrm{L}) \Lambda 𝑫(\mathrm{L})$. For simplicity treat this lag polynomial as if it has $\ell$ lags. Using the same stacking trick from the previous paragraph and defining $V _ {t}=\left(v _ {t}^{\prime}, v _ {t-1}^{\prime}, \ldots, v _ {t-\ell}^{\prime}\right)^{\prime}$ we find that this model can be written as

$$
    𝑪(\mathrm{L}) X _ {t}=𝑯 V _ {t}+e _ {t} \qquad (15.36)
$$

for some $k \times r \ell$ matrix $𝑯$. This is known as the **static form** of the dynamic factor model. It shows that $X _ {t}$ can be written as a function of its own lags plus a linear function of the serially uncorrelated factors $V _ {t}$ and a serially uncorrelated error $e _ {t}$.

The static form (15.36) is convenient as factor regression can be used for estimation. The model is identical to factor regression with additional regressors as described in Section 11.15. (The additional regressors are the lagged values of $X _ {t}$.) In that section it is described how to estimate the coefficients and factors by iterating between multivariate least squares and factor regression.

To estimate the explicit dynamic model (15.32)-(15.33)-(15.34) state-space methods are convenient. For details and references see Stock and Watson (2016).

The dynamic factor model (15.32)-(15.33)-(15.34) can be estimated in Stata using `dfactor`.

**Referenced equations:**

$$
    X _ {t}=\Lambda F _ {t}+u _ {t} \qquad (15.32)
$$

$$
    𝑨(\mathrm{L}) F _ {t}=v _ {t} \qquad (15.33)
$$

$$
    𝑩(\mathrm{L}) u _ {t}=e _ {t} \qquad (15.34)
$$

**Note (printed slip).** Following (15.36), the matrix $𝑯$ multiplying $V _ t = (v _ t^{\prime}, v _ {t-1}^{\prime}, \ldots, v _ {t-\ell}^{\prime})^{\prime}$ is stated to be $k \times r\ell$; read $k \times r(\ell + 1)$ since $V _ t$ stacks $\ell + 1$ vectors of dimension $r \times 1$.

**Note (addendum).** Mathematical completion: Note a key lag-operator correction in deriving (15.36) from (15.32)-(15.34): because (15.34) already specifies $𝑩(\mathrm{L})u _ t = e _ t$ (with $𝑩(z) = 𝑰 _ k - \sum _ {j=1}^q 𝑩 _ j z^j$ a finite $q$-th order polynomial), applying $𝑪(\mathrm{L}) = 𝑩(\mathrm{L})^{-1}$ to $u _ t$ would produce $𝑩(\mathrm{L})^{-1}u _ t = 𝑩(\mathrm{L})^{-2}e _ t \ne e _ t$; instead, premultiplying (15.32) $X _ t = \Lambda F _ t + u _ t$ directly by **$𝑩(\mathrm{L})$** (and substituting $F _ t = 𝑫(\mathrm{L})v _ t$ with $𝑫(\mathrm{L}) = 𝑨(\mathrm{L})^{-1}$ under causal stability $\det 𝑨(z) \ne 0$ on $\vert z\vert \le 1$) gives $𝑩(\mathrm{L})X _ t = 𝑩(\mathrm{L})\Lambda F _ t + 𝑩(\mathrm{L})u _ t = 𝑩(\mathrm{L})\Lambda 𝑫(\mathrm{L})v _ t + e _ t$, which has finitely many ($q$) lags of $X _ t$ on the left-hand side. Furthermore, observe the distinction between two static representations (Stock and Watson (2016)): (i) in terms of the *dynamic factor innovations* $v _ t$, $𝑫(\mathrm{L}) = 𝑨(\mathrm{L})^{-1} = \sum _ {j=0}^{\infty} 𝑫 _ j \mathrm{L}^j$ is an *infinite-order* lag polynomial whenever $p \ge 1$ and $𝑨(\mathrm{L})$ is not unimodular, so truncating $𝑩(\mathrm{L})\Lambda 𝑫(\mathrm{L})$ at lag $\ell$ in (15.36) with $V _ t = (v _ t^{\prime}, \dots, v _ {t-\ell}^{\prime})^{\prime} \in ℝ^{r(\ell+1)}$ and $𝑯 \in ℝ^{k \times r(\ell+1)}$ is a finite-lag approximation (exact when $p = 0$ so $𝑫(\mathrm{L}) = 𝑰 _ r$ and $\ell = q$); whereas (ii) stacking the *factors* $\widetilde{F} _ t := (F _ t^{\prime}, F _ {t-1}^{\prime}, \dots, F _ {t-q}^{\prime})^{\prime} \in ℝ^{r(q+1)}$ gives the **exact** finite-dimensional static representation $𝑩(\mathrm{L})X _ t = \widetilde{𝑯}\widetilde{F} _ t + e _ t$ with $\widetilde{𝑯} = [\Lambda, -𝑩 _ 1\Lambda, \dots, -𝑩 _ q\Lambda] \in ℝ^{k \times r(q+1)}$ without inverting $𝑨(\mathrm{L})$.

**Note.** Section 15.30 Dynamic Factor Models. Source passage: Ch_15/Ch_15.md, lines 1187-1209; manuscript p. 543-544.

**Note (references).** (1) Stock, James H. and Mark W. Watson (2016): “Factor models and structural vector autoregressions in macroeconomics,” in John B. Taylor and Harald Uhlig (editors), *Handbook of Macroeconomics*, Volume 2, Elsevier. · [DOI 10.1016/bs.hesmac.2016.04.002](https://doi.org/10.1016/bs.hesmac.2016.04.002)

---

[Previous part](part_03.md) · End of [`ch15`](../ch15.md)
