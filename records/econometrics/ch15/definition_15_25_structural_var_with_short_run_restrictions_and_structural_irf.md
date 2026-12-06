[Econometrics: records](../README.md) / [`ch15`](README.md)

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
