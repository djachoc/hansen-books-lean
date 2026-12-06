[Econometrics: records](../README.md) / [`ch15`](README.md)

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
