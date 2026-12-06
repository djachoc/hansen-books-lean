[Econometrics: records](../README.md) / [`ch15`](README.md)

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
