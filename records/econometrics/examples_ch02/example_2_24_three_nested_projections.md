[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.24 three nested projections)

**Depends on:** Result (2.22 regression coefficient sub-vectors), Result (2.24 omitted variable bias)

**Statement.**
Unfortunately, the above simple characterization of omitted variable bias does not immediately carry over to more complicated settings, as discovered by Luca, Magnus, and Peracchi (2018). For example, suppose we compare three nested projections

$$
    \begin{aligned}
    & Y=X _ {1}^{\prime} \gamma _ {1}+u _ {1} \cr
    & Y=X _ {1}^{\prime} \delta _ {1}+X _ {2}^{\prime} \delta _ {2}+u _ {2} \cr
    & Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+X _ {3}^{\prime} \beta _ {3}+e .
    \end{aligned}
$$

We can call them short, medium, and long regressions. Suppose that the parameter of interest is $\beta _ {1}$ in the long regression. We are interested in the consequences of omitting $X _ {3}$ when estimating the medium regression, and of omitting both $X _ {2}$ and $X _ {3}$ when estimating the short regression. In particular we are interested in the question: Is it better to estimate the short or medium regression, given that both omit $X _ {3}$ ? Intuition suggests that the medium regression should be "less biased" but it is worth investigating in greater detail. By similar calculations to those above, we find that

$$
    \begin{aligned}
    & \gamma _ {1}=\beta _ {1}+\Gamma _ {12} \beta _ {2}+\Gamma _ {13} \beta _ {3} \cr
    & \delta _ {1}=\beta _ {1}+\Gamma _ {13 \cdot 2} \beta _ {3}
    \end{aligned}
$$

where $\Gamma _ {13 \cdot 2}=𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {13 \cdot 2}$ using the notation from Section 2.22.

We see that the bias in the short regression coefficient is $\Gamma _ {12} \beta _ {2}+\Gamma _ {13} \beta _ {3}$ which depends on both $\beta _ {2}$ and $\beta _ {3}$, while that for the medium regression coefficient is $\Gamma _ {13 \cdot 2} \beta _ {3}$ which only depends on $\beta _ {3}$. So the bias for the medium regression is less complicated and intuitively seems more likely to be smaller than that of the short regression. However it is impossible to strictly rank the two. It is quite possible that $\gamma _ {1}$ is less biased than $\delta _ {1}$. Thus as a general rule it is unknown if estimation of the medium regression will be less biased than estimation of the short regression.

**Note (addendum).** Mathematical completion (omitted derivations of short/medium bias formulas and explicit collider counterexample): Assume `Assumption 2.1` holds for $(X _ {1}^{\prime}, X _ {2}^{\prime}, X _ {3}^{\prime})^{\prime}$. (1) *Derivations*: Projecting $Y = X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + X _ {3}^{\prime}\beta _ {3} + e$ ($𝔼[X _ {j}e] = 0$, $j = 1, 2, 3$) onto $X _ {1}$ directly gives $\gamma _ {1} = 𝑸 _ {11}^{-1}𝔼[X _ {1}(X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + X _ {3}^{\prime}\beta _ {3} + e)] = \beta _ {1} + \Gamma _ {12}\beta _ {2} + \Gamma _ {13}\beta _ {3}$ where $\Gamma _ {1j} := 𝑸 _ {11}^{-1}𝑸 _ {1j}$. For the medium projection onto $(X _ {1}^{\prime}, X _ {2}^{\prime})^{\prime}$, let $U _ {1} := X _ {1} - 𝑸 _ {12}𝑸 _ {22}^{-1}X _ {2}$ be the projection residual of $X _ {1}$ on $X _ {2}$, which satisfies $𝔼[U _ {1}X _ {2}^{\prime}] = 𝟎$, $𝔼[U _ {1}U _ {1}^{\prime}] = 𝑸 _ {11 \cdot 2} \gt 0$, $𝔼[U _ {1}e] = 0$, and $𝔼[U _ {1}X _ {3}^{\prime}] = 𝑸 _ {13} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {23} =: 𝑸 _ {13 \cdot 2}$; by the multivariate FWL formula (`Result (2.23 coefficient decomposition)`), $\delta _ {1} = 𝑸 _ {11 \cdot 2}^{-1}𝔼[U _ {1}Y] = 𝑸 _ {11 \cdot 2}^{-1}𝔼[U _ {1}(X _ {1}^{\prime}\beta _ {1} + X _ {2}^{\prime}\beta _ {2} + X _ {3}^{\prime}\beta _ {3} + e)] = \beta _ {1} + 𝑸 _ {11 \cdot 2}^{-1}𝑸 _ {13 \cdot 2}\beta _ {3} = \beta _ {1} + \Gamma _ {13 \cdot 2}\beta _ {3}$. (2) *Explicit witness where the medium regression is strictly more biased than the short regression* (cf. Luca, Magnus, and Peracchi (2018)): Let $Z _ {1}, Z _ {2}, Z _ {3} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, set scalar $X _ {1} = Z _ {1} + Z _ {2}$, collider $X _ {2} = Z _ {1} + Z _ {3}$, omitted variable $X _ {3} = Z _ {3}$, and $Y = X _ {1}\beta _ {1} + X _ {3}$ ($\beta _ {2} = 0$, $\beta _ {3} = 1$, $e = 0$). Since $𝔼[X _ {1}X _ {3}] = 0$ ($\Gamma _ {13} = 0$) and $\beta _ {2} = 0$, the short regression has *zero* bias ($\gamma _ {1} = \beta _ {1}$), whereas $Q _ {11} = Q _ {22} = 2$ and $Q _ {12} = Q _ {23} = 1$ give $Q _ {11 \cdot 2} = 3/2$, $Q _ {13 \cdot 2} = 0 - 1 \cdot (1/2) \cdot 1 = -1/2$, and $\Gamma _ {13 \cdot 2} = -1/3$, so controlling for $X _ {2}$ induces nonzero collider bias $\delta _ {1} - \beta _ {1} = -1/3 \ne 0$.

**Note.** Section 2.24 Omitted Variable Bias. Source passage: Ch_02/Ch_02.md, lines 1453-1474; manuscript p. 43-44.

**Note (references).** (1) De Luca, Giuseppe, Jan R. Magnus, and Franco Peracchi (2018): “Balanced variable addition in linear models” *Journal of Economic Surveys*, 32, 1183-1200. · [DOI 10.1111/joes.12245](https://doi.org/10.1111/joes.12245)
