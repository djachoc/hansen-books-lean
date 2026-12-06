[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.9 exclusion restriction variances)

**Depends on:** Definition (8.1 exclusion restriction), Result (8.3 CLS under an exclusion restriction), Definition (8.8 efficient minimum distance estimator), Theorem 8.8, Theorem 8.9, Exercise 8.16

**Regime.** i.i.d. observations, finite fourth moments of the outcome and regressors, positive definite regressor second moment, a valid exclusion restriction, inherited: Theorems 8.8 and 8.9

**Delivers.** The partitioned OLS, CLS and EMD variances and the explicit EMD estimate of the retained coefficients.

**Statement.**
We return to the example of estimation with a simple exclusion restriction. The model is

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e
$$

with the exclusion restriction $\beta _ {2}=0$. We have introduced three estimators of $\beta _ {1}$. The first is unconstrained least squares applied to (8.10) which can be written as $\widehat{\beta} _ {1}=\widehat{𝑸} _ {11 \cdot 2}^{-1} \widehat{𝑸} _ {1 Y \cdot 2}$. From Theorem 7.25 and equation (7.14) its asymptotic variance is

$$
    \mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {1}\right]=𝑸 _ {11 \cdot 2}^{-1}\left(\Omega _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {21}-\Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1} .
$$

The second estimator of $\beta _ {1}$ is CLS, which can be written as $\widetilde{\beta} _ {1}=\widehat{𝑸} _ {11}^{-1} \widehat{𝑸} _ {1 Y}$. Its asymptotic variance can be deduced from Theorem 8.8, but it is simpler to apply the CLT directly to show that

$$
    \mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {1}\right]=𝑸 _ {11}^{-1} \Omega _ {11} 𝑸 _ {11}^{-1} . \qquad (8.29)
$$

The third estimator of $\beta _ {1}$ is efficient minimum distance. Applying (8.25), it equals

$$
    \bar{\beta} _ {1}=\widehat{\beta} _ {1}-\widehat{𝑽} _ {12} \widehat{𝑽} _ {22}^{-1} \widehat{\beta} _ {2} \qquad (8.30)
$$

where we have partitioned

$$
    \widehat{𝑽} _ {\beta}=\left[\begin{array}{ll}
    \widehat{𝑽} _ {11} & \widehat{𝑽} _ {12} \cr
    \widehat{𝑽} _ {21} & \widehat{𝑽} _ {22}
    \end{array}\right] .
$$

From Theorem 8.9 its asymptotic variance is

$$
    \mathop{\mathrm{avar}}\nolimits\left[\bar{\beta} _ {1}\right]=𝑽 _ {11}-𝑽 _ {12} 𝑽 _ {22}^{-1} 𝑽 _ {21} . \qquad (8.31)
$$

**Referenced equations:**

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e, \qquad (8.10)
$$

$$
    \begin{aligned}
    & 𝑽 _ {11}=𝑸 _ {11 \cdot 2}^{-1}\left(\Omega _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {21}-\Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1}  \qquad (7.14)
    \end{aligned}
$$

$$
    \widetilde{\beta} _ {\mathrm{emd}}=\widehat{\beta}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\beta} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.25)
$$

**Proof.** Not proved in source. The book says: "See Exercise 8.16 to verify equations (8.29), (8.30), and (8.31)."

**Note (printed slip).** The text cites “Theorem 7.25 and equation (7.14)”, but Chapter 7 ends at Theorem 7.17; Theorem 7.3 gives the joint asymptotic variance of OLS and equation (7.14) gives its upper-left block.

**Note (addendum).** Mathematical completion (omitted derivations of (8.29)–(8.31)): Assume `Assumption 7.2` and $\beta _ {2} = 0$ (`Assumption 8.1` with $𝑹 = (0 _ {k _ {2} \times k _ {1}}, 𝑰 _ {k _ {2}})^{\prime}$ and $𝒄 = 0$), and for (8.30)–(8.31) assume $𝑽 _ {22} \gt 0$ (guaranteed by ${\Omega \gt 0}$) and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$. (1) *Equation (8.29)*: Under $\beta _ {2} = 0$, $Y _ {i} = X _ {1i}^{\prime}\beta _ {1} + e _ {i}$ satisfies $𝔼[X _ {1i}e _ {i}] = 0$ with $𝑸 _ {11} \gt 0$ (leading principal submatrix of $𝑸 _ {XX} \gt 0$, Horn and Johnson (2012, Observation 7.1.2)) and $\Omega _ {11} = 𝔼[X _ {1}X _ {1}^{\prime}e^{2}] \lt \infty$, so applying `Theorem 7.3` directly to $(Y _ {i}, X _ {1i})$ yields $\sqrt{n}(\widetilde{\beta} _ {1} - \beta _ {1}) = \widehat{𝑸} _ {11}^{-1}(n^{-1/2}\sum _ {i=1}^{n}X _ {1i}e _ {i}) \xrightarrow{d} \mathrm{N}(0, 𝑸 _ {11}^{-1}\Omega _ {11}𝑸 _ {11}^{-1})$ (equivalently, in `Theorem 8.8`, the top $k _ {1} \times k$ block of $(𝑰 _ {k} - 𝑸 _ {XX}^{-1}𝑹(𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹)^{-1}𝑹^{\prime})𝑸 _ {XX}^{-1}$ simplifies via (2.43) to $[𝑰 _ {k _ {1}}, 𝑸 _ {11}^{-1}𝑸 _ {12}]𝑸 _ {X X}^{-1} = [𝑸 _ {11}^{-1}, 0]$, giving $[𝑽 _ {\mathrm{cls}}] _ {11} = 𝑸 _ {11}^{-1}\Omega _ {11}𝑸 _ {11}^{-1}$). (2) *Equation (8.30)*: With $𝑹 = (0 _ {k _ {2} \times k _ {1}}, 𝑰 _ {k _ {2}})^{\prime}$ and $𝒄 = 0$, we have $𝑹^{\prime}\widehat{\beta} = \widehat{\beta} _ {2}$, $𝑹^{\prime}\widehat{𝑽} _ {\beta}𝑹 = \widehat{𝑽} _ {22}$, and $\widehat{𝑽} _ {\beta}𝑹 = (\widehat{𝑽} _ {12}^{\prime}, \widehat{𝑽} _ {22})^{\prime}$; substituting into (8.25) gives $\widetilde{\beta} _ {\mathrm{emd}} = (\widehat{\beta} _ {1}^{\prime}, \widehat{\beta} _ {2}^{\prime})^{\prime} - (\widehat{𝑽} _ {12}^{\prime}, \widehat{𝑽} _ {22})^{\prime}\widehat{𝑽} _ {22}^{-1}\widehat{\beta} _ {2} = ((\widehat{\beta} _ {1} - \widehat{𝑽} _ {12}\widehat{𝑽} _ {22}^{-1}\widehat{\beta} _ {2})^{\prime}, 0^{\prime})^{\prime}$, whose first block is $\bar{\beta} _ {1}$ in (8.30). (3) *Equation (8.31)*: Evaluating (8.26) at $𝑹 = (0 _ {k _ {2} \times k _ {1}}, 𝑰 _ {k _ {2}})^{\prime}$ yields $𝑽 _ {\beta,\mathrm{emd}} = \bigl[\substack{𝑽 _ {11} - 𝑽 _ {12}𝑽 _ {22}^{-1}𝑽 _ {21}\cr 0}\mkern4mu \substack{0\cr 0}\bigr]$, whose $(1,1)$ block is the Schur complement (8.31) (which under homoskedasticity $𝑽 _ {\beta} = \sigma^{2}𝑸 _ {XX}^{-1}$ equals $\sigma^{2}(𝑸^{11} - 𝑸^{12}(𝑸^{22})^{-1}𝑸^{21}) = \sigma^{2}𝑸 _ {11}^{-1} = \mathop{\mathrm{avar}}\nolimits[\widetilde{\beta} _ {1}]$).

**Note.** The book defers the proof to Exercise 8.16, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.9 Exclusion Restriction Revisited. Source passage: Ch_08/Ch_08.md, lines 529-566; manuscript p. 206-207.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L1105-L1441)
