[Econometrics: records](../README.md) / [`ch07`](../ch07.md) / part 2 of 5

### Result (7.3 covariance simplification)

**Depends on:** Definition (7.3 asymptotic covariance matrix and sandwich form), Definition (7.3 homoskedastic asymptotic covariance matrix)

**Regime.** Linear projection with zero covariance between the regressor outer product and squared error, as in (7.10).

**Delivers.** Equality between the sandwich covariance and the homoskedastic covariance formula under the stated orthogonality.

**Statement.**
Condition (7.10) holds in the homoskedastic linear regression model but is somewhat broader. Under (7.10) the asymptotic variance formulae simplify as

$$
    \begin{aligned}
    \Omega & =𝔼\left[X X^{\prime}\right] 𝔼\left[e^{2}\right]=𝑸 _ {X X} \sigma^{2} \cr
    𝑽 _ {\beta} & =𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}=𝑸 _ {X X}^{-1} \sigma^{2} \equiv 𝑽 _ {\beta}^{0} . \qquad (7.11)
    \end{aligned}
$$

When (7.10) is true then $𝑽 _ {\beta}=𝑽 _ {\beta}^{0}$, otherwise $𝑽 _ {\beta} \neq 𝑽 _ {\beta}^{0}$.

**Proof.**
There is a special case where $\Omega$ and $𝑽 _ {\beta}$ simplify. Suppose that

$$
    \mathop{\mathrm{cov}}\nolimits\left(X X^{\prime}, e^{2}\right)=0 . \qquad (7.10)
$$

Condition (7.10) holds in the homoskedastic linear regression model but is somewhat broader. Under (7.10) the asymptotic variance formulae simplify as

$$
    \begin{aligned}
    \Omega & =𝔼\left[X X^{\prime}\right] 𝔼\left[e^{2}\right]=𝑸 _ {X X} \sigma^{2} \cr
    𝑽 _ {\beta} & =𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}=𝑸 _ {X X}^{-1} \sigma^{2} \equiv 𝑽 _ {\beta}^{0} . \qquad (7.11)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assume $𝔼\Vert X\Vert^{2} \lt \infty$, $\sigma^{2} := 𝔼[e^{2}] \lt \infty$, $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$, and $𝑸 _ {XX} \gt 0$. In (7.10), $\mathop{\mathrm{cov}}\nolimits(XX', e^{2}) = 0$ means $\mathop{\mathrm{cov}}\nolimits(X _ {j}X _ {\ell}, e^{2}) = 𝔼[X _ {j}X _ {\ell}e^{2}] - 𝔼[X _ {j}X _ {\ell}]𝔼[e^{2}] = 0$ for all $1 \le j, \ell \le k$, i.e., $\Omega - 𝑸 _ {XX}\sigma^{2} = 0$. To prove the unproved converse assertion ("otherwise $𝑽 _ {\beta} \ne 𝑽 _ {\beta}^{0}$"), write $𝑽 _ {\beta} - 𝑽 _ {\beta}^{0} = 𝑸 _ {XX}^{-1}(\Omega - 𝑸 _ {XX}\sigma^{2})𝑸 _ {XX}^{-1}$; since $𝑸 _ {X X}$ is nonsingular, $𝑽 _ {\beta} = 𝑽 _ {\beta}^{0}$ implies $\Omega - 𝑸 _ {XX}\sigma^{2} = 𝑸 _ {XX}(𝑽 _ {\beta} - 𝑽 _ {\beta}^{0})𝑸 _ {XX} = 0$, recovering (7.10). Conditional homoskedasticity $𝔼[e^{2} \mid X] = \sigma^{2}$ a.s. implies (7.10) via $𝔼[XX'e^{2}] = 𝔼[XX'𝔼[e^{2} \mid X]] = 𝑸 _ {XX}\sigma^{2}$, whereas (7.10) is strictly broader: for $k = 1$, $X \sim \mathrm{N}(0, 1)$, and $e \mid X \sim \mathrm{N}(0, 1 + \frac{1}{2}\sin X)$, oddness of $x^{2}\sin x$ gives $𝔼[X^{2}e^{2}] = 1 = 𝔼[X^{2}]𝔼[e^{2}]$ despite nonconstant conditional variance $𝔼[e^{2} \mid X]$.

**Note.** The preceding covariance condition allows the expectation in the middle of the sandwich to factor, as shown in the two-line display. Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 231-238, 241-241; proof lines 225-238; manuscript p. 167.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1333-L1414). Also: [`result_7_3_covariance_simplification_algebraic`](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1416-L1437), [`result_7_3_covariance_simplification_of_memLp_two`](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1439-L1496)

---

### Definition (7.3 homoskedastic asymptotic covariance matrix)

**Depends on:** Definition (7.2 OLS sample moments)

**Statement.**
In (7.11) we define $𝑽 _ {\beta}^{0}=𝑸 _ {X X}^{-1} \sigma^{2}$ whether (7.10) is true or false.

We call $𝑽 _ {\beta}^{0}$ the **homoskedastic asymptotic covariance matrix**.

**Referenced equations:**

$$
    \begin{aligned}
    \Omega & =𝔼\left[X X^{\prime}\right] 𝔼\left[e^{2}\right]=𝑸 _ {X X} \sigma^{2} \cr
    𝑽 _ {\beta} & =𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1}=𝑸 _ {X X}^{-1} \sigma^{2} \equiv 𝑽 _ {\beta}^{0} . \qquad (7.11)
    \end{aligned}
$$

$$
    \mathop{\mathrm{cov}}\nolimits\left(X X^{\prime}, e^{2}\right)=0 . \qquad (7.10)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $𝑽 _ {\beta}^{0} = 𝑸 _ {XX}^{-1}\sigma^{2}$ requires only `Assumption 7.1` ($𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝑸 _ {XX} \gt 0$, so $\sigma^{2} = 𝔼[e^{2}] \in [0, \infty)$ is finite without fourth-moment assumptions). Because $𝑸 _ {XX}^{-1} \gt 0$, $𝑽 _ {\beta}^{0}$ is symmetric positive semidefinite for $\sigma^{2} \ge 0$ and strictly positive definite if and only if $\sigma^{2} \gt 0$ ($ℙ(e = 0) \lt 1$); when (7.10) fails, $𝑽 _ {\beta} - 𝑽 _ {\beta}^{0}$ may be positive definite, negative definite, or indefinite depending on the sign of $\mathop{\mathrm{cov}}\nolimits(XX', e^{2})$.

**Note.** Section 7.3 Asymptotic Normality. Source passage: Ch_07/Ch_07.md, lines 240-240, 242-242; manuscript p. 167.

---

### Result (7.4 correlation of two slope estimators)

**Depends on:** Definition (7.3 homoskedastic asymptotic covariance matrix), Theorem 7.3

**Regime.** Two mean-zero, unit-variance regressors with correlation ρ, no intercept and homoskedastic errors.

**Delivers.** Opposite signs for regressor correlation and slope-estimator correlation.

**Statement.**
Thus if $X _ {1}$ and $X _ {2}$ are positively correlated $(\rho\gt0)$ then $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ are negatively correlated (and vice-versa).

**Proof.**
Theorem 7.3 gives the joint asymptotic distribution of the coefficient estimators. We can use the result to study the covariance between the coefficient estimators. For simplicity, take the case of two regressors, no intercept, and homoskedastic error. Assume the regressors are mean zero, variance one, with correlation $\rho$. Then using the formula for inversion of a ${2 \times 2}$ matrix,

$$
    𝑽 _ {\beta}^{0}=\sigma^{2} 𝑸 _ {X X}^{-1}=\frac{\sigma^{2}}{1-\rho^{2}}\left[\begin{array}{cc}
    1 & -\rho \cr
    -\rho & 1
    \end{array}\right] .
$$

**Note (addendum).** Mathematical completion: Requires `Assumption 7.2` (or `Assumption 7.1` with $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$), $𝔼[X _ {1}] = 𝔼[X _ {2}] = 0$, $\mathop{\mathrm{var}}\nolimits[X _ {1}] = \mathop{\mathrm{var}}\nolimits[X _ {2}] = 1$, strict non-collinearity $\rho = 𝔼[X _ {1}X _ {2}] \in (-1, 1)$ (so $\det 𝑸 _ {XX} = 1 - \rho^{2} \gt 0$; at $\rho = \pm 1$, $𝑸 _ {X X}$ is singular), condition (7.10) $\mathop{\mathrm{cov}}\nolimits(XX', e^{2}) = 0$, and strict error-variance positivity $\sigma^{2} = 𝔼[e^{2}] \gt 0$ (if $\sigma^{2} = 0$, $𝑽 _ {\beta}^{0} = 0$ and correlation ${0}/0$ is undefined). Under these conditions, the asymptotic distribution $(Z _ {1}, Z _ {2})' \sim \mathrm{N}(0, 𝑽 _ {\beta}^{0})$ of $\sqrt{n}(\widehat{\beta} - \beta)$ has correlation $\mathop{\mathrm{corr}}\nolimits(Z _ {1}, Z _ {2}) = \frac{-\rho\sigma^{2}/(1 - \rho^{2})}{\sigma^{2}/(1 - \rho^{2})} = -\rho$, which has strictly opposite sign to $\rho$ whenever $\rho \in (-1, 1) \setminus \lbrace0\rbrace$ (here "negatively correlated" refers to asymptotic correlation; under homoskedastic CEF errors the conditional correlation $\mathop{\mathrm{corr}}\nolimits(\widehat{\beta} _ {1}, \widehat{\beta} _ {2} \mid 𝑿) = -\sum _ {i=1}^{n} X _ {1i}X _ {2i}/(\sum _ {i=1}^{n} X _ {1i}^{2}\sum _ {i=1}^{n} X _ {2i}^{2})^{1/2}$ has the sign opposite to the sample cross moment $\sum _ {i=1}^{n} X _ {1i}X _ {2i}$, which equals $-\mathop{\mathrm{sign}}\nolimits(\rho)$ only with probability approaching one).

**Note.** Section 7.4 obtains the sign by explicitly inverting the two-by-two regressor moment matrix. Section 7.4 Joint Distribution. Source passage: Ch_07/Ch_07.md, lines 273-273; proof lines 264-271; manuscript p. 168.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1500-L1536)

---

### Result (7.4 homoskedastic block covariance)

**Depends on:** Definition (7.3 homoskedastic asymptotic covariance matrix)

**Regime.** Homoskedastic model with partitioned regressors and the inverses in the displayed block formula.

**Delivers.** Cross-block covariance formula from inversion of the partitioned regressor moment matrix.

**Statement.**
Thus when the error is homoskedastic

$$
    \mathop{\mathrm{cov}}\nolimits\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)=-\sigma^{2} 𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {12} 𝑸 _ {22}^{-1}
$$

which is a matrix generalization of the two-regressor case.

**Referenced equations:**

$$
    𝑸 _ {X X}^{-1}=\left[\begin{array}{ll}
    𝑸 _ {11} & 𝑸 _ {12} \cr
    𝑸 _ {21} & 𝑸 _ {22}
    \end{array}\right]^{-1} \stackrel{\text { def }}{=}\left[\begin{array}{ll}
    𝑸^{11} & 𝑸^{12} \cr
    𝑸^{21} & 𝑸^{22}
    \end{array}\right]=\left[\begin{array}{cc}
    𝑸 _ {11 \cdot 2}^{-1} & -𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {12} 𝑸 _ {22}^{-1} \cr
    -𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {21} 𝑸 _ {11}^{-1} & 𝑸 _ {22 \cdot 1}^{-1}
    \end{array}\right] \qquad (2.43)
$$

**Proof.**
We can extend the above analysis to study the covariance between coefficient sub-vectors. For example, partitioning $X^{\prime}=\left(X _ {1}^{\prime}, X _ {2}^{\prime}\right)$ and $\beta^{\prime}=\left(\beta _ {1}^{\prime}, \beta _ {2}^{\prime}\right)$, we can write the general model as

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e
$$

and the coefficient estimates as $\widehat{\beta}^{\prime}=\left(\widehat{\beta} _ {1}^{\prime}, \widehat{\beta} _ {2}^{\prime}\right)$. Make the partitions

$$
    𝑸 _ {X X}=\left[\begin{array}{ll}
    𝑸 _ {11} & 𝑸 _ {12} \cr
    𝑸 _ {21} & 𝑸 _ {22}
    \end{array}\right], \quad \Omega=\left[\begin{array}{ll}
    \Omega _ {11} & \Omega _ {12} \cr
    \Omega _ {21} & \Omega _ {22}
    \end{array}\right] .
$$

From (2.43)

$$
    𝑸 _ {X X}^{-1}=\left[\begin{array}{cc}
    𝑸 _ {11 \cdot 2}^{-1} & -𝑸 _ {11 \cdot 2}^{-1} 𝑸 _ {12} 𝑸 _ {22}^{-1} \cr
    -𝑸 _ {22 \cdot 1}^{-1} 𝑸 _ {21} 𝑸 _ {11}^{-1} & 𝑸 _ {22 \cdot 1}^{-1}
    \end{array}\right]
$$

where $𝑸 _ {11 \cdot 2}=𝑸 _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}$ and $𝑸 _ {22 \cdot 1}=𝑸 _ {22}-𝑸 _ {21} 𝑸 _ {11}^{-1} 𝑸 _ {12}$.

**Note (addendum).** The display writes cov(β̂₁, β̂₂) = −σ² Q₁₁·₂⁻¹ Q₁₂ Q₂₂⁻¹. The right-hand side is the off-diagonal block of the homoskedastic asymptotic covariance matrix V⁰_β = σ² Q_XX⁻¹, so it is the asymptotic covariance of √n(β̂₁ − β₁) and √n(β̂₂ − β₂). It is not the finite-sample covariance of the two estimators; the approximation to that is this expression divided by n.

**Note (addendum).** Mathematical completion: Partition $X = (X _ {1}', X _ {2}')' \in ℝ^{k _ {1}+k _ {2}}$ ($k _ {1}, k _ {2} \ge 1$, $k _ {1} + k _ {2} = k$) under `Assumption 7.2` and condition (7.10) $\mathop{\mathrm{cov}}\nolimits(XX', e^{2}) = 0$. Because $𝑸 _ {XX} \gt 0$, both principal submatrices satisfy $𝑸 _ {11} \gt 0$ and $𝑸 _ {22} \gt 0$ (Horn and Johnson (2012, Observation 7.1.2)), and the Aitken block congruence $\bigl[\substack{𝑰 _ {k _ {1}}\cr 0}\mkern4mu \substack{-𝑸 _ {12}𝑸 _ {22}^{-1}\cr 𝑰 _ {k _ {2}}}\bigr]𝑸 _ {XX}\bigl[\substack{𝑰 _ {k _ {1}}\cr -𝑸 _ {22}^{-1}𝑸 _ {21}}\mkern4mu \substack{0\cr 𝑰 _ {k _ {2}}}\bigr] = \bigl[\substack{𝑸 _ {11 \cdot 2}\cr 0}\mkern4mu \substack{0\cr 𝑸 _ {22}}\bigr]$ (together with its symmetric counterpart) proves that both Schur complements $𝑸 _ {11 \cdot 2} = 𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21} \gt 0$ and $𝑸 _ {22 \cdot 1} = 𝑸 _ {22} - 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {12} \gt 0$ are invertible (`Theorem A.4`; Horn and Johnson (2012, Theorem 7.7.7)). Inverting the block factorization yields (2.43), and multiplying its $(1, 2)$ block by $\sigma^{2}$ via `Result (7.3 covariance simplification)` gives $[𝑽 _ {\beta}^{0}] _ {12} = -\sigma^{2}𝑸 _ {11 \cdot 2}^{-1}𝑸 _ {12}𝑸 _ {22}^{-1} = -\sigma^{2}𝑸 _ {11}^{-1}𝑸 _ {12}𝑸 _ {22 \cdot 1}^{-1}$.

**Note.** Section 7.4 partitions the model and the moment matrices, then substitutes the off-diagonal block of the inverse. The display concerns asymptotic covariance in the section’s partitioned model. Section 7.4 Joint Distribution. Source passage: Ch_07/Ch_07.md, lines 341-347; proof lines 313-340; manuscript p. 170.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1583-L1603). Also: [`result_7_4_homoskedastic_block_covariance_alt`](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1605-L1627)

---

### Result (7.4 partitioned sandwich covariance)

**Depends on:** Definition (7.3 asymptotic covariance matrix and sandwich form), Exercise 7.5, Definition (7.2 OLS sample moments)

**Regime.** Linear projection, partitioned regressors and nonsingular blocks in the displayed inverses.

**Delivers.** Algebraic formulas for the blocks of the asymptotic covariance matrix.

**Statement.**
In general you can show that (Exercise 7.5)

$$
    𝑽 _ {\boldsymbol{\beta}}=\left[\begin{array}{ll}
    𝑽 _ {11} & 𝑽 _ {12} \cr
    𝑽 _ {21} & 𝑽 _ {22}
    \end{array}\right] \qquad (7.13)
$$

where

$$
    \begin{aligned}
    & 𝑽 _ {11}=𝑸 _ {11 \cdot 2}^{-1}\left(\Omega _ {11}-𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {21}-\Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {12} 𝑸 _ {22}^{-1} \Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1}  \qquad (7.14)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝑽 _ {21}=𝑸 _ {22 \cdot 1}^{-1}\left(\Omega _ {21}-𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {11}-\Omega _ {22} 𝑸 _ {22}^{-1} 𝑸 _ {21}+𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {12} 𝑸 _ {22}^{-1} 𝑸 _ {21}\right) 𝑸 _ {11 \cdot 2}^{-1}  \qquad (7.15)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝑽 _ {22}=𝑸 _ {22 \cdot 1}^{-1}\left(\Omega _ {22}-𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {12}-\Omega _ {21} 𝑸 _ {11}^{-1} 𝑸 _ {12}+𝑸 _ {21} 𝑸 _ {11}^{-1} \Omega _ {11} 𝑸 _ {11}^{-1} 𝑸 _ {12}\right) 𝑸 _ {22 \cdot 1}^{-1} . \qquad (7.16)
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "In general you can show that (Exercise 7.5)"

**Note (addendum).** Mathematical completion (omitted proof of (7.13)–(7.16) and Frisch–Waugh–Lovell representation): Assume conformal partitions of symmetric $𝑸 _ {XX} \gt 0$ and symmetric ${\Omega \ge 0}$ on $ℝ^{k _ {1}+k _ {2}}$ ($k _ {1}, k _ {2} \ge 1$). From $𝑸 _ {22 \cdot 1}𝑸 _ {22}^{-1}𝑸 _ {21} = (𝑸 _ {22} - 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {12})𝑸 _ {22}^{-1}𝑸 _ {21} = 𝑸 _ {21}𝑸 _ {11}^{-1}(𝑸 _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}𝑸 _ {21}) = 𝑸 _ {21}𝑸 _ {11}^{-1}𝑸 _ {11 \cdot 2}$, left-multiplying by $𝑸 _ {22 \cdot 1}^{-1}$ and right-multiplying by $𝑸 _ {11 \cdot 2}^{-1}$ gives the push-through identity $𝑸 _ {22}^{-1}𝑸 _ {21}𝑸 _ {11 \cdot 2}^{-1} = 𝑸 _ {22 \cdot 1}^{-1}𝑸 _ {21}𝑸 _ {11}^{-1}$ (confirming symmetry $(𝑸^{12})' = 𝑸^{21}$ in (2.43)). Hence the two block rows of $𝑸 _ {X X}^{-1}$ factor as $𝑳 _ {1} := 𝑸 _ {11 \cdot 2}^{-1}[𝑰 _ {k _ {1}}, -𝑸 _ {12}𝑸 _ {22}^{-1}]$ and $𝑳 _ {2} := 𝑸 _ {22 \cdot 1}^{-1}[-𝑸 _ {21}𝑸 _ {11}^{-1}, 𝑰 _ {k _ {2}}]$, while the two block columns of $𝑸 _ {X X}^{-1}$ equal $𝑳 _ {1}'$ and $𝑳 _ {2}'$. Computing $𝑽 _ {ab} = 𝑳 _ {a}\Omega 𝑳 _ {b}'$ directly yields $𝑽 _ {11} = 𝑸 _ {11 \cdot 2}^{-1}[𝑰 _ {k _ {1}}, -𝑸 _ {12}𝑸 _ {22}^{-1}]\bigl[\substack{\Omega _ {11}\cr \Omega _ {21}}\mkern4mu \substack{\Omega _ {12}\cr \Omega _ {22}}\bigr]\bigl[\substack{𝑰 _ {k _ {1}}\cr -𝑸 _ {22}^{-1}𝑸 _ {21}}\bigr]𝑸 _ {11 \cdot 2}^{-1} = 𝑸 _ {11 \cdot 2}^{-1}(\Omega _ {11} - 𝑸 _ {12}𝑸 _ {22}^{-1}\Omega _ {21} - \Omega _ {12}𝑸 _ {22}^{-1}𝑸 _ {21} + 𝑸 _ {12}𝑸 _ {22}^{-1}\Omega _ {22}𝑸 _ {22}^{-1}𝑸 _ {21})𝑸 _ {11 \cdot 2}^{-1}$ in (7.14), $𝑽 _ {21} = 𝑳 _ {2}\Omega 𝑳 _ {1}' = 𝑸 _ {22 \cdot 1}^{-1}(\Omega _ {21} - 𝑸 _ {21}𝑸 _ {11}^{-1}\Omega _ {11} - \Omega _ {22}𝑸 _ {22}^{-1}𝑸 _ {21} + 𝑸 _ {21}𝑸 _ {11}^{-1}\Omega _ {12}𝑸 _ {22}^{-1}𝑸 _ {21})𝑸 _ {11 \cdot 2}^{-1}$ in (7.15) (with $𝑽 _ {12} = 𝑽 _ {21}'$), and $𝑽 _ {22} = 𝑳 _ {2}\Omega 𝑳 _ {2}'$ in (7.16). Moreover, contrary to the remark that (7.14)–(7.16) lack a simple interpretation, defining the population Frisch–Waugh–Lovell residualized regressors $\widetilde{X} _ {1} := X _ {1} - 𝑸 _ {12}𝑸 _ {22}^{-1}X _ {2}$ and $\widetilde{X} _ {2} := X _ {2} - 𝑸 _ {21}𝑸 _ {11}^{-1}X _ {1}$ (`Theorem 2.10`, `Theorem 3.5`) gives $𝔼[\widetilde{X} _ {a}\widetilde{X} _ {a}'] = 𝑸 _ {aa \cdot \bar{a}}$ and collapses (7.14)–(7.16) to $𝑽 _ {ab} = 𝑸 _ {aa \cdot \bar{a}}^{-1}𝔼[\widetilde{X} _ {a}\widetilde{X} _ {b}'e^{2}]𝑸 _ {bb \cdot \bar{b}}^{-1}$ ($a, b \in \lbrace1, 2\rbrace$, where $\bar{a} := 3 - a$ and $\bar{b} := 3 - b$ are the complementary indices), the exact asymptotic sandwich variance of FWL partialed-out regression.

**Note.** The book defers the proof to Exercise 7.5, which is marked UNVERIFIED (an exercise posed without a solution). Section 7.4 defines the component moment matrices before (7.13). Section 7.4 Joint Distribution. Source passage: Ch_07/Ch_07.md, lines 349-376; manuscript p. 170.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1629-L1685)

---

### Definition (7.5 error variance estimators)

**Depends on:** Definition (7.1 linear projection coefficient)

**Statement.**
Using the methods of Section 7.2 we can show that the estimators $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$ and $s^{2}=(n-k)^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$ are consistent for $\sigma^{2}$.

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 1$ for $\widehat{\sigma}^{2}$ and $n \gt k$ (fixed $k$, so $n - k \ge 1$) for $s^{2}$. Even on a finite-sample event where $𝑿'𝑿$ is singular, any normal-equation solution $b$ to $𝑿'𝑿b = 𝑿'𝒀$ produces the same orthogonal projection $𝑿b = 𝑷 _ {\mathop{\mathrm{col}}\nolimits(𝑿)}𝒀$ and residual vector $\widehat{𝒆} = 𝒀 - 𝑿b$, satisfying $0 \le \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} \le \sum _ {i=1}^{n} Y _ {i}^{2}$ so both $\widehat{\sigma}^{2} \ge 0$ and $s^{2} \ge 0$ are always nonnegative Borel-measurable random variables.

**Note.** The residual is defined immediately below as the outcome minus its OLS fitted value. Section 7.5 Consistency of Error Variance Estimators. Source passage: Ch_07/Ch_07.md, lines 382-382; manuscript p. 170.

---

### Theorem 7.4

**Depends on:** Assumption 7.1, Definition (7.5 error variance estimators), Theorem 7.1

**Regime.** i.i.d. observations, finite second moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.1.

**Delivers.** Consistency of both residual-based error variance estimators.

**Statement.**
**Theorem 7.4** Under Assumption 7.1, $\widehat{\sigma}^{2} \xrightarrow[p]{ } \sigma^{2}$ and $s^{2} \xrightarrow[p]{ } \sigma^{2}$ as $n \rightarrow \infty$.

**Proof.**
The trick is to write the residual $\widehat{e} _ {i}$ as equal to the error $e _ {i}$ plus a deviation

$$
    \widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}=e _ {i}-X _ {i}^{\prime}(\widehat{\beta}-\beta) .
$$

Thus the squared residual equals the squared error plus a deviation

$$
    \widehat{e} _ {i}^{2}=e _ {i}^{2}-2 e _ {i} X _ {i}^{\prime}(\widehat{\beta}-\beta)+(\widehat{\beta}-\beta)^{\prime} X _ {i} X _ {i}^{\prime}(\widehat{\beta}-\beta) . \qquad (7.17)
$$

So when we take the average of the squared residuals we obtain the average of the squared errors, plus two terms which are (hopefully) asymptotically negligible. This average is:

$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2}-2\left(\frac{1}{n} \sum _ {i=1}^{n} e _ {i} X _ {i}^{\prime}\right)(\widehat{\beta}-\beta)+(\widehat{\beta}-\beta)^{\prime}\left(\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)(\widehat{\beta}-\beta) . \qquad (7.18)
$$

The WLLN implies that

$$
    \begin{aligned}
    & \frac{1}{n} \sum _ {i=1}^{n} e _ {i}^{2} \underset{p}{\longrightarrow} \sigma^{2} \cr
    & \frac{1}{n} \sum _ {i=1}^{n} e _ {i} X _ {i}^{\prime} \xrightarrow[p]{ } 𝔼\left[e X^{\prime}\right]=0 \cr
    & \frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X X^{\prime}\right]=𝑸 _ {X X} .
    \end{aligned}
$$

Theorem 7.1 shows that $\widehat{\beta}\xrightarrow[p]{} \beta$. Hence (7.18) converges in probability to $\sigma^{2}$ as desired.

Finally, since $n /(n-k) \rightarrow 1$ as $n \rightarrow \infty$ it follows that $s^{2}=\left(\frac{n}{n-k}\right) \widehat{\sigma}^{2} \xrightarrow[p]{ } \sigma^{2}$. Thus both estimators are consistent.

**Note (addendum).** Mathematical completion: Under `Assumption 7.1`, part 6 of `Theorem 2.9` gives $\sigma^{2} := 𝔼[e^{2}] = 𝔼[Y^{2}] - \beta'𝑸 _ {XX}\beta \in [0, 𝔼[Y^{2}]]$, so $(e _ {i}^{2}) _ {i \ge 1}$ are i.i.d. in $L^{1}(ℙ)$ and `Theorem 6.1` yields $n^{-1}\sum _ {i=1}^{n} e _ {i}^{2} \xrightarrow{p} \sigma^{2}$. Combining this with $n^{-1}\sum _ {i=1}^{n} e _ {i}X _ {i}' \xrightarrow{p} 0$, $n^{-1}\sum _ {i=1}^{n} X _ {i}X _ {i}' \xrightarrow{p} 𝑸 _ {XX}$, and $\widehat{\beta} - \beta \xrightarrow{p} 0$ (`Theorem 7.1`) via `Result (6.2 componentwise convergence in probability)` and `Theorem 6.6` applied to $(a, b, 𝑪, d) \mapsto a - 2b'd + d'𝑪d$ establishes $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$. For $s^{2}$ (defined for all $n \gt k$), fixed regressor dimension $k$ implies $c _ {n} := n/(n - k) = (1 - k/n)^{-1} \to 1$, so Slutsky's lemma (`Theorem 6.6` with $(c _ {n}, \widehat{\sigma}^{2}) \xrightarrow{p} (1, \sigma^{2}){}$) gives $s^{2} = c _ {n}\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$. Fixed dimension $k$ (or $k _ {n}/n \to 0$) is essential for $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$: if $k _ {n} = \lfloor n/2 \rfloor$ with orthonormal regressors and $Y _ {i} = e _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, \sigma^{2})$ ($\sigma^{2} \gt 0$), then $n\widehat{\sigma}^{2}/\sigma^{2} \sim \chi _ {n-k _ {n}}^{2}$ (`Theorem 5.7`), so $\widehat{\sigma}^{2} \xrightarrow{p} \frac{1}{2}\sigma^{2} \ne \sigma^{2}$ while $s^{2} \xrightarrow{p} \sigma^{2}$.

**Note.** Section 7.5 expands the squared residual and applies the weak law before accounting for the degrees-of-freedom adjustment. The target is the projection error variance. Section 7.5 gives both the divisor n and the degrees-of-freedom correction. Section 7.5 Consistency of Error Variance Estimators. Source passage: Ch_07/Ch_07.md, lines 416-416; proof lines 384-414; manuscript p. 171.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1696-L1848)

---

### Definition (7.6 homoskedastic plug-in covariance estimator)

**Depends on:** Definition (7.3 homoskedastic asymptotic covariance matrix), Definition (7.5 error variance estimators), Definition (7.2 OLS sample moments)

**Statement.**
The standard moment estimator of $𝑸 _ {X X}$ is $\widehat{𝑸} _ {X X}$ defined in (7.1) and thus an estimator for $𝑸 _ {X X}^{-1}$ is $\widehat{𝑸} _ {X X}^{-1}$. The standard estimator of $\sigma^{2}$ is the unbiased estimator $s^{2}$ defined in (4.31). Thus a natural plug-in estimator for $𝑽 _ {\beta}^{0}=𝑸 _ {X X}^{-1} \sigma^{2}$ is $\widehat{𝑽} _ {\beta}^{0}=\widehat{𝑸} _ {X X}^{-1} s^{2}$.

**Referenced equations:**

$$
    \widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X X^{\prime}\right]=𝑸 _ {X X} \qquad (7.1)
$$

$$
    s^{2}=\frac{1}{n-k} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2} . \qquad (4.31)
$$

**Note (addendum).** Mathematical completion: Finite-sample well-posedness of $\widehat{𝑽} _ {\beta}^{0} = \widehat{𝑸} _ {XX}^{-1}s^{2}$ requires $n \gt k$ (so $s^{2}$ in (4.31) has positive denominator $n - k \ge 1$) and $\det\widehat{𝑸} _ {XX} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, holding w.p.a. 1 under `Assumption 7.1`); on this event, $\widehat{𝑸} _ {XX}^{-1} \gt 0$ and $s^{2} \ge 0$ ensure $\widehat{𝑽} _ {\beta}^{0} \ge 0$ is symmetric positive semidefinite, and strictly positive definite if and only if $\widehat{𝒆} \ne 0$.

**Note.** Section 7.6 Homoskedastic Covariance Matrix Estimation. Source passage: Ch_07/Ch_07.md, lines 422-422; manuscript p. 171.

---

### Theorem 7.5

**Depends on:** Assumption 7.1, Definition (7.6 homoskedastic plug-in covariance estimator), Theorem 7.1, Theorem 7.4

**Regime.** i.i.d. observations, finite second moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.1.

**Delivers.** Consistency of the homoskedastic plug-in estimator for the homoskedastic covariance formula.

**Statement.**
**Theorem 7.5** Under Assumption 7.1, $\widehat{𝑽} _ {\beta}^{0} \xrightarrow[p]{ } 𝑽 _ {\beta}^{0}$ as $n \rightarrow \infty$.

**Proof.**
Consistency of $\widehat{𝑽} _ {\beta}^{0}$ for $𝑽 _ {\beta}^{0}$ follows from consistency of the moment estimators $\widehat{𝑸} _ {X X}$ and $s^{2}$ and an application of the continuous mapping theorem. Specifically, Theorem 7.1 established $\widehat{𝑸} _ {X X} \xrightarrow[p]{} 𝑸 _ {X X}$, and Theorem 7.4 established $s^{2} \xrightarrow[p]{ } \sigma^{2}$. The function $𝑽 _ {\beta}^{0}=𝑸 _ {X X}^{-1} \sigma^{2}$ is a continuous function of $𝑸 _ {X X}$ and $\sigma^{2}$ so long as $𝑸 _ {X X}\gt0$, which holds true under Assumption 7.1.4. It follows by the CMT that

$$
    \widehat{𝑽} _ {\beta}^{0}=\widehat{𝑸} _ {X X}^{-1} s^{2} \xrightarrow[p]{ } 𝑸 _ {X X}^{-1} \sigma^{2}=𝑽 _ {\beta}^{0}
$$

so that $\widehat{𝑽} _ {\beta}^{0}$ is consistent for $𝑽 _ {\beta}^{0}$.

**Note (addendum).** Mathematical completion: Under `Assumption 7.1` (requiring only second moments, unlike `Theorem 7.6`), `Theorem 7.1` gives $\widehat{𝑸} _ {XX} \xrightarrow{p} 𝑸 _ {XX} \gt 0$ and `Theorem 7.4` gives $s^{2} \xrightarrow{p} \sigma^{2} \in [0, \infty)$ ($n \gt k$, fixed $k$). By `Result (6.2 componentwise convergence in probability)`, $(\mathop{\mathrm{vec}}\nolimits(\widehat{𝑸} _ {XX}), s^{2}) \xrightarrow{p} (\mathop{\mathrm{vec}}\nolimits(𝑸 _ {XX}), \sigma^{2})$ in $ℝ^{k^{2}+1}$. Extending $(𝑨, v) \mapsto 𝑨^{-1}v$ Borel-measurably outside $\mathrm{GL} _ {k}(ℝ) \times ℝ$, continuity at $(𝑸 _ {XX}, \sigma^{2}) \in 𝒮 _ {++}^{k} \times ℝ$ and `Theorem 6.6` yield $\widehat{𝑽} _ {\beta}^{0} \xrightarrow{p} 𝑸 _ {XX}^{-1}\sigma^{2} = 𝑽 _ {\beta}^{0}$ (which equals $\mathop{\mathrm{avar}}\nolimits[\sqrt{n}(\widehat{\beta} - \beta)] = 𝑽 _ {\beta}$ if and only if (7.10) holds, `Result (7.3 covariance simplification)`).

**Note.** The argument just before the theorem applies continuous mapping to the estimated moment matrix and error variance. The target is the homoskedastic formula even when the errors are heteroskedastic. Section 7.3 states condition (7.10) for equality with the sandwich covariance. Section 7.6 Homoskedastic Covariance Matrix Estimation. Source passage: Ch_07/Ch_07.md, lines 432-432; proof lines 424-430; manuscript p. 171.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1850-L1863)

---

### Definition (7.7 HC0 asymptotic covariance estimator)

**Depends on:** Definition (7.2 OLS sample moments), Definition (7.3 covariance of the regression score), Definition (7.3 asymptotic covariance matrix and sandwich form)

**Statement.**
As described in the previous section a natural estimator for $𝑸 _ {X X}^{-1}$ is $\widehat{𝑸} _ {X X}^{-1}$ where $\widehat{𝑸} _ {X X}$ defined in (7.1). The moment estimator for $\Omega$ is

$$
    \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{e} _ {i}^{2},
$$

leading to the plug-in covariance matrix estimator

$$
    \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}=\widehat{𝑸} _ {X X}^{-1} \widehat{\Omega} \widehat{𝑸} _ {X X}^{-1} . \qquad (7.19)
$$

**Referenced equations:**

$$
    \widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X X^{\prime}\right]=𝑸 _ {X X} \qquad (7.1)
$$

**Note (addendum).** Mathematical completion: Because $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}(\widehat{e} _ {i}X _ {i})(\widehat{e} _ {i}X _ {i})' \ge 0$ is an average of symmetric rank-at-most-one outer products, $\widehat{\Omega}$ is globally Borel measurable and symmetric positive semidefinite, and on $\lbrace\det\widehat{𝑸} _ {XX} \gt 0\rbrace$ the Eicker–White plug-in estimator $\widehat{𝑽} _ {\beta}^{\mathrm{HC0}} = \widehat{𝑸} _ {XX}^{-1}\widehat{\Omega}\widehat{𝑸} _ {XX}^{-1} = n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}} \ge 0$ is symmetric positive semidefinite (White (1980)). Note that in small samples $\widehat{\Omega}$ can be singular even when $\det\widehat{𝑸} _ {XX} \gt 0$ and ${\Omega \gt 0}$ (in general $\mathop{\mathrm{rank}}\nolimits\widehat{\Omega} = \dim\mathop{\mathrm{span}}\nolimits\lbrace X _ {i} : \widehat{e} _ {i} \ne 0\rbrace$, so $\widehat{\Omega}$ is singular iff $\lbrace X _ {i} : \widehat{e} _ {i} \ne 0\rbrace$ does not span $ℝ^{k}$; that is automatic when $n = k$, since then $\widehat{𝒆} = 0$, but not when $n = k + 1$: for example $k = 2$, $n = 3$, $X _ {i} = (1, 0)', (0, 1)', (1, 1)'$ gives $\widehat{𝒆} \propto (1, 1, -1)'$ and $\widehat{\Omega} \propto [[2, 1], [1, 2]] \gt 0$), whereas $\widehat{\Omega} \gt 0$ and $\widehat{𝑽} _ {\beta}^{\mathrm{HC0}} \gt 0$ hold w.p.a. 1 under `Assumption 7.2` whenever ${\Omega \gt 0}$.

**Note.** Section 7.7 Heteroskedastic Covariance Matrix Estimation. Source passage: Ch_07/Ch_07.md, lines 440-450; manuscript p. 171.

**Note (references).** (1) White, Halbert (1980): “A heteroskedasticity-consistent covariance matrix estimator and a direct test for heteroskedasticity,” *Econometrica*, 48, 817-838. · [DOI 10.2307/1912934](https://doi.org/10.2307/1912934)

---

[Previous part](part_01.md) · [Next part](part_03.md)
