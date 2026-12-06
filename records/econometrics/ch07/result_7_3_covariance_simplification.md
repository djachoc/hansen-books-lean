[Econometrics: records](../README.md) / [`ch07`](README.md)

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
