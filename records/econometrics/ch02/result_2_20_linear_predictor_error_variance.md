[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.20 linear predictor error variance)

**Depends on:** Definition (2.18 projection error), Theorem 2.9

**Regime.** Population linear projection with second moments and invertible regressor moment matrix, inherited: Assumption 2.1.

**Delivers.** Error variance expressed in terms of the joint second moments.

**Statement.**
One useful feature of this formula is that it shows that $Q _ {Y Y \cdot X}=Q _ {Y Y}-𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y}$ equals the variance of the error from the linear projection of $Y$ on $X$.

**Proof.**
As in the CEF model, we define the error variance as $\sigma^{2}=𝔼\left[e^{2}\right]$. Setting $Q _ {Y Y}=𝔼\left[Y^{2}\right]$ and $𝑸 _ {Y X}=$ $𝔼\left[Y X^{\prime}\right]$ we can write $\sigma^{2}$ as

$$
    \begin{aligned}
    \sigma^{2} & =𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] \cr
    & =𝔼\left[Y^{2}\right]-2 𝔼\left[Y X^{\prime}\right] \beta+\beta^{\prime} 𝔼\left[X X^{\prime}\right] \beta \cr
    & =Q _ {Y Y}-2 𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y}+𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y} \cr
    & =Q _ {Y Y}-𝑸 _ {Y X} 𝑸 _ {X X}^{-1} 𝑸 _ {X Y} \cr
    & \stackrel{\text { def }}{=} Q _ {Y Y \cdot X} . \qquad (2.36)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (intercept requirement for $\mathop{\mathrm{var}}\nolimits[e]$ vs $𝔼[e^{2}]$ and Schur-complement bounds): Under `Assumption 2.1`, $Q _ {YY \cdot X} = Q _ {YY} - 𝑸 _ {YX}𝑸 _ {XX}^{-1}𝑸 _ {XY} = 𝔼[e^{2}]$ is always the *uncentered second moment* (minimum mean squared prediction error) of $e = Y - X^{\prime}\beta$, whereas $\mathop{\mathrm{var}}\nolimits[e] = 𝔼[e^{2}] - (𝔼[e])^{2}$; hence $Q _ {YY \cdot X}$ equals the *variance* $\mathop{\mathrm{var}}\nolimits[e]$ if and only if $𝔼[e] = 0$ (which holds whenever $1 \in \mathop{\mathrm{span}}\nolimits(X _ {1}, \ldots, X _ {k})$ as in `Theorem 2.9` part 5, or whenever $𝔼[Y] = 𝔼[X]^{\prime}\beta$). Counterexample without a constant: for $X \sim \mathrm{Uniform}(0, 1)$ ($k = 1$) and $Y \equiv 1$, $Q _ {YY \cdot X} = 1 - \frac{(1/2)^{2}}{1/3} = \frac{1}{4} = 𝔼[e^{2}]$, whereas $e = 1 - \frac{3}{2}X$ has $𝔼[e] = \frac{1}{4} \ne 0$ and $\mathop{\mathrm{var}}\nolimits[e] = \frac{1}{4} - \frac{1}{16} = \frac{3}{16} \lt Q _ {YY \cdot X}$. Matrix-algebraically, $Q _ {YY \cdot X}$ is the Schur complement of $𝑸 _ {XX} \gt 0$ in the $(k + 1) \times (k + 1)$ PSD Gram matrix $𝔼\bigl[\binom{Y}{X}\binom{Y}{X}^{\prime}\bigr] = \bigl[\substack{Q _ {YY}\cr 𝑸 _ {XY}}\mkern4mu \substack{𝑸 _ {YX}\cr 𝑸 _ {XX}}\bigr] \ge 0$, satisfying $0 \le Q _ {YY \cdot X} \le Q _ {YY}$ (`Result (Matrix Cauchy-Schwarz Inequality B.33)`) with $Q _ {YY \cdot X} = 0 \iff Y = X^{\prime}\beta$ $ℙ$-almost surely.

**Note.** The display in Section 2.20 expands the mean squared error and substitutes the linear projection coefficient. Section 2.20 Linear Predictor Error Variance. Source passage: Ch_02/Ch_02.md, lines 1261-1261; proof lines 1249-1259; manuscript p. 40.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L348-L372). Also: [`result_2_20_linear_predictor_error_variance_eq_zero_iff`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1033-L1056)
