[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.18 invertibility and identification)

**Depends on:** Assumption 2.1, Definition 2.5, Result (2.18 explicit linear projection)

**Regime.** Population linear projection with a finite regressor second-moment matrix. Positive definiteness gives invertibility.

**Delivers.** Identification of the projection coefficient when the design matrix is invertible and multiplicity when it is singular.

**Statement.**
**Invertibility and Identification**

The linear projection coefficient $\beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]$ exists and is unique as long as the $k \times k$ matrix $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]$ is invertible. The matrix $𝑸 _ {X X}$ is often called the **design matrix** as in experimental settings the researcher is able to control $𝑸 _ {X X}$ by manipulating the distribution of the regressors $X$.

**Proof.**
Observe that for any non-zero $\alpha \in ℝ^{k}$,

$$
    \alpha^{\prime} 𝑸 _ {X X} \alpha=𝔼\left[\alpha^{\prime} X X^{\prime} \alpha\right]=𝔼\left[\left(\alpha^{\prime} X\right)^{2}\right] \geq 0
$$

so $𝑸 _ {X X}$ by construction is positive semi-definite, conventionally written as $𝑸 _ {X X} \geq 0$. The assumption that it is positive definite means that this is a strict inequality, $𝔼\left[\left(\alpha^{\prime} X\right)^{2}\right]\gt0$. This is conventionally written as $𝑸 _ {X X}\gt0$. This condition means that there is no non-zero vector $\alpha$ such that $\alpha^{\prime} X=0$ identically. Positive definite matrices are invertible. Thus when $𝑸 _ {X X}\gt0$ then $\beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]$ exists and is uniquely defined. In other words, if we can exclude the possibility that a linear function of $X$ is degenerate, then $\beta$ is uniquely defined.

Theorem 2.5 shows that the linear projection coefficient $\beta$ is **identified** (uniquely determined) under Assumption 2.1. The key is invertibility of $𝑸 _ {X X}$. Otherwise, there is no unique solution to the equation

$$
    𝑸 _ {X X} \beta=𝑸 _ {X Y} . \qquad (2.29)
$$

When $𝑸 _ {X X}$ is not invertible there are multiple solutions to (2.29). In this case the coefficient $\beta$ is **not identified** as it does not have a unique value.

**Note (printed slip).** The box says “Theorem 2.5 shows that the linear projection coefficient β is identified (uniquely determined) under Assumption 2.1”. Theorem 2.5 is the finite regression variance result; existence and uniqueness of β under Assumption 2.1 is part 2 of Theorem 2.9. Read Theorem 2.9.

**Note (addendum).** Mathematical completion ($ℙ$-almost-sure vs identical non-degeneracy and singular solution manifold): Complementing the printed-slip note (`Theorem 2.9` for `Theorem 2.5`), refine the proof's statement that $𝑸 _ {XX} \gt 0$ "means that there is no non-zero vector $\alpha$ such that $\alpha^{\prime}X = 0$ identically": in measure-theoretic probability, $\alpha^{\prime}𝑸 _ {XX}\alpha = 𝔼[(\alpha^{\prime}X)^{2}] \gt 0$ for all $\alpha \in ℝ^{k} \setminus \lbrace0\rbrace$ is equivalent to requiring that no $\alpha \in ℝ^{k} \setminus \lbrace0\rbrace$ satisfies $\alpha^{\prime}X = 0$ $ℙ$*-almost surely* (`hansen_2022_probabilitystatistics :: Result (2.16 variance and degeneracy)`), which is strictly stronger than ruling out $\alpha^{\prime}X(\omega) = 0$ identically for all $\omega \in \Omega$! Counterexample: on $(ℝ, ℬ(ℝ), \mathrm{N}(0, 1))$, let $X _ {1}(\omega) = \omega$, $X _ {2}(\omega) = \omega + \mathbb{1}\lbrace\omega = 0\rbrace$, and $\alpha = (1, -1)^{\prime}$; then $\alpha^{\prime}X(0) = -1 \ne 0$ so $\alpha^{\prime}X$ is not identically zero, yet $ℙ[\alpha^{\prime}X = 0] = 1$, making $\alpha^{\prime}𝑸 _ {XX}\alpha = 0$ and $𝑸 _ {XX} = \bigl[\substack{1\cr 1}\mkern4mu \substack{1\cr 1}\bigr]$ singular. Algebraically, $𝑸 _ {XX} \gt 0$ implies invertibility because $𝑸 _ {XX}\alpha = 0 \implies \alpha^{\prime}𝑸 _ {XX}\alpha = 0 \implies \alpha = 0$, so $\ker(𝑸 _ {XX}) = \lbrace0\rbrace$ (`Definition (A.6 matrix rank nonsingularity and inverse)`). Conversely, when $𝑸 _ {XX} \ge 0$ is singular ($\mathop{\mathrm{rank}}\nolimits(𝑸 _ {XX}) \lt k$, under $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$), $𝑸 _ {XY} \in \mathop{\mathrm{col}}\nolimits(𝑸 _ {XX})$ ensures (2.29) still has infinitely many solutions $𝑸 _ {XX}^{-}𝑸 _ {XY} + \ker(𝑸 _ {XX})$, so $\beta$ is not point-identified (though linear contrasts $c^{\prime}\beta$ with $c \in \mathop{\mathrm{col}}\nolimits(𝑸 _ {XX})$ and the predictor $X^{\prime}\beta$ remain identified).

**Note.** The remainder of the box relates the quadratic form of the design matrix to uniqueness in the normal equations. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1113-1115; proof lines 1117-1131; manuscript p. 37.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L336-L346). Also: [`result_2_18_invertibility_identification_iff`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L861-L948), [`result_2_18_invertibility_identification_minimizer_iff`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L950-L992)
