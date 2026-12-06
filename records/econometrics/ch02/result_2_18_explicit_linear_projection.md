[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.18 explicit linear projection)

**Depends on:** Assumption 2.1, Definition 2.5

**Regime.** Population linear projection, inherited: Assumption 2.1.

**Delivers.** Normal equations and the unique population best linear predictor.

**Statement.**
We now have an explicit expression for the best linear predictor:

$$
    𝒫[Y \mid X]=X^{\prime}\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] .
$$

This expression is also referred to as the **linear projection** of $Y$ on $X$.

**Referenced equations:**

$$
    S(\beta)=𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] . \qquad (2.17)
$$

**Proof.**
We now calculate an explicit expression for its value. The mean squared prediction error (2.17) can be written out as a quadratic function of $\beta$ :

$$
    S(\beta)=𝔼\left[Y^{2}\right]-2 \beta^{\prime} 𝔼[X Y]+\beta^{\prime} 𝔼\left[X X^{\prime}\right] \beta . \qquad (2.19)
$$

The quadratic structure of $S(\beta)$ means that we can solve explicitly for the minimizer. The first-order condition for minimization (from Appendix A.20) is

$$
    0=\frac{\partial}{\partial \beta} S(\beta)=-2 𝔼[X Y]+2 𝔼\left[X X^{\prime}\right] \beta . \qquad (2.20)
$$

Rewriting (2.20) as

$$
    2 𝔼[X Y]=2 𝔼\left[X X^{\prime}\right] \beta
$$

and dividing by 2, this equation takes the form

$$
    𝑸 _ {X Y}=𝑸 _ {X X} \beta \qquad (2.21)
$$

where $𝑸 _ {X Y}=𝔼[X Y]$ is $k \times 1$ and $𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]$ is $k \times k$. The solution is found by inverting the matrix $𝑸 _ {X X}$, and is written

$$
    \beta=𝑸 _ {X X}^{-1} 𝑸 _ {X Y}
$$

or

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] . \qquad (2.22)
$$

It is worth taking the time to understand the notation involved in the expression (2.22). $𝑸 _ {X X}$ is a $k \times k$ matrix and $𝑸 _ {X Y}$ is a $k \times 1$ column vector. Therefore, alternative expressions such as $\frac{𝔼[X Y]}{𝔼\left[X X^{\prime}\right]}$ or $𝔼[X Y]\left(𝔼\left[X X^{\prime}\right]\right)^{-1}$ are incoherent and incorrect. We also can now see the role of Assumption 2.1.3. It is equivalent to assuming that $𝑸 _ {X X}$ has an inverse $𝑸 _ {X X}^{-1}$ which is necessary for the solution to the normal equations (2.21) to be unique, and equivalently for (2.22) to be uniquely defined. In the absence of Assumption 2.1.3 there could be multiple solutions to the equation (2.21).

**Note (addendum).** Mathematical completion (global optimality without calculus and exact characterization when $𝑸 _ {X X}$ is singular): Under `Assumption 2.1`, $𝑸 _ {XX} \in ℝ^{k \times k}$ is finite, symmetric, and positive definite and $𝑸 _ {XY} \in ℝ^{k}$ is finite (`Theorem 2.9` part 1); setting $\beta := 𝑸 _ {XX}^{-1}𝑸 _ {XY}$, every $b \in ℝ^{k}$ satisfies $Y - X^{\prime}b = (Y - X^{\prime}\beta) + X^{\prime}(\beta - b)$ with cross-term $𝔼[(Y - X^{\prime}\beta)X^{\prime}(\beta - b)] = (𝑸 _ {XY} - 𝑸 _ {XX}\beta)^{\prime}(\beta - b) = 0$, giving the global Pythagorean identity $S(b) = S(\beta) + (\beta - b)^{\prime}𝑸 _ {XX}(\beta - b) \ge S(\beta)$, where strict positive definiteness $𝑸 _ {XX} \gt 0$ implies $S(b) \gt S(\beta)$ for all $b \ne \beta$ (confirming $\beta$ is the unique global minimizer on $ℝ^{k}$, not merely a stationary point). *Singular case* (when `Assumption 2.1` part 3 fails so $𝑸 _ {XX} \ge 0$ has $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {XX}) \lt k$, retaining $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$): For every $v \in \ker(𝑸 _ {XX})$, $𝔼[(v^{\prime}X)^{2}] = v^{\prime}𝑸 _ {XX}v = 0$ forces $v^{\prime}X = 0$ $ℙ$-a.s. and hence $v^{\prime}𝑸 _ {XY} = 𝔼[(v^{\prime}X)Y] = 0$, proving $𝑸 _ {XY} \in (\ker 𝑸 _ {XX})^{\perp} = \mathop{\mathrm{col}}\nolimits(𝑸 _ {XX})$. Consequently, the normal equations $𝑸 _ {X X}b = 𝑸 _ {X Y}$ are *always* consistent, the set of global minimizers of $S(b)$ is the affine subspace $𝑸 _ {XX}^{-}𝑸 _ {XY} + \ker(𝑸 _ {XX})$ where $𝑸 _ {X X}^{-}$ is the Moore–Penrose generalized inverse (`Definition (A.6 Moore-Penrose generalized inverse)`; Penrose (1955, Theorem 2), Magnus and Neudecker (2019, Theorem 2.12)), $\beta^{\ast} := 𝑸 _ {XX}^{-}𝑸 _ {XY}$ is the unique minimum-Euclidean-norm solution, and all solutions yield the *same* $ℙ$-a.s. unique predictor $𝒫[Y \mid X] = X^{\prime}𝑸 _ {XX}^{-}𝑸 _ {XY}$ since $X^{\prime}v = 0$ $ℙ$-a.s. for all $v \in \ker(𝑸 _ {XX})$.

**Note.** Section 2.18 differentiates the quadratic expected loss and solves the resulting normal equations before displaying the predictor. Section 2.18 cites the matrix derivatives in Appendix A.20 for its first-order condition. The printed reference “Assumption 2.1.3” denotes part 3 of Assumption 2.1. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1023-1029; proof lines 985-1021; manuscript p. 35.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Penrose, Roger (1955): “A generalized inverse for matrices,” *Mathematical Proceedings of the Cambridge Philosophical Society*, 51, 406-413. · [DOI 10.1017/s0305004100030401](https://doi.org/10.1017/s0305004100030401)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L225-L247)
