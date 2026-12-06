[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.9

**Depends on:** Assumption 2.1, Definition 2.5, Result (2.18 projection error orthogonality), Result (2.18 mean-zero projection error with a constant), Result (2.18 explicit linear projection), Result (Expectation Inequality B.30), Result (Cauchy-Schwarz Inequality B.32), Result (Minkowski's Inequality B.34)

**Regime.** Population linear projection, inherited: Assumption 2.1. Part 5 includes a constant. Part 6 assumes finite rth absolute moments of Y and the regressor norm for r at least two.

**Delivers.** Existence and uniqueness, the explicit projection, error orthogonality and moment bounds.

**Statement.**
**Theorem 2.9 Properties of Linear Projection Model**
Under Assumption 2.1,

1. The moments $𝔼\left[X X^{\prime}\right]$ and $𝔼[X Y]$ exist with finite elements.
2. The linear projection coefficient (2.18) exists, is unique, and equals

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] .
$$

3. The best linear predictor of $Y$ given $X$ is

$$
    𝒫(Y \mid X)=X^{\prime}\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] .
$$

4. The projection error $e=Y-X^{\prime} \beta$ exists. It satisfies $𝔼\left[e^{2}\right]\lt\infty$ and $𝔼[X e]=0$.
5. If $X$ contains an constant, then $𝔼[e]=0$.
6. If $𝔼\vert Y\vert^{r}\lt\infty$ and $𝔼\Vert X\Vert^{r}\lt\infty$ for $r \geq 2$ then $𝔼\vert e\vert^{r}\lt\infty$.

**Referenced equations:**

$$
    \beta=\underset{b \in ℝ^{k}}{\mathop{\mathrm{argmin}}\nolimits} S(b) \qquad (2.18)
$$

$$
    \Vert 𝔼[Y]\Vert \leq 𝔼\Vert Y\Vert . \qquad (\text{B.30})
$$

$$
    \left\Vert 𝒂 𝒂^{\prime}\right\Vert _ {F}=\Vert 𝒂\Vert^{2} . \qquad (\text{A.17})
$$

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\Vert Y\Vert^{2}\right)^{1 / 2} . \qquad (\text{B.32})
$$

$$
    \begin{aligned}
    𝔼[X e] & =𝔼\left[X\left(Y-X^{\prime} \beta\right)\right] \cr
    & =𝔼[X Y]-𝔼\left[X X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \cr
    & =0 \qquad (2.26)
    \end{aligned}
$$

$$
    \left(𝔼\Vert X+Y\Vert^{p}\right)^{1 / p} \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}+\left(𝔼\Vert Y\Vert^{p}\right)^{1 / p} . \qquad (\text{B.34})
$$

$$
    𝔼\left[X _ {j} e\right]=0 \qquad (2.27)
$$

$$
    𝔼[e]=0 . \qquad (2.28)
$$

**Proof.**
For part 1, by the expectation inequality (B.30), (A.17) and Assumption 2.1,

$$
    \left\Vert 𝔼\left[X X^{\prime}\right]\right\Vert \leq 𝔼\left\Vert X X^{\prime}\right\Vert=𝔼\Vert X\Vert^{2}\lt\infty .
$$

Similarly, using the expectation inequality (B.30), the Cauchy-Schwarz inequality (B.32), and Assumption 2.1,

$$
    \Vert 𝔼[X Y]\Vert \leq 𝔼\Vert X Y\Vert \leq\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\left[Y^{2}\right]\right)^{1 / 2}\lt\infty .
$$

Thus the moments $𝔼[X Y]$ and $𝔼\left[X X^{\prime}\right]$ are finite and well defined.

For part 2, the coefficient $\beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]$ is well defined because $\left(𝔼\left[X X^{\prime}\right]\right)^{-1}$ exists under Assumption 2.1.

Part 3 follows from Definition 2.5 and part 2.

For part 4, first note that

$$
    \begin{aligned}
    𝔼\left[e^{2}\right] & =𝔼\left[\left(Y-X^{\prime} \beta\right)^{2}\right] \cr
    & =𝔼\left[Y^{2}\right]-2 𝔼\left[Y X^{\prime}\right] \beta+\beta^{\prime} 𝔼\left[X X^{\prime}\right] \beta \cr
    & =𝔼\left[Y^{2}\right]-𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \cr
    & \leq 𝔼\left[Y^{2}\right]\lt\infty .
    \end{aligned}
$$

The first inequality holds because $𝔼\left[Y X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]$ is a quadratic form and therefore necessarily non-negative. Second, by the expectation inequality (B.30), the Cauchy-Schwarz inequality (B.32), and Assumption 2.1,

$$
    \Vert 𝔼[X e]\Vert \leq 𝔼\Vert X e\Vert=\left(𝔼\Vert X\Vert^{2}\right)^{1 / 2}\left(𝔼\left[e^{2}\right]\right)^{1 / 2}\lt\infty .
$$

It follows that the expectation $𝔼[X e]$ is finite, and is zero by the calculation (2.26).

For part 6, applying Minkowski's inequality (B.34) to $e=Y-X^{\prime} \beta$,

$$
    \begin{aligned}
    \left(𝔼\vert e\vert^{r}\right)^{1 / r} & =\left(𝔼\left\vert Y-X^{\prime} \beta\right\vert^{r}\right)^{1 / r} \cr
    & \leq\left(𝔼\vert Y\vert^{r}\right)^{1 / r}+\left(𝔼\left\vert X^{\prime} \beta\right\vert^{r}\right)^{1 / r} \cr
    & \leq\left(𝔼\vert Y\vert^{r}\right)^{1 / r}+\left(𝔼\Vert X\Vert^{r}\right)^{1 / r}\Vert\beta\Vert\lt\infty,
    \end{aligned}
$$

the final inequality by assumption.

**Note (printed slip).** In the proof of part 4 the display prints E‖Xe‖ = (E‖X‖²)^{1/2}(E[e²])^{1/2}. The Cauchy-Schwarz inequality gives ≤ at that step, as in the parallel display for E‖XY‖ in the proof of part 1. The conclusion that E[Xe] is finite is unaffected.

**Note (addendum).** Mathematical completion (completing all six proof steps in Section 2.33): Complementing the printed-slip note in part 4, four refinements make the Section 2.33 proof completely self-contained in `Mathlib`: (1) In part 1, the matrix norm in $\Vert 𝔼[XX^{\prime}]\Vert \le 𝔼\Vert XX^{\prime}\Vert = 𝔼\Vert X\Vert^{2} \lt \infty$ is the Frobenius norm $\Vert\cdot\Vert _ {F}$ matching (A.17) (though for rank-one $XX^{\prime}$, $\Vert XX^{\prime}\Vert _ {2} = \Vert XX^{\prime}\Vert _ {F} = \Vert X\Vert^{2}$ as well), bounding each $(i, j)$ entry via $\vert 𝔼[X _ {i}X _ {j}]\vert \le \Vert 𝔼[XX^{\prime}]\Vert _ {F} \lt \infty$. (2) In part 2, Section 2.33 checks only that $\beta := 𝑸 _ {XX}^{-1}𝑸 _ {XY}$ is well-defined because $𝑸 _ {X X}^{-1}$ exists, omitting the verification inside the proof block that $\beta$ uniquely solves $\mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}} S(b)$ in (2.18): by `Result (2.18 minimization of a quadratic function)`, $S(b) = (𝔼[Y^{2}] - 𝑸 _ {XY}^{\prime}𝑸 _ {XX}^{-1}𝑸 _ {XY}) + (b - \beta)^{\prime}𝑸 _ {XX}(b - \beta)$ for all $b \in ℝ^{k}$, and $𝑸 _ {XX} \gt 0$ implies $(b - \beta)^{\prime}𝑸 _ {XX}(b - \beta) \gt 0$ for every $b \ne \beta$, proving unique global optimality. (3) In part 4, $𝑸 _ {XX} \gt 0$ implies $𝑸 _ {XX}^{-1} \gt 0$ (`Theorem A.4` or $v^{\prime}𝑸 _ {XX}^{-1}v = (𝑸 _ {XX}^{-1}v)^{\prime}𝑸 _ {XX}(𝑸 _ {XX}^{-1}v) \ge 0$), justifying $𝑸 _ {YX}𝑸 _ {XX}^{-1}𝑸 _ {XY} \ge 0$, and in part 5 (proved in (2.27)–(2.28) and omitted from Section 2.33), if $X _ {j _ {0}} = 1$ $ℙ$-a.s., row $j _ {0}$ of $𝔼[X e] = 0$ gives $𝔼[e] = 0$. (4) In part 6, the second inequality uses $\vert X^{\prime}\beta\vert \le \Vert X\Vert\thinspace\Vert\beta\Vert$ pointwise (`Result (Schwarz Inequality B.12)`) so $(𝔼\vert X^{\prime}\beta\vert^{r})^{1/r} \le \Vert\beta\Vert(𝔼\Vert X\Vert^{r})^{1/r}$ (note that under `Assumption 2.1`, $𝔼\vert e\vert^{r} \lt \infty$ actually holds for all $r \in [1, 2)$ automatically via `Result (Lyapunov's Inequality B.35)`).

**Note.** Section 2.33 gives the technical proof. Section 2.18 derives the constant-regressor implication in part 5. The separate result on the mean-zero projection error contains that argument. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1083-1097; proof lines 1993-2040; manuscript p. 36.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L307-L334). Also: [`theorem_2_9_memLp_error`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1058-L1068), [`theorem_2_9_memLp_error_le_two`](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1070-L1077)
