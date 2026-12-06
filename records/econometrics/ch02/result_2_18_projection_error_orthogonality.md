[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.18 projection error orthogonality)

**Depends on:** Definition (2.18 projection error), Result (2.18 explicit linear projection)

**Regime.** Population linear projection, inherited: Assumption 2.1.

**Delivers.** Zero population cross moment of the regressor vector and projection error.

**Statement.**
An important property of the projection error $e$ is

$$
    𝔼[X e]=0 . \qquad (2.25)
$$

**Referenced equations:**

$$
    e=Y-X^{\prime} \beta . \qquad (2.23)
$$

$$
    \beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] . \qquad (2.22)
$$

**Proof.**
To see this, using the definitions (2.23) and (2.22) and the matrix properties $𝑨 𝑨^{-1}=𝑰$ and $𝑰 𝒂=𝒂$,

$$
    \begin{aligned}
    𝔼[X e] & =𝔼\left[X\left(Y-X^{\prime} \beta\right)\right] \cr
    & =𝔼[X Y]-𝔼\left[X X^{\prime}\right]\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y] \cr
    & =0 \qquad (2.26)
    \end{aligned}
$$

as claimed.

**Note (addendum).** Mathematical completion: Under `Assumption 2.1`, `Theorem 2.9` parts 1 and 4 establish $XY \in L^{1}(\Omega; ℝ^{k})$ and $XX^{\prime}\beta \in L^{1}(\Omega; ℝ^{k})$, legitimizing finite-dimensional Bochner-integral linearity $𝔼[X(Y - X^{\prime}\beta)] = 𝔼[XY] - 𝔼[XX^{\prime}]\beta = 0$. Moreover, $𝔼[X e] = 0$ is both necessary and sufficient for $\beta \in ℝ^{k}$ to minimize $S(b)$ (since $S(b) - S(\beta) = 2(\beta - b)^{\prime}𝔼[Xe] + (\beta - b)^{\prime}𝑸 _ {XX}(\beta - b){}$). Highlight the fundamental Lean-4 distinction between CEF error (`Theorem 2.4`) and linear projection error: $𝔼[X e] = 0$ enforces orthogonality *only* against linear functions $X^{\prime}c$ ($c \in ℝ^{k}$) and does *not* imply $𝔼[e \mid X] = 0$ or $𝔼[h(X)e] = 0$ for nonlinear $h$—for example, if $X \sim \mathrm{N}(0, 1)$ and $Y = X^{2}$ with regressor vector $\tilde{X} = (X, 1)^{\prime}$, then $𝒫[Y \mid \tilde{X}] = 1$ and $e = X^{2} - 1$ satisfies $𝔼[\tilde{X}e] = (0, 0)^{\prime}$, yet $𝔼[e \mid X] = X^{2} - 1 \ne 0$ and $𝔼[X^{2}e] = 𝔼[X^{4} - X^{2}] = 2 \ne 0$.

**Note.** Section 2.18 substitutes the explicit projection coefficient into the regressor-error moment. Section 2.18 Best Linear Predictor. Source passage: Ch_02/Ch_02.md, lines 1047-1051; proof lines 1053-1063; manuscript p. 35.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L249-L279)
