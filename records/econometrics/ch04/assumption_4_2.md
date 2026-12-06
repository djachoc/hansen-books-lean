[Econometrics: records](../README.md) / [`ch04`](README.md)

### Assumption 4.2

**Depends on:** none

**Regime.** Linear conditional mean, finite second moments of response and regressors, positive definite population design matrix.

**Statement.**
**Assumption 4.2 Linear Regression Model**
The variables ( $Y, X$ ) satisfy the linear regression equation

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (4.1)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼[e \mid X] & =0 . \qquad (4.2)
    \end{aligned}
$$

The variables have finite second moments

$$
    \begin{aligned}
    & 𝔼\left[Y^{2}\right]\lt\infty, \cr
    & 𝔼\Vert X\Vert^{2}\lt\infty,
    \end{aligned}
$$

and an invertible design matrix

$$
    𝑸 _ {X X}=𝔼\left[X X^{\prime}\right]\gt0 .
$$

**Note (addendum).** Mathematical completion: Distinguish the **linear CEF** restriction $𝔼[e \mid X] = 0$ a.s. in (4.2) (equivalently $𝔼[Y \mid X] = X'\beta$ $P _ {X}$-almost surely) from the weaker **population linear projection** condition $𝔼[X e] = 𝟎$ of Chapter 3 (`Definition (3.2 population linear projection)`): under $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X\Vert^{2} \lt \infty$, Cauchy–Schwarz ensures $XY \in L^{1}(ℙ)$ and $𝔼[e^{2}] \le 2𝔼[Y^{2}] + 2\Vert\beta\Vert^{2}𝔼\Vert X\Vert^{2} \lt \infty$, while `Theorem 2.1` gives $𝔼[Xe] = 𝔼[X𝔼[e \mid X]] = 𝟎$, so $𝑸 _ {XX} = 𝔼[XX'] \gt 0$ (`Matrix.PosDef` in `Mathlib`) uniquely identifies $\beta = 𝑸 _ {XX}^{-1}𝔼[XY]$. However, population positive definiteness $𝑸 _ {XX} \gt 0$ does **not** guarantee sample invertibility $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$ at finite $n$ (`Example (4.7 single dummy regressor)`): every finite-sample result using $(𝑿'𝑿)^{-1}$ additionally requires conditioning on the $\sigma(𝑿)$-measurable full-rank event $ℰ _ {n} := \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace = \lbrace\det(𝑿'𝑿) \gt 0\rbrace$ (with $ℙ(ℰ _ {n}) \gt 0$, and $ℙ(ℰ _ {n}) = 1$ when stated for all realizations a.s.).

**Note.** Section 4.4 Linear Regression Model. Source passage: Ch_04/Ch_04.md, lines 75-103; manuscript p. 100.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L353-L365)
