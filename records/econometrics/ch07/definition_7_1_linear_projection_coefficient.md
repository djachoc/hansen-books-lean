[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.1 linear projection coefficient)

**Depends on:** none

**Statement.**
It turns out that the asymptotic theory of least squares estimation applies equally to the projection model and the linear CEF model. Therefore the results in this chapter will be stated for the broader projection model described in Section 2.18. Recall that the model is $Y=X^{\prime} \beta+e$ with the linear projection coefficient $\beta=\left(𝔼\left[X X^{\prime}\right]\right)^{-1} 𝔼[X Y]$.

**Note (addendum).** Mathematical completion: Well-posedness of the population linear projection coefficient $\beta = (𝔼[XX'])^{-1}𝔼[XY] \in ℝ^{k}$ and residual $e := Y - X'\beta$ on $(\Omega, ℱ, ℙ)$ requires $(Y, X) : \Omega \to ℝ \times ℝ^{k}$ to be Borel measurable with $𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$ (`MemLp Y 2 P` and `MemLp X 2 P` in `Mathlib`, ensuring $\vert 𝔼[X _ {j}X _ {\ell}]\vert \le (𝔼[X _ {j}^{2}]𝔼[X _ {\ell}^{2}])^{1/2} \lt \infty$ and $\vert 𝔼[X _ {j}Y]\vert \le (𝔼[X _ {j}^{2}]𝔼[Y^{2}])^{1/2} \lt \infty$ by Cauchy–Schwarz), and $𝑸 _ {XX} := 𝔼[XX'] \gt 0$ (`Matrix.PosDef`). Under these conditions (`Theorem 2.9`), $\beta$ is the unique minimizer of $𝔼[(Y - X'b)^{2}]$ over $b \in ℝ^{k}$, and $e$ satisfies $𝔼[e^{2}] = 𝔼[Y^{2}] - \beta'𝑸 _ {XX}\beta \lt \infty$ together with population orthogonality $𝔼[X e] = 0$, which is strictly weaker than the linear CEF condition $𝔼[e \mid X] = 0$ a.s. whenever $𝔼[Y \mid X]$ is nonlinear in $X$.

**Note.** Section 2.18 supplies the linear projection model used throughout the chapter. The error is the projection residual. Section 7.1 Introduction. Source passage: Ch_07/Ch_07.md, lines 7-7; manuscript p. 162.
