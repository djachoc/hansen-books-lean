[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.28 linear CEF and linear projection)

**Depends on:** Theorem 2.4, Definition (2.15 linear CEF model), Definition (2.18 linear projection model)

**Regime.** Linear CEF for the forward implication, with the moments required for linear projection. A quadratic CEF with Gaussian regressor supplies the converse counterexample.

**Delivers.** A linear CEF is the best linear projection, and the converse can fail.

**Statement.**
Thus a linear CEF is the best linear projection. However, the converse is not true as the projection error does not necessarily satisfy $𝔼[e \mid X]=0$. Furthermore, the linear projection may be a poor approximation to the CEF.

**Proof.**
From Theorem 2.4.4 we know that the CEF error has the property $𝔼[X e]=0$.

To see these points in a simple example, suppose that the true process is $Y=X+X^{2}$ with $X \sim \mathrm{\nobreakspace N}(0,1)$. In this case the true CEF is $m(x)=x+x^{2}$ and there is no error. Now consider the linear projection of $Y$ on $X$ and a constant, namely the model $Y=\beta X+\alpha+e$. Since $X \sim \mathrm{\nobreakspace N}(0,1)$ then $X$ and $X^{2}$ are uncorrelated and the linear projection takes the form $𝒫[Y \mid X]=X+1$. This is quite different from the true CEF $m(X)=$ $X+X^{2}$. The projection error equals $e=X^{2}-1$ which is a deterministic function of $X$ yet is uncorrelated with $X$. We see in this example that a projection error need not be a CEF error and a linear projection can be a poor approximation to the CEF.

**Note (addendum).** Mathematical completion (second-moment hypothesis for the forward implication and Gaussian moment verification): First, qualify "a linear CEF is the best linear projection" with `Assumption 2.1` ($𝔼[Y^{2}] \lt \infty$, $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝑸 _ {XX} \gt 0$, or at least finite second moments for $𝒫[Y \mid X]$ to exist in $L^{2}(ℙ){}$): a linear CEF $m(X) = X^{\prime}\beta _ {0}$ only requires $𝔼\vert Y\vert \lt \infty$ (`Definition (2.15 linear CEF model)`), so if $X \sim \mathrm{Cauchy}(0, 1)$ and $Y \sim \mathrm{N}(0, 1)$ are independent, $m(X) = 0 = X \cdot 0$ is a valid linear CEF ($𝔼\vert Y\vert \lt \infty$) while $𝔼[X^{2}] = \infty$ violates `Assumption 2.1` and $𝑸 _ {X X}$ does not exist. Under `Assumption 2.1`, if $𝔼[Y \mid X] = X^{\prime}\beta _ {0}$ $ℙ$-a.s., then $e = Y - X^{\prime}\beta _ {0} \in L^{2}(ℙ)$ (`Theorem 2.5`) and $𝔼\vert X _ {j}e\vert \le (𝔼[X _ {j}^{2}])^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$ (`Result (Cauchy-Schwarz Inequality B.32)`), so `Theorem 2.4` part 4 gives $𝔼[X e] = 0$, whence $𝑸 _ {XY} = 𝔼[X(X^{\prime}\beta _ {0} + e)] = 𝑸 _ {XX}\beta _ {0}$ and $𝑸 _ {XX}^{-1}𝑸 _ {XY} = \beta _ {0}$. Second, in the converse counterexample $Y = X + X^{2}$ with $X \sim \mathrm{N}(0, 1)$ on $\tilde{X} = (X, 1)^{\prime}$, standard normal moments $𝔼[X] = 𝔼[X^{3}] = 0$, $𝔼[X^{2}] = 1$, and $𝔼[X^{4}] = 3$ (`hansen_2022_probabilitystatistics :: Theorem 5.4` for the even moments; the odd moments vanish by `hansen_2022_probabilitystatistics :: Result (5.2 standard normal symmetry)`) give $𝑸 _ {\tilde{X}\tilde{X}} = 𝑰 _ {2}$ and $𝑸 _ {\tilde{X}Y} = (𝔼[X^{2} + X^{3}],\thinspace 𝔼[X + X^{2}])^{\prime} = (1, 1)^{\prime}$, confirming $𝒫[Y \mid \tilde{X}] = X + 1$ and $e = X^{2} - 1$ with $ℙ[𝔼[e \mid X] = 0] = ℙ[X^{2} = 1] = 0$.

**Note.** Section 2.28 uses part 4 of Theorem 2.4, then gives a counterexample in the following paragraph. The printed reference “Theorem 2.4.4” denotes part 4 of Theorem 2.4. Section 2.28 Limitations of the Best Linear Projection. Source passage: Ch_02/Ch_02.md, lines 1602-1602; proof lines 1601-1601, 1604-1604; manuscript p. 46.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L1739-L1762)
