[Econometrics: records](../README.md) / [`ch12`](README.md)

### Assumption 12.1

**Depends on:** Definition (12.4 exogenous regressor and partitioned structural equation), Definition 12.1

**Statement.**
**Assumption 12.1**

1. The variables $\left(Y _ {1 i}, X _ {i}, Z _ {i}\right), i=1, \ldots, n$, are independent and identically distributed.
2. $𝔼\left[Y _ {1}^{2}\right]\lt\infty$.
3. $𝔼\Vert X\Vert^{2}\lt\infty$.
4. $𝔼\Vert Z\Vert^{2}\lt\infty$.
5. $𝔼\left[Z Z^{\prime}\right]$ is positive definite.
6. $𝔼\left[Z X^{\prime}\right]$ has full rank $k$.
7. $𝔼[Z e]=0$.

**Note (addendum).** Mathematical completion: In `Mathlib` / `MeasureTheory`, `Assumption 12.1` postulates an i.i.d. sequence $(Y _ {1i}, X _ {i}, Z _ {i}) _ {i \ge 1}$ of Borel-measurable random vectors on $(\Omega, ℱ, ℙ)$ with $(Y _ {1}, X, Z) \in L^{2}(ℙ; ℝ) \times L^{2}(ℙ; ℝ^{k}) \times L^{2}(ℙ; ℝ^{\ell})$ (`MemLp` with exponent ${2}$), together with a structural parameter $\beta \in ℝ^{k}$ defining $e _ {i} := Y _ {1i} - X _ {i}^{\prime}\beta$. Parts 2–4 automatically guarantee that all population expectations in parts 5–7 are finite (`Integrable` in $L^{1}(ℙ){}$): by `Result (Minkowski's Inequality B.34)`, $(𝔼[e^{2}])^{1/2} \le (𝔼[Y _ {1}^{2}])^{1/2} + \Vert\beta\Vert(𝔼\Vert X\Vert^{2})^{1/2} \lt \infty$; by `Result (Cauchy-Schwarz Inequality B.32)`, $𝔼\Vert ZZ^{\prime}\Vert _ {F} = 𝔼\Vert Z\Vert^{2} \lt \infty$, $𝔼\Vert ZX^{\prime}\Vert _ {F} \le (𝔼\Vert Z\Vert^{2})^{1/2}(𝔼\Vert X\Vert^{2})^{1/2} \lt \infty$, and $𝔼\Vert Ze\Vert \le (𝔼\Vert Z\Vert^{2})^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$. Notice also that part 6 ($\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k$) implicitly forces $\ell \ge k$, while part 7 ($𝔼[Z e] = 0$) requires only unconditional linear orthogonality rather than $𝔼[e \mid Z] = 0$ $ℙ$-a.s.

**Note.** Collects i.i.d. sampling, finite second moments of $(Y _ 1, X, Z)$, positive definiteness of $𝔼[Z Z']$, full column rank $k$ of $𝔼[Z X']$, and instrument exogeneity $𝔼[Z e] = 0$. Section 12.15 Consistency of 2SLS. Source passage: Ch_12/Ch_12.md, lines 972-980; manuscript p. 351.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L2047-L2062)
