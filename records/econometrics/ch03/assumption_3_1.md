[Econometrics: records](../README.md) / [`ch03`](README.md)

### Assumption 3.1

**Depends on:** Definition (3.2 dataset and sample)

**Regime.** Identically distributed observations from a common distribution F.

**Statement.**
**Assumption 3.1** The variables $\left\lbrace\left(Y _ {1}, X _ {1}\right), \ldots,\left(Y _ {i}, X _ {i}\right), \ldots,\left(Y _ {n}, X _ {n}\right)\right\rbrace$ are **identically distributed**; they are draws from a common distribution $F$.

**Note (addendum).** Mathematical completion: Formally, $(Y _ {i}, X _ {i}) : (\Omega, ℱ, ℙ) \to ℝ \times ℝ^{k}$ ($1 \le i \le n$) are Borel-measurable random vectors sharing a common marginal Borel law $P _ {(Y _ {i}, X _ {i})} = F$ on $ℝ \times ℝ^{k}$. Note that `Assumption 3.1` imposes identical marginal distributions without requiring independence across $i$ (thus accommodating i.i.d. sampling, strictly stationary time series, and identically distributed cluster draws), while well-posedness of the common projection parameter $\beta = (\int xx^{\prime}\thinspace dF(y, x))^{-1}\int xy\thinspace dF(y, x)$ additionally requires $\int (y^{2} + \Vert x\Vert _ {2}^{2})\thinspace dF(y, x) \lt \infty$ and $\int xx^{\prime}\thinspace dF(y, x) \gt 0$ (`Assumption 2.1`).

**Note.** Section 3.2 Samples. Source passage: Ch_03/Ch_03.md, lines 26-26; manuscript p. 61.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L130-L136)
