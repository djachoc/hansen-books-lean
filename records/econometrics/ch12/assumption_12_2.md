[Econometrics: records](../README.md) / [`ch12`](README.md)

### Assumption 12.2

**Depends on:** Assumption 12.1

**Statement.**
**Assumption 12.2** In addition to Assumption 12.1,

1. $𝔼\left[Y _ {1}^{4}\right]\lt\infty$.
2. $𝔼\Vert X\Vert^{4}\lt\infty$.
3. $𝔼\Vert Z\Vert^{4}\lt\infty$.
4. $\Omega=𝔼\left[Z Z^{\prime} e^{2}\right]$ is positive definite.

**Note (addendum).** Mathematical completion: Under `Assumption 12.1` together with parts 1–3 of `Assumption 12.2` ($(Y _ {1}, X, Z) \in L^{4}(ℙ){}$), `Result (Minkowski's Inequality B.34)` gives $(𝔼[e^{4}])^{1/4} \le (𝔼[Y _ {1}^{4}])^{1/4} + \Vert\beta\Vert(𝔼\Vert X\Vert^{4})^{1/4} \lt \infty$, and `Result (Cauchy-Schwarz Inequality B.32)` gives $𝔼\Vert Ze\Vert^{2} \le (𝔼\Vert Z\Vert^{4})^{1/2}(𝔼[e^{4}])^{1/2} \lt \infty$, ensuring that the moment score $Z _ {i}e _ {i}$ lies in $L^{2}(ℙ; ℝ^{\ell})$ so $\Omega := 𝔼[ZZ^{\prime}e^{2}]$ is finite and symmetric positive semidefinite. Note that for `Theorem 12.2` alone (asymptotic normality of $\widehat{\beta} _ {2\mathrm{sls}}$), finite fourth moments of $(Y _ {1}, X, Z)$ are sufficient but *stronger* than necessary: `Assumption 12.1` plus direct $L^{2}$ integrability $𝔼[\Vert Z\Vert^{2}e^{2}] \lt \infty$ already suffices for the Lindeberg–Lévy CLT (`Theorem 6.3`), whereas parts 1–3 ($𝔼[Y _ {1}^{4}], 𝔼\Vert X\Vert^{4}, 𝔼\Vert Z\Vert^{4} \lt \infty$) are a convenient sufficient (not a necessary) condition used in `Theorem 12.3` and `Theorem 12.8` so that $Z _ {i}Z _ {i}^{\prime}e _ {i}^{2} \in L^{1}(ℙ)$ and the cross-terms $Z _ {i}Z _ {i}^{\prime}X _ {i}^{\prime}e _ {i}$ and $\Vert Z _ {i}\Vert^{2}\Vert X _ {i}\Vert^{2}$ obey the WLLN! Finally, part 4 (${\Omega \gt 0}$) rules out a.s. vanishing of $(c^{\prime}Z)e$ for $c \neq 0$ (and holds automatically under part 5 of `Assumption 12.1` whenever $𝔼[e^{2} \mid Z] \ge \underline{\sigma}^{2} \gt 0$ $ℙ$-a.s., since $\Omega = 𝔼[ZZ^{\prime}𝔼[e^{2} \mid Z]] \ge \underline{\sigma}^{2}𝑸 _ {ZZ} \gt 0$).

**Note.** Strengthens Assumption 12.1 with finite fourth moments of $Y _ 1$, $X$, and $Z$, and positive definiteness of $\Omega = 𝔼[ZZ'e^2]$. Section 12.16 Asymptotic Distribution of 2SLS. Source passage: Ch_12/Ch_12.md, lines 1028-1033; manuscript p. 353.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L2064-L2079)
