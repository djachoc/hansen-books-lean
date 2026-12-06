[Econometrics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.4

**Depends on:** Theorem 14.6

**Regime.** strictly stationary and ergodic e_t in R^m with E&#124;&#124;e_t&#124;&#124; < infty and summable matrix norms sum\_{l=0}^infty &#124;&#124;Theta_l&#124;&#124; < infty

**Delivers.** strict stationarity and ergodicity of the linear process Y_t = sum\_{l=0}^infty Theta_l e\_{t-l}

**Statement.**
**Theorem 15.4** If $e _ {t} \in ℝ^{m}$ is strictly stationary, ergodic, $𝔼\left\Vert e _ {t}\right\Vert\lt\infty$, and $\sum _ {\ell=0}^{\infty}\left\Vert\Theta _ {\ell}\right\Vert\lt\infty$, then $Y _ {t}=\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell}$ is strictly stationary and ergodic.

**Proof.** Not proved in source. The book says: "The proof of Theorem 15.4 is a straightforward extension of Theorem 14.6 so is omitted."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 15.4): Let $\Vert\cdot\Vert$ on $ℝ^m$ and the matrix norm $\Vert\Theta _ {\ell}\Vert$ be compatible ($\Vert\Theta _ {\ell}v\Vert \le \Vert\Theta _ {\ell}\Vert\thinspace\Vert v\Vert$ for all $v \in ℝ^m$; by equivalence of finite-dimensional norms, $\sum _ {\ell=0}^{\infty} \Vert\Theta _ {\ell}\Vert \lt \infty$ is independent of the chosen norms). Both $𝔼\Vert e _ t\Vert \lt \infty$ and $\sum _ {\ell=0}^{\infty} \Vert\Theta _ {\ell}\Vert \lt \infty$ are necessary in general: if $e _ t$ are i.i.d. Rademacher vectors and $\Theta _ {\ell} = 𝑰 _ m$, then $\sum _ {\ell=0}^N e _ {t-\ell}$ diverges $ℙ$-a.s. *Proof*: Fix $t \in ℤ$. By strict stationarity of $(e _ s) _ {s \in ℤ}$, $𝔼\Vert e _ {t-\ell}\Vert = 𝔼\Vert e _ 0\Vert \lt \infty$ for all ${\ell \ge 0}$. Applying Tonelli's theorem for nonnegative series and norm compatibility gives $𝔼\big[\sum _ {\ell=0}^{\infty} \Vert\Theta _ {\ell}e _ {t-\ell}\Vert\big] = \sum _ {\ell=0}^{\infty} 𝔼\Vert\Theta _ {\ell}e _ {t-\ell}\Vert \le \big(\sum _ {\ell=0}^{\infty} \Vert\Theta _ {\ell}\Vert\big)𝔼\Vert e _ 0\Vert \lt \infty$. Hence the event $\Omega _ t := \lbrace\omega \in \Omega : \sum _ {\ell=0}^{\infty} \Vert\Theta _ {\ell}e _ {t-\ell}(\omega)\Vert \lt \infty\rbrace$ satisfies $ℙ(\Omega _ t) = 1$, and by completeness of $(ℝ^m, \Vert\cdot\Vert)$ the partial sums $S _ {t,N} = \sum _ {\ell=0}^N \Theta _ {\ell}e _ {t-\ell}$ converge $ℙ$-a.s. (and in $L^1(\Omega; ℝ^m)$ since $𝔼\Vert Y _ t - S _ {t,N}\Vert \le 𝔼\Vert e _ 0\Vert\sum _ {\ell=N+1}^{\infty} \Vert\Theta _ {\ell}\Vert \to 0$). Define the Borel-measurable subset $C := \lbrace(x _ 0, x _ 1, \dots) \in (ℝ^m)^{ℕ _ 0} : \sum _ {\ell=0}^{\infty} \Vert\Theta _ {\ell}x _ {\ell}\Vert \lt \infty\rbrace$ of the product space $((ℝ^m)^{ℕ _ 0}, ℬ(ℝ^m)^{\otimes ℕ _ 0})$ and the measurable map $\psi : (ℝ^m)^{ℕ _ 0} \to ℝ^m$ by $\psi(x) := \sum _ {\ell=0}^{\infty} \Theta _ {\ell}x _ {\ell}$ on $C$ and $\psi(x) := 0$ off $C$. On the full-measure intersection $\Omega^\ast = \bigcap _ {t \in ℤ} \Omega _ t$ ($ℙ(\Omega^\ast) = 1$), $Y _ t = \psi(e _ t, e _ {t-1}, \dots)$ for all $t \in ℤ$; applying `Theorem 14.5` (extended verbatim to $ℝ^m$-valued sequences via cylindrical $\sigma$-algebras) shows that $(Y _ t) _ {t \in ℤ}$ is strictly stationary and ergodic.

**Note.** Section 15.4 Multivariate Wold Decomposition. Source passage: Ch_15/Ch_15.md, lines 126-126; manuscript p. 514.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VectorLinearProcess.lean#L21-L65)
