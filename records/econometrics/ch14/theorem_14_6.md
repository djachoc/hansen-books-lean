[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.6

**Depends on:** Definition 14.2, Definition 14.3, Definition (14.6 infinite-order moving average transformation), Definition (14.7 ergodicity)

**Regime.** strictly stationary and ergodic Y_t with E&#124;Y&#124; < infty; absolutely summable coefficients sum\_{j=0}^infty &#124;a_j&#124; < infty

**Delivers.** strict stationarity and ergodicity of infinite-order moving average X_t = sum\_{j=0}^infty a_j Y\_{t-j}

**Statement.**
**Theorem 14.6** If $Y _ {t}$ is strictly stationary, ergodic, $𝔼\vert Y\vert\lt\infty$, and $\sum _ {j=0}^{\infty}\left\vert a _ {j}\right\vert\lt\infty$ then $X _ {t}=\sum _ {j=0}^{\infty} a _ {j} Y _ {t-j}$ is strictly stationary and ergodic.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.6): Assume $(Y _ t) _ {t \in ℤ}$ is a scalar strictly stationary and ergodic process with $𝔼\vert Y _ t\vert \lt \infty$ and $\sum _ {j=0}^\infty \vert a _ j\vert \lt \infty$ (the proof extends verbatim to $Y _ t \in ℝ^m$ and matrices $A _ j \in ℝ^{q \times m}$ with $\sum _ {j=0}^\infty \Vert A _ j\Vert \lt \infty$, as used in `Theorem 15.4`). As established in the completion of `Theorem 14.3` via Tonelli's theorem, for each $t \in ℤ$ the event $\Omega _ t := \lbrace\omega \in \Omega : \sum _ {j=0}^\infty \vert a _ j\vert\vert Y _ {t-j}(\omega)\vert \lt \infty\rbrace$ satisfies $ℙ(\Omega _ t) = 1$, so the countable intersection $\Omega^\ast := \bigcap _ {t \in ℤ} \Omega _ t$ also satisfies $ℙ(\Omega^\ast) = 1$, and $X _ t = \sum _ {j=0}^\infty a _ j Y _ {t-j}$ converges absolutely on $\Omega^\ast$ (and in $L^1(\Omega, ℱ, ℙ){}$). Define the deterministic Borel-measurable set $D := \lbrace u = (u _ 0, u _ 1, \dots) \in ℝ^{ℕ _ 0} : \sum _ {j=0}^\infty \vert a _ j\vert\vert u _ j\vert \lt \infty\rbrace \in ℬ(ℝ)^{\otimes ℕ _ 0}$ and Borel-measurable map $\phi : ℝ^{ℕ _ 0} \to ℝ$ by $\phi(u) := \sum _ {j=0}^\infty a _ j u _ j$ for $u \in D$ and $\phi(u) := 0$ for $u \notin D$. Setting $\widetilde{X} _ t := \phi(Y _ t, Y _ {t-1}, \dots)$ for all $t \in ℤ$, `Theorem 14.5` immediately implies that $(\widetilde{X} _ t) _ {t \in ℤ}$ is strictly stationary and ergodic; since $ℙ(\forall t \in ℤ,\thinspace X _ t = \widetilde{X} _ t) \ge ℙ(\Omega^\ast) = 1$, the sequence laws of $(X _ t) _ {t \in ℤ}$ and $(\widetilde{X} _ t) _ {t \in ℤ}$ on $(ℝ^{ℤ}, ℬ(ℝ)^{\otimes ℤ})$ are identical ($ℙ _ X = ℙ _ {\widetilde{X}}$), so $(X _ t) _ {t \in ℤ}$ is strictly stationary and ergodic.

**Note.** Presented immediately after Theorem 14.5 as an application of Theorems 14.3 and 14.5 to the convergent moving average transformation (14.3). Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 208-208; manuscript p. 451.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Stationarity.lean#L207-L215)
