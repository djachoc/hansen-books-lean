[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.4

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Theorem 14.14

**Regime.** i.i.d. sequence Y_t in R^m; no moment condition

**Delivers.** strict stationarity and ergodicity of Y_t

**Statement.**
**Theorem 14.4** If $Y _ {t} \in ℝ^{m}$ is i.i.d. then it strictly stationary and ergodic.

**Proof.**
See Theorem 14.14.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.4): Because the source defers `Theorem 14.4` to `Theorem 14.14` (which is also unproved in source), we supply a direct self-contained Kolmogorov / Carathéodory proof on the canonical sequence space that requires no moment assumptions (Davidson (1994, Theorem 13.17)). Let $(e _ t) _ {t \in ℤ}$ be i.i.d. in $(ℝ^m, ℬ(ℝ^m))$ with shift-invariant canonical law $ℙ _ e$ on $(\Omega _ 0, 𝒢) := ((ℝ^m)^{ℤ}, ℬ(ℝ^m)^{\otimes ℤ})$ under the left shift $(T u) _ t = u _ {t+1}$ (`Theorem 14.1`), and let $A \in 𝒢$ be any shift-invariant event ($T^{-1}(A) = A$, hence $T^{-k}(A) = A$ for all $k \in ℤ$). Let $𝒜 _ 0 \subseteq 𝒢$ be the Boolean algebra of finite-coordinate events depending on finitely many coordinates $\lbrace u _ j : \vert j\vert \le N\rbrace$ ($N \in ℕ _ 0$). Since $𝒢 = \sigma(𝒜 _ 0)$, for any ${\epsilon \gt 0}$ standard measure approximation (by showing $\lbrace E \in 𝒢 : \forall \epsilon \gt 0,\thinspace \exists B \in 𝒜 _ 0,\thinspace ℙ _ e(E \triangle B) \lt \epsilon\rbrace$ is a $\sigma$-algebra containing $𝒜 _ 0$) yields $N \in ℕ _ 0$ and $B \in \sigma(u _ j : \vert j\vert \le N)$ such that $ℙ _ e(A \triangle B) \lt \epsilon$. Set $k := 2N + 1$; then $T^{-k}(B) \in \sigma(u _ j : N + 1 \le j \le 3N + 1)$, whose coordinate index set is disjoint from $\lbrace-N, \dots, N\rbrace$. Because $(e _ t) _ {t \in ℤ}$ are mutually independent, the $\sigma$-algebras $\sigma(u _ j : \vert j\vert \le N)$ and $\sigma(u _ j : N + 1 \le j \le 3N + 1)$ are independent (by Monotone Class / $\pi\text{-}\lambda$ extension from rectangles, Bass (2024, Theorem 2.10)), so $ℙ _ e(B \cap T^{-k}(B)) = ℙ _ e(B)ℙ _ e(T^{-k}(B)) = ℙ _ e(B)^2$ by stationarity. Using $A = A \cap T^{-k}(A)$ and $(A \cap T^{-k}(A)) \triangle (B \cap T^{-k}(B)) \subseteq (A \triangle B) \cup T^{-k}(A \triangle B)$, stationarity gives $\vert ℙ _ e(A) - ℙ _ e(B)^2\vert \le ℙ _ e(A \triangle B) + ℙ _ e(T^{-k}(A \triangle B)) \lt 2\epsilon$, while $\vert ℙ _ e(A) - ℙ _ e(B)\vert \le ℙ _ e(A \triangle B) \lt \epsilon$. Letting ${\epsilon \downarrow 0}$ yields $ℙ _ e(A) = ℙ _ e(A)^2$, whence $ℙ _ e(A) \in \lbrace0, 1\rbrace$, establishing ergodicity (`Definition (14.7 time-shift invariant and trivial events)`).

**Note.** Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 200-200; proof lines 2216-2216; manuscript p. 451.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Ergodicity.lean#L159-L224)
