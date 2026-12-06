[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.1

**Depends on:** Definition 14.2

**Regime.** i.i.d. sequence Y_t; no moment condition

**Delivers.** strict stationarity of Y_t

**Statement.**
**Theorem 14.1** If $Y _ {t}$ is i.i.d., then it strictly stationary.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.1): Let $(e _ t) _ {t \in ℤ}$ be a sequence of mutually independent and identically distributed random vectors on $(\Omega, ℱ, ℙ)$ taking values in $(ℝ^m, ℬ(ℝ^m))$ with common marginal law $\nu(A) := ℙ(e _ 0 \in A)$ for $A \in ℬ(ℝ^m)$ (no moment assumptions are needed). Fix $\ell \in ℕ _ 0$ and $t \in ℤ$, and let $\mu _ {t,\ell}$ and $\mu _ {0,\ell}$ denote the joint probability laws of $(e _ t, \dots, e _ {t+\ell})$ and $(e _ 0, \dots, e _ \ell)$ on $((ℝ^m)^{\ell+1}, ℬ((ℝ^m)^{\ell+1})) = ((ℝ^m)^{\ell+1}, \bigotimes _ {j=0}^\ell ℬ(ℝ^m))$. For any measurable rectangle $R = A _ 0 \times \cdots \times A _ \ell$ with $A _ j \in ℬ(ℝ^m)$, mutual independence and identical marginal laws give $\mu _ {t,\ell}(R) = ℙ(\bigcap _ {j=0}^\ell \lbrace e _ {t+j} \in A _ j\rbrace) = \prod _ {j=0}^\ell ℙ(e _ {t+j} \in A _ j) = \prod _ {j=0}^\ell \nu(A _ j) = \mu _ {0,\ell}(R)$. Let $𝒜 _ 0$ be the collection of finite disjoint unions of such measurable rectangles; because $(A _ 0 \times \cdots \times A _ \ell) \cap (B _ 0 \times \cdots \times B _ \ell) = (A _ 0 \cap B _ 0) \times \cdots \times (A _ \ell \cap B _ \ell)$ and the complement of a rectangle is a finite disjoint union of rectangles, $𝒜 _ 0$ is a Boolean algebra generating $\bigotimes _ {j=0}^\ell ℬ(ℝ^m)$, and finite additivity gives $\mu _ {t,\ell}(E) = \mu _ {0,\ell}(E)$ for all $E \in 𝒜 _ 0$. Let $ℳ := \lbrace E \in \bigotimes _ {j=0}^\ell ℬ(ℝ^m) : \mu _ {t,\ell}(E) = \mu _ {0,\ell}(E)\rbrace$; by continuity of probability measures from below and above along monotone sequences, $ℳ$ is a monotone class containing $𝒜 _ 0$, so Halmos's Monotone Class Theorem (Bass (2024, Theorem 2.10)) yields $ℳ = \bigotimes _ {j=0}^\ell ℬ(ℝ^m)$, proving $(e _ t, \dots, e _ {t+\ell}) \stackrel{d}{=} (e _ 0, \dots, e _ \ell)$ and hence strict stationarity (`Definition 14.2`). Identical distribution cannot be dropped (strict stationarity forces equal marginals), nor can independence: if $e _ 0, e _ 1 \sim \mathrm{N}(0, 1)$ are independent and we set $e _ {2k} = e _ 0$, $e _ {2k+1} = e _ 1$ for $k \ge 1$ except $e _ 2 = e _ 1$, every $e _ t \sim \mathrm{N}(0, 1)$ is identically distributed yet $(e _ 0, e _ 1)$ has independent components while $(e _ 1, e _ 2) = (e _ 1, e _ 1)$ does not, violating strict stationarity.

**Note.** Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 131-131; manuscript p. 449.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Stationarity.lean#L71-L86)
