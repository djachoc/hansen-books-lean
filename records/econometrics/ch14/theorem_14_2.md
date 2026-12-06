[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.2

**Depends on:** Definition 14.2

**Regime.** strictly stationary Y_t; measurable transformation X_t = phi(Y_t, Y\_{t-1}, Y\_{t-2}, ...) in R^q; no moment condition

**Delivers.** strict stationarity of transformed process X_t

**Statement.**
**Theorem 14.2** If $Y _ {t}$ is strictly stationary and $X _ {t}=\phi\left(Y _ {t}, Y _ {t-1}, Y _ {t-2}, \ldots\right) \in ℝ^{q}$ is a random vector then $X _ {t}$ is strictly stationary.

**Proof.**
Define $\widetilde{Y} _ {t}=\left(Y _ {t}, Y _ {t-1}, Y _ {t-2}, \ldots\right) \in ℝ^{m \times \infty}$ as the history of $Y _ {t}$ up to time $t$. Write $X _ {t}=\phi\left(\widetilde{Y} _ {t}\right)$. Let $B$ be the pre-image of $\left\lbrace X _ {t} \leq x\right\rbrace$ (the vectors $\widetilde{Y} \in ℝ^{m \times \infty}$ such that $\phi(\widetilde{Y}) \leq x$ ). Then

$$
    ℙ\left[X _ {t} \leq x\right]=ℙ\left[\phi\left(\widetilde{Y} _ {t}\right) \leq x\right]=ℙ\left[\widetilde{Y} _ {t} \in B\right] .
$$

Since $Y _ {t}$ is strictly stationary, $ℙ\left[\widetilde{Y} _ {t} \in B\right]$ is independent ${ }^{9}$ of $t$. This means that the distribution of $X _ {t}$ is independent of $t$. This argument can be extended to show that the distribution of $\left(X _ {t}, \ldots, X _ {t+\ell}\right)$ is independent of $t$. This means that $X _ {t}$ is strictly stationary as claimed.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.2): To formalize Footnote 9 cleanly in Lean 4 / `Mathlib` without assuming a finite lag cutoff, view $(Y _ t, Y _ {t-1}, \dots)$ as a measurable map $\Psi _ t : \Omega \to S$ into the countable product space $S := (ℝ^m)^{ℕ _ 0}$ equipped with the product Borel $\sigma$-algebra $𝒮 := \bigotimes _ {k=0}^\infty ℬ(ℝ^m)$, defined coordinatewise by $(\Psi _ t(\omega)) _ k := Y _ {t-k}(\omega)$, and assume $\phi : (S, 𝒮) \to (ℝ^q, ℬ(ℝ^q))$ is Borel measurable. Fix $t \in ℤ$ and $\ell \in ℕ _ 0$, and define the joint window map $\Xi _ {t,\ell} : \Omega \to (ℝ^m)^{ℕ _ 0}$ by $(\Xi _ {t,\ell}(\omega)) _ r := Y _ {t+\ell-r}(\omega)$ ($r \in ℕ _ 0$). For any cylinder rectangle $C = A _ 0 \times \cdots \times A _ N \times \prod _ {r \gt N} ℝ^m \in 𝒮$ ($A _ r \in ℬ(ℝ^m){}$), strict stationarity of $Y$ (`Definition 14.2`) gives $ℙ(\Xi _ {t,\ell} \in C) = ℙ((Y _ {t+\ell-N}, \dots, Y _ {t+\ell}) \in A _ N \times \cdots \times A _ 0) = ℙ((Y _ {\ell-N}, \dots, Y _ \ell) \in A _ N \times \cdots \times A _ 0) = ℙ(\Xi _ {0,\ell} \in C)$; since finite disjoint unions of such cylinder rectangles form an algebra generating $𝒮$, Halmos's Monotone Class Theorem (Bass (2024, Theorem 2.10)) implies equality of pushforward laws $ℙ \circ \Xi _ {t,\ell}^{-1} = ℙ \circ \Xi _ {0,\ell}^{-1}$ on all of $(S, 𝒮)$. Now define the deterministic map $H _ \ell : S \to (ℝ^q)^{\ell+1}$ by $H _ \ell(u _ 0, u _ 1, \dots) := (\phi(u _ \ell, u _ {\ell+1}, \dots), \phi(u _ {\ell-1}, u _ \ell, \dots), \dots, \phi(u _ 0, u _ 1, \dots))$, which is $(𝒮, ℬ((ℝ^q)^{\ell+1}))$-measurable because each shift $u \mapsto (u _ j, u _ {j+1}, \dots)$ has measurable coordinate projections. Observing that $(X _ t, X _ {t+1}, \dots, X _ {t+\ell}) = H _ \ell \circ \Xi _ {t,\ell}$ for all $t \in ℤ$, measurable pushforward invariance gives $ℙ((X _ t, \dots, X _ {t+\ell}) \in B) = ℙ(\Xi _ {t,\ell} \in H _ \ell^{-1}(B)) = ℙ(\Xi _ {0,\ell} \in H _ \ell^{-1}(B)) = ℙ((X _ 0, \dots, X _ \ell) \in B)$ for all $B \in ℬ((ℝ^q)^{\ell+1})$, proving strict stationarity of $(X _ t) _ {t \in ℤ}$.

**Note.** Section 14.5 Transformations of Stationary Processes. Source passage: Ch_14/Ch_14.md, lines 162-162; proof lines 2186-2192; manuscript p. 450.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Stationarity.lean#L162-L169)
