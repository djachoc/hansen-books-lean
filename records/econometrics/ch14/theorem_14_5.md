[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.5

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition (14.7 time-shift invariant and trivial events), Theorem 14.2

**Regime.** strictly stationary and ergodic Y_t in R^m; transformation X_t = phi(Y_t, Y\_{t-1}, Y\_{t-2}, ...); no moment condition

**Delivers.** strict stationarity and ergodicity of transformed process X_t

**Statement.**
**Theorem 14.5** If $Y _ {t} \in ℝ^{m}$ is strictly stationary and ergodic and $X _ {t}=$ $\phi\left(Y _ {t}, Y _ {t-1}, Y _ {t-2}, \ldots\right)$ is a random vector, then $X _ {t}$ is strictly stationary and ergodic.

**Proof.**
Strict stationarity follows from Theorem 14.2. Let $\widetilde{Y} _ {t}$ and $\widetilde{X} _ {t}$ be the histories of $Y _ {t}$ and $X _ {t}$. Write $X _ {t}=\phi\left(\widetilde{Y} _ {t}\right)$. Let $A$ be an invariant event for $X _ {t}$. We want to show $ℙ[A]=0$ or 1 . The event $A$ is a collection of $\widetilde{X} _ {t}$ histories, and occurs if and and only if an associated collection of $\widetilde{Y} _ {t}$ histories occur. That is, for some sets $G$ and $H$,

$$
    A=\left\lbrace\widetilde{X} _ {t} \in G\right\rbrace=\left\lbrace\phi\left(\widetilde{Y} _ {t}\right) \in G\right\rbrace=\left\lbrace\widetilde{Y} _ {t} \in H\right\rbrace .
$$

The assumption that $A$ is invariant means it is unaffected by the time shift, thus can be written as

$$
    A=\left\lbrace\widetilde{X} _ {t+\ell} \in G\right\rbrace=\left\lbrace\widetilde{Y} _ {t+\ell} \in H\right\rbrace .
$$

This means the event $\left\lbrace\widetilde{Y} _ {t+\ell} \in H\right\rbrace$ is invariant. Since $Y _ {t}$ is ergodic the event has probability 0 or 1. Hence $ℙ[A]=0$ or 1, as desired.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.5): Strict stationarity of $(X _ t) _ {t \in ℤ}$ holds by `Theorem 14.2`. To make the shift-invariance step $H = \Phi^{-1}(G)$ on p. 499 completely explicit in Lean 4 (Walters (1982, Theorem 1.5)), let $(\Omega _ Y, 𝒢 _ Y) := ((ℝ^m)^{ℤ}, ℬ(ℝ^m)^{\otimes ℤ})$ and $(\Omega _ X, 𝒢 _ X) := ((ℝ^q)^{ℤ}, ℬ(ℝ^q)^{\otimes ℤ})$ with left-shift operators $(T _ Y y) _ t := y _ {t+1}$ and $(T _ X x) _ t := x _ {t+1}$. Given Borel-measurable $\phi : (ℝ^m)^{ℕ _ 0} \to ℝ^q$, define the sequence-level lift $\Phi : \Omega _ Y \to \Omega _ X$ coordinatewise by $(\Phi(y)) _ t := \phi(y _ t, y _ {t-1}, y _ {t-2}, \dots)$ for each $t \in ℤ$. Since every coordinate projection $\pi _ t \circ \Phi$ is a composition of $\phi$ with measurable coordinate maps on $\Omega _ Y$, $\Phi$ is $(𝒢 _ Y, 𝒢 _ X)$-measurable, and the canonical process path $X(\omega) = (X _ t(\omega)) _ {t \in ℤ}$ satisfies $X = \Phi \circ Y$, so $ℙ _ X = ℙ _ Y \circ \Phi^{-1}$. Crucially, $\Phi$ intertwines the shifts: for every $y \in \Omega _ Y$ and $t \in ℤ$, $(T _ X(\Phi(y))) _ t = (\Phi(y)) _ {t+1} = \phi(y _ {t+1}, y _ t, y _ {t-1}, \dots) = \phi((T _ Y y) _ t, (T _ Y y) _ {t-1}, \dots) = (\Phi(T _ Y y)) _ t$, i.e., $T _ X \circ \Phi = \Phi \circ T _ Y$. Now let $G \in 𝒢 _ X$ be any $T _ X$-invariant event ($T _ X^{-1}(G) = G$) and set $H := \Phi^{-1}(G) \in 𝒢 _ Y$; by the intertwining identity, $T _ Y^{-1}(H) = T _ Y^{-1}(\Phi^{-1}(G)) = (\Phi \circ T _ Y)^{-1}(G) = (T _ X \circ \Phi)^{-1}(G) = \Phi^{-1}(T _ X^{-1}(G)) = \Phi^{-1}(G) = H$, so $H$ is a $T _ Y$-invariant event in $𝒢 _ Y$. By ergodicity of $(Y _ t) _ {t \in ℤ}$, $ℙ _ X(G) = ℙ _ Y(\Phi^{-1}(G)) = ℙ _ Y(H) \in \lbrace0, 1\rbrace$, proving ergodicity of $(X _ t) _ {t \in ℤ}$.

**Note.** Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 204-204; proof lines 2218-2230; manuscript p. 451.

**Note (references).** (1) Walters, Peter (1982): *An Introduction to Ergodic Theory*, Springer. · [DOI 10.1007/978-1-4612-5775-2](https://doi.org/10.1007/978-1-4612-5775-2) · [ISBN 0-387-90599-5](https://openlibrary.org/isbn/0387905995)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Stationarity.lean#L198-L205)
