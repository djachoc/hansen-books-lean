[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Theorem 4.7

**Depends on:** Definition 4.11, Theorem 4.5

**Regime.** Independent real-valued random variables and separate real-valued functions of them. No moment condition.

**Delivers.** Independence of the transformed pair.

**Statement.**
**Theorem 4.7** If $X$ and $Y$ are independent then for any functions $g: ℝ \rightarrow ℝ$ and $h: ℝ \rightarrow ℝ, U=g(X)$ and $V=h(Y)$ are independent.

**Proof.**
For any $u \in ℝ$ and $v \in ℝ$ define the sets $A(u)=\lbrace x: g(x) \leq u\rbrace$ and $B(v)=\lbrace y: h(y) \leq v\rbrace$. The joint distribution of $(U, V)$ is

$$
    \begin{aligned}
    F _ {U, V}(u, v) & =ℙ[U \leq u, V \leq v] \cr
    & =ℙ[g(X) \leq u, h(Y) \leq v] \cr
    & =ℙ[X \in A(u), Y \in B(v)] \cr
    & =ℙ[X \in A(u)] ℙ[Y \in B(v)] \cr
    & =ℙ[g(X) \leq u] ℙ[h(Y) \leq v] \cr
    & =ℙ[U \leq u] ℙ[V \leq v] \cr
    & =F _ {U}(u) F _ {V}(v) .
    \end{aligned}
$$

Thus the distribution function factors, satisfying the definition of independence. The key is the fourth equality, which uses the fact that the events $\lbrace X \in A(u)\rbrace$ and $\lbrace Y \in B(v)\rbrace$ are independent, which can be shown by an extension of Theorem 4.5.

**Note (addendum).** Mathematical completion: Requires $g : ℝ \to ℝ$ and $h : ℝ \to ℝ$ to be Borel-measurable (`ProbabilityTheory.IndepFun.comp` in `Mathlib`; Davidson (1994, Theorem 10.3), Davidson (1994, Theorem 10.21), Bass (2024, Definition (independent sigma-fields))); without measurability, $U = g(X)$ and $V = h(Y)$ need not be random variables (for example, if $X \sim U[0, 1]$ on $([0, 1], ℬ([0, 1]), \lambda _ {1})$ and $g = \mathbb{1} _ {E}$ for a non-Borel Vitali set $E \subset [0, 1]$, then $A(1/2) = [0, 1] \setminus E \notin ℬ([0, 1])$ and $ℙ[U \le 1/2]$ is undefined). When $g$ and $h$ are Borel-measurable, $A(u) = g^{-1}((-\infty, u]) \in ℬ(ℝ)$ and $B(v) = h^{-1}((-\infty, v]) \in ℬ(ℝ)$ for all $u, v \in ℝ$, so the fourth equality $ℙ[X \in A(u), Y \in B(v)] = ℙ[X \in A(u)]ℙ[Y \in B(v)]$ holds for *all* distributions by the two-step Dynkin $\pi\text{-}\lambda$ proof given under `Definition 4.11` (or directly via `Theorem 4.5` applied to the bounded Borel functions $\mathbb{1} _ {A(u)}(X)$ and $\mathbb{1} _ {B(v)}(Y)$, since $\sigma(g(X)) \subseteq \sigma(X)$ and $\sigma(h(Y)) \subseteq \sigma(Y)$ inherit $\sigma(g(X)) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \sigma(h(Y))$ from $\sigma(X) {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} \sigma(Y)$, extending verbatim to Borel maps $g : ℝ^{m _ {X}} \to ℝ^{q _ {X}}$ and $h : ℝ^{m _ {Y}} \to ℝ^{q _ {Y}}$).

**Note.** Section 4.11 Independence. Source passage: Ch_04/Ch_04.md, lines 586-586; proof lines 588-602; manuscript p. 91.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/IndependenceAndCovariance.lean#L135-L141)
