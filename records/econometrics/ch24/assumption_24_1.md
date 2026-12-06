[Econometrics: records](../README.md) / [`ch24`](README.md)

### Assumption 24.1

**Depends on:** Definition (24.11 quantile treatment effect and quantile regression derivative)

**Regime.** binary treatment response model Y = h(D, X, U) with scalar unobserved error U, causal effect C(x, u) and response h(D, X, u) monotonically increasing in u, and D independent of U given X

**Statement.**
**Assumption 24.1 Conditions for Quantile Causal Effect**

1. The error $U$ is real valued.
2. The causal effect $C(x, u)$ is monotonically increasing in $u$.
3. The treatment response $h(D, X, u)$ is monotonically increasing in $u$.
4. Conditional on $X$ the random variables $D$ and $U$ are independent.

**Note (addendum).** Mathematical completion: Rigorous application of `Assumption 24.1` in `Theorem 24.5` additionally requires: (1) $\tau \in (0, 1)$ and overlap $0 \lt ℙ[D = 1 \mid X = x] \lt 1$ ($P _ {X}$-a.s.) so conditional quantiles given $(D = d, X = x)$ are uniquely defined for both $d \in \lbrace0, 1\rbrace$; and (2) nothing beyond the monotonicity in parts 2 and 3, with no continuity of $u \mapsto C(x, u)$ or $u \mapsto h(d, x, u)$ ($d \in \lbrace0, 1\rbrace$): left-continuity of these maps under the generalized quantile $ℚ _ {\tau}$ (or strict monotonicity together with continuous strictly increasing $F _ {U \mid X}(\cdot \mid x)$ under `Definition 24.2`) is needed only for the book's intermediate display lines that apply `Result (24.4 monotone equivariance of conditional quantiles)`, because with $q := ℚ _ {\tau}[U \mid X = x]$ every nondecreasing $\varphi : ℝ \to ℝ$ has $ℚ _ {\tau}[\varphi(U) \mid X = x] = \varphi(q)$ if $F _ {U \mid X}(q- \mid x) \lt \tau$ and $ℚ _ {\tau}[\varphi(U) \mid X = x] = \varphi(q-)$ if $F _ {U \mid X}(q- \mid x) = \tau$, and both values are additive in $\varphi$. Algebraically, since $h(1, x, u) = h(0, x, u) + C(x, u)$, nondecreasingness of $u \mapsto h(0, x, u)$ and $u \mapsto C(x, u)$ automatically implies nondecreasingness of $u \mapsto h(1, x, u)$, whereas $h(0, x, u)$ and $h(1, x, u)$ can both be strictly increasing while $C(x, u)$ is strictly decreasing (e.g., $h(0, x, u) = 2u$ and $h(1, x, u) = u + 1$ give $C(x, u) = 1 - u$).

**Note.** Subsequent commentary refers to Assumptions 24.1.2 and 24.1.3 as monotonicity conditions (noting that while a single monotonicity assumption is similar to a normalization, the two together are a substantive restriction) and to Assumption 24.1.4 as conditional independence. Section 24.11 Quantile Causal Effects. Source passage: Ch_24/Ch_24.md, lines 507-512; manuscript p. 803.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L598-L610)
