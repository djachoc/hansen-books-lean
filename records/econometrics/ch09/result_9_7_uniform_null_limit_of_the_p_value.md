[Econometrics: records](../README.md) / [`ch09`](README.md)

### Result (9.7 uniform null limit of the p-value)

**Depends on:** Definition (9.7 asymptotic p-value), Definition (9.3 asymptotic null distribution)

**Regime.** Under the null hypothesis, T converges in distribution to a variable with continuous, strictly increasing distribution function G. No moment condition is stated.

**Delivers.** Convergence in distribution of the asymptotic p-value to the uniform distribution on [0,1].

**Statement.**
Thus $p \xrightarrow[d]{ } \mathrm{U}[0,1]$.

**Proof.**
Furthermore, the asymptotic p-value has a very convenient asymptotic null distribution. Since $T \xrightarrow[d]{ }$ $\xi$ under $ℍ _ {0}$, then $p=1-G(T) \xrightarrow[d]{ } 1-G(\xi)$, which has the distribution

$$
    \begin{aligned}
    ℙ[1-G(\xi) \leq u] & =ℙ[1-u \leq G(\xi)] \cr
    & =1-ℙ\left[\xi \leq G^{-1}(1-u)\right] \cr
    & =1-G\left(G^{-1}(1-u)\right) \cr
    & =1-(1-u) \cr
    & =u,
    \end{aligned}
$$

which is the uniform distribution on $[0,1]$. (This calculation assumes that $G(u)$ is strictly increasing which is true for conventional asymptotic distributions such as the normal.)

**Note (addendum).** Mathematical completion (proof under mere continuity of $G$ without strict monotonicity, and failure under atoms): Continuity of $G : ℝ \to [0, 1]$ on $ℝ$ alone—without strict monotonicity on zero-probability intervals—is both necessary and sufficient for $1 - G(\xi) \sim \mathrm{U}[0, 1]$ and $p = 1 - G(T) \xrightarrow{d} \mathrm{U}[0, 1]$. *Complete proof*: Assume $T \xrightarrow{d} \xi$ under $ℍ _ {0}$ where $G(x) := ℙ[\xi \le x]$ is continuous on $ℝ$. First, because $x \mapsto 1 - G(x)$ is continuous on $ℝ$, the Continuous Mapping Theorem (`Theorem 6.7`) gives $p = 1 - G(T) \xrightarrow{d} 1 - G(\xi)$. Second, fix any $u \in (0, 1)$ and let $q(1 - u) := \inf\lbrace x \in ℝ : G(x) \ge 1 - u\rbrace \in ℝ$ be the generalized quantile (`hansen_2022_probabilitystatistics :: Definition 11.2`). Continuity of $G$ implies $G(q(1 - u)) = 1 - u$ and $ℙ[\xi = q(1 - u)] = 0$, while right-continuity yields the exact Galois equivalence $G(x) \ge 1 - u \iff x \ge q(1 - u)$ for all $x \in ℝ$ even if $G$ has flat segments (van der Vaart (1998, Lemma 21.1)). Therefore $ℙ[1 - G(\xi) \le u] = ℙ[G(\xi) \ge 1 - u] = ℙ[\xi \ge q(1 - u)] = 1 - ℙ[\xi \lt q(1 - u)] = 1 - G(q(1 - u)) = u$ for all $u \in (0, 1)$ (with $ℙ[1 - G(\xi) \le u] = 0$ for $u \le 0$ and ${1}$ for $u \ge 1$), proving $1 - G(\xi) \sim \mathrm{U}[0, 1]$. *Counterexample without continuity*: If $\xi \sim \mathop{\mathrm{Bernoulli}}\nolimits(1/2)$, $1 - G(\xi) \in \lbrace0, 1/2\rbrace$ is discrete (anti-conservative: $ℙ[1 - G(\xi) \le u] \ge u$ for all $u \in [0, 1]$, e.g. $= \frac{1}{2} \gt u$ for $u \in [0, \frac{1}{2}){}$) rather than $\mathrm{U}[0, 1]$, and for $T _ {n} := \xi - n^{-1} \xrightarrow{d} \xi$, jump discontinuities of $G$ at ${0}$ and ${1}$ break `Theorem 6.7` since $1 - G(T _ {n}) \in \lbrace1/2, 1\rbrace$ fails even to converge to $1 - G(\xi)$.

**Note.** The paragraph and aligned probability calculation before the conclusion derive the limit under the null. Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 203-203; proof lines 190-202; manuscript p. 227.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L639-L678). Also: [`result_9_7_uniform_null_limit_p_converse`](../../../lean/Hansen_METRICS/Ch09/NullTestsAndEquivalences.lean#L680-L723)
