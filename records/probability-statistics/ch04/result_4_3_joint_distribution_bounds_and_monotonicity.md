[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Result (4.3 joint distribution bounds and monotonicity)

**Depends on:** Definition 4.2

**Regime.** Bivariate distribution function with no moment condition.

**Delivers.** Monotonicity in each argument and bounds between zero and one.

**Statement.**
The properties of the joint distribution function are similar to the univariate case. The distribution function is weakly increasing in each argument and satisfies $0 \leq F(x, y) \leq 1$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof and complete bivariate CDF characterization): (1) *Proof of stated properties*: For any $(x, y) \in ℝ^{2}$, $\emptyset \subseteq \lbrace X \le x, Y \le y\rbrace \subseteq \Omega$ implies $0 = ℙ[\emptyset] \le F(x, y) \le ℙ[\Omega] = 1$ (`Definition 1.1` and `Theorem 1.2`); if $x _ {1} \le x _ {2}$, then $\lbrace X \le x _ {1}, Y \le y\rbrace \subseteq \lbrace X \le x _ {2}, Y \le y\rbrace$ gives $F(x _ {1}, y) \le F(x _ {2}, y)$ by monotonicity of $ℙ$ (`Theorem 1.2`), and symmetrically $y _ {1} \le y _ {2} \implies F(x, y _ {1}) \le F(x, y _ {2})$. (2) *Complete Stieltjes characterization*: Beyond these stated properties, a function $F : ℝ^{2} \to [0, 1]$ is the joint distribution function of a bivariate random vector if and only if (cf. `Theorem 2.2`, Bass (2024, Proposition 21.1), and Davidson (1994, Example 8.17)) it satisfies: (i) right-continuity in each coordinate, $\lim _ {u \downarrow x, v \downarrow y} F(u, v) = F(x, y)$ (by continuity of $ℙ$ from above on $\bigcap _ {n=1}^{\infty}\lbrace X \le x + 1/n, Y \le y + 1/n\rbrace = \lbrace X \le x, Y \le y\rbrace$); (ii) boundary limits $\lim _ {x \to -\infty} F(x, y) = 0$ for each $y \in ℝ$, $\lim _ {y \to -\infty} F(x, y) = 0$ for each $x \in ℝ$, and $\lim _ {\min(x, y) \to +\infty} F(x, y) = 1$; and (iii) the 2-increasing (rectangle-nonnegativity) condition $\Delta _ {12}F := F(x _ {2}, y _ {2}) - F(x _ {1}, y _ {2}) - F(x _ {2}, y _ {1}) + F(x _ {1}, y _ {1}) \ge 0$ for all $x _ {1} \le x _ {2}$ and $y _ {1} \le y _ {2}$ (`Result (4.3 rectangle probability from the joint distribution)`). (3) *Why monotonicity without rectangle nonnegativity fails*: Unlike the univariate case (`Theorem 2.2` and Bass (2024, Proposition 21.2)), componentwise monotonicity, right-continuity, and all boundary limits do *not* suffice to define a bivariate CDF without $\Delta _ {12}F \ge 0$: the function $H(x, y) := \mathbb{1}\lbrace x \ge 0, y \ge 0, x + y \ge 1\rbrace$ takes values in $[0, 1]$, is weakly increasing and right-continuous in each argument, and satisfies $\lim _ {x \to -\infty} H(x, y) = \lim _ {y \to -\infty} H(x, y) = 0$ and $\lim _ {\min(x, y) \to +\infty} H(x, y) = 1$, yet assigns strictly negative rectangle mass $H(1, 1) - H(1, 0) - H(0, 1) + H(0, 0) = 1 - 1 - 1 + 0 = -1 \lt 0$ to $(0, 1] \times (0, 1]$, so no probability measure can have CDF $H$.

**Note.** Section 4.3 Bivariate Distribution Functions. Source passage: Ch_04/Ch_04.md, lines 37-37; manuscript p. 76.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L200-L209)
