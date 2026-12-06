[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Result (4.5 properties of joint densities)

**Depends on:** Definition 4.3

**Regime.** Bivariate joint density with no moment condition.

**Delivers.** Nonnegativity and unit total integral.

**Statement.**
Joint densities have similar properties to the univariate case. They are non-negative functions and integrate to one over $ℝ^{2}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of joint density properties): (1) *Nonnegativity*: When $F \in C^{2}(ℝ^{2})$ as in `Definition 4.3`, for any $(x, y) \in ℝ^{2}$ and $h \gt 0$, `Result (4.3 rectangle probability from the joint distribution)` gives $0 \le \frac{1}{4h^{2}}ℙ[x - h \lt X \le x + h, y - h \lt Y \le y + h] = \frac{F(x+h, y+h) - F(x+h, y-h) - F(x-h, y+h) + F(x-h, y-h)}{4h^{2}} \to \frac{\partial^{2} F}{\partial x \partial y}(x, y) = f(x, y)$ as $h \downarrow 0$, so $f(x, y) \ge 0$ everywhere. More generally, for any $f \in L^{1}(ℝ^{2})$ satisfying $ℙ[(X, Y) \in A] = \iint _ {A} f\thinspace dx\thinspace dy$ for all $A \in ℬ(ℝ^{2})$, taking $A = \lbrace f \lt 0\rbrace$ yields $0 \le ℙ[(X, Y) \in \lbrace f \lt 0\rbrace] = \iint _ {\lbrace f \lt 0\rbrace} f\thinspace dx\thinspace dy \le 0$, forcing $f \ge 0$ $\lambda _ {2}$-almost everywhere (Bass (2024, Proposition 8.1)), after which $f$ may be redefined as ${0}$ on $\lbrace f \lt 0\rbrace$. (2) *Unit integral*: Since $f \ge 0$ and $\mathbb{1} _ {(-M, M]^{2}} f \uparrow f$ pointwise as $M \uparrow \infty$, the Monotone Convergence Theorem (`Theorem A.25`; Bass (2024, Theorem 7.1)) and continuity of $ℙ$ from below on $(-M, M]^{2} \uparrow ℝ^{2}$ give $\int _ {-\infty}^{\infty}\int _ {-\infty}^{\infty} f(x, y)\thinspace dx\thinspace dy = \lim _ {M \to \infty} \int _ {-M}^{M}\int _ {-M}^{M} f(x, y)\thinspace dx\thinspace dy = \lim _ {M \to \infty} ℙ[-M \lt X \le M, -M \lt Y \le M] = ℙ[(X, Y) \in ℝ^{2}] = 1$ (cf. `Theorem 2.3`).

**Note.** Section 4.5 Probability Density Function. Source passage: Ch_04/Ch_04.md, lines 106-106; manuscript p. 79.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/JointAndConditional.lean#L267-L275)
