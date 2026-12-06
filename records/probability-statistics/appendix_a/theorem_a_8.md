[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.8

**Depends on:** Definition A.10, Definition A.11

**Regime.** deterministic; positive real arguments a > 0, x > 0, and real exponent b

**Delivers.** product and power identities, values at 1 and e, strict monotonicity, and concavity of log(x)

**Statement.**
**Theorem A.8** **Properties of the logarithm**

1. $\log (a b)=\log (a)+\log (b)$
2. $\log \left(a^{b}\right)=b \log (a)$
3. $\log (1)=0$
4. $\log (e)=1$
5. $\log (x)$ is strictly increasing on $ℝ _ {+}$ and concave.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.8): Implicit domain hypotheses are $a \gt 0, b \gt 0$ in item 1 (for $a, b \lt 0$, $\log(ab)$ is defined while $\log(a), \log(b)$ are not), $a \gt 0$ and $b \in ℝ$ in item 2 (with $a^{b} := \exp(b \log a){}$), and $ℝ _ {+} := (0, \infty)$ in item 5 (`Real.log_mul`, `Real.log_rpow`, `Real.log_one`, `Real.log_exp`, `Real.strictMonoOn_log`, and `strictConcaveOn_log_Ioi` in `Mathlib`; Rudin (1976, Theorem 8.6)). *Proofs* via `Theorem A.7` and `Definition A.11`: (1) $\exp(\log(a) + \log(b)) = \exp(\log(a))\exp(\log(b)) = ab = \exp(\log(ab))$, and injectivity of $\exp$ gives $\log(ab) = \log(a) + \log(b)$; (2) $\log(a^{b}) = \log(\exp(b \log a)) = b \log(a)$; (3) $\exp(0) = 1$ gives $\log(1) = 0$; (4) $\exp(1) = e$ gives $\log(e) = 1$; (5) if $0 \lt x \lt y$, strict monotonicity of $\exp$ prevents $\log(x) \ge \log(y)$ (else $x = \exp(\log x) \ge \exp(\log y) = y$), so $\log(x) \lt \log(y)$, and for $x, y \gt 0$ ($x \ne y$) and $\lambda \in (0, 1)$, strict convexity of $\exp$ (`Theorem A.7` item 5) at $u = \log x \ne v = \log y$ gives $\exp(\lambda u + (1 - \lambda)v) \lt \lambda x + (1 - \lambda)y$, to which applying strictly increasing $\log$ yields strict concavity $\lambda \log(x) + (1 - \lambda)\log(y) \lt \log(\lambda x + (1 - \lambda)y)$ (with equality at $x = y$ or ${\lambda \in \lbrace0, 1\rbrace}$). Strict concavity of $\log$ immediately yields the weighted AM–GM and Young inequalities (`hansen_2022_econometrics :: Result (Geometric Mean Inequality B.4)`), namely $uv \le u^{p}/p + v^{q}/q$ for $u, v \ge 0$ and $p, q \gt 1$ with ${1}/p + 1/q = 1$ (apply concavity of $\log$ to $u^{p}, v^{q} \gt 0$ with weights ${1}/p, 1/q$), while for any convex $\varphi : I \to ℝ$ on an interval $I$, supporting-line subgradient bounds yield Jensen's inequality (`Theorem 2.12`; `hansen_2022_econometrics :: Result (Jensen's Inequality B.2)` and `hansen_2022_econometrics :: Result (Jensen's Inequality B.27)`).

**Note.** Section A.5 Logarithm. Source passage: Appendix_A/Appendix_A.md, lines 114-120; manuscript p. 374.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L111-L122). Also: [`theorem_A_8_part1`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L80-L84), [`theorem_A_8_part5`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L104-L109)
