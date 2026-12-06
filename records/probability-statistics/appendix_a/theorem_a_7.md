[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.7

**Depends on:** Definition A.1, Definition A.5, Definition A.6, Definition A.8, Definition A.10

**Regime.** deterministic; real arguments x, a, b in R

**Delivers.** series value of e, limit representation, algebraic laws, positivity, strict monotonicity, and convexity of exp(x)

**Statement.**
**Theorem A.7** **Properties of the exponential function**

1. $e=e^{0}=\exp (0)=\sum _ {i=0}^{\infty} \frac{1}{i!}$
2. $\exp (x)=\lim _ {n \rightarrow \infty}\left(1+\frac{x}{n}\right)^{n}$
3. $\left(e^{a}\right)^{b}=e^{a b}$
4. $e^{a+b}=e^{a} e^{b}$
5. $\exp (x)$ is strictly increasing on $ℝ$, everywhere positive, and convex.

**Proof.** Not proved in source.

**Note (printed slip).** Item 1 prints $\text{'}e = e^{0} = \exp(0) = \sum _ {i=0}^{\infty} \frac{1}{i!}$'; read $\text{'}e = e^{1} = \exp(1) = \sum _ {i=0}^{\infty} \frac{1}{i!}$'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.7): Non-circular proofs of all five properties directly from `Definition A.10` for all $x, a, b \in ℝ$ (Rudin (1976, Theorem 8.6)): (1) Evaluating `Definition A.10` at $x = 1$ gives the corrected formula $e := e^{1} = \exp(1) = \sum _ {i=0}^{\infty} 1/i!$ (see printed-slip note; $x = 0$ gives $\exp(0) = 1$). (4) (`Real.exp_add` in `Mathlib`) Since $\sum _ {j=0}^{\infty} \vert a\vert^{j}/j!$ and $\sum _ {k=0}^{\infty} \vert b\vert^{k}/k!$ converge absolutely, Cauchy's product theorem for absolutely convergent series (Rudin (1976, Theorem 3.50)) and the binomial theorem $(a + b)^{m} = \sum _ {j=0}^{m} \binom{m}{j} a^{j} b^{m-j}$ give $\exp(a)\exp(b) = \sum _ {m=0}^{\infty} (\sum _ {j=0}^{m} \frac{a^{j}}{j!}\frac{b^{m-j}}{(m-j)!}) = \sum _ {m=0}^{\infty} \frac{1}{m!}\sum _ {j=0}^{m} \binom{m}{j} a^{j} b^{m-j} = \sum _ {m=0}^{\infty} (a + b)^{m}/m! = \exp(a + b)$. (5) (`Real.exp_pos`, `Real.exp_strictMono`, `strictConvexOn_exp` in `Mathlib`) For $x \gt 0$, all series terms are positive so $\exp(x) \gt 1 + x \gt 1 \gt 0$; by item 4, $\exp(x)\exp(-x) = \exp(0) = 1$, whence $\exp(-x) = 1/\exp(x) \gt 0$, proving $\exp(x) \gt 0$ on $ℝ$. If $x \lt y$, then $y - x \gt 0$ gives $\exp(y) = \exp(x)\exp(y - x) \gt \exp(x)$ (strictly increasing). Moreover, $\vert\exp(h) - 1\vert \le \sum _ {i=1}^{\infty} \vert h\vert^{i}/i! \le \vert h\vert\exp(\vert h\vert) \to 0$ as $h \to 0$ gives $\vert\exp(x + h) - \exp(x)\vert = \exp(x)\vert\exp(h) - 1\vert \to 0$ (continuity on $ℝ$), and $\frac{1}{2}(\exp(u) + \exp(v)) - \exp((u + v)/2) = \frac{1}{2}(\exp(u/2) - \exp(v/2))^{2} \ge 0$ (strictly ${\gt 0}$ for $u \ne v$) gives strict midpoint convexity: induction gives $\exp(\lambda u + (1 - \lambda)v) \le \lambda \exp(u) + (1 - \lambda)\exp(v)$ for dyadic rationals $\lambda = k/2^{m} \in [0, 1]$, continuity extends this to all $\lambda \in [0, 1]$, and for $u \ne v$, $\lambda \in (0, 1)$, choosing ${\delta \gt 0}$ with $[\lambda - \delta, \lambda + \delta] \subset [0, 1]$ and $z _ {\pm} := (\lambda \pm \delta)u + (1 - \lambda \mp \delta)v$ gives $\exp(\lambda u + (1 - \lambda)v) = \exp((z _ {-} + z _ {+})/2) \lt \frac{1}{2}(\exp(z _ {-}) + \exp(z _ {+})) \le \lambda \exp(u) + (1 - \lambda)\exp(v)$ (strict convexity). (3) (`Real.exp_mul` in `Mathlib`) Induction on item 4 and $\exp(-a) = \exp(a)^{-1}$ give $(\exp(a))^{b} = \exp(ab)$ for $b \in ℤ$, unique positive roots extend this to $b \in ℚ$, and defining $u^{b} := \exp(b \log u)$ for $u \gt 0, b \in ℝ$ via `Definition A.11` gives $(\exp(a))^{b} = \exp(b \log(\exp(a))) = \exp(ab)$. (2) (`Real.tendsto_one_add_div_pow_exp` in `Mathlib`) By the binomial theorem, $(1 + x/n)^{n} = \sum _ {i=0}^{n} \frac{x^{i}}{i!} c _ {n,i}$ where $c _ {n,i} := \prod _ {k=0}^{i-1}(1 - k/n)$ satisfies $c _ {n,i} \in (0, 1]$ for $0 \le i \le n$ and $\lim _ {n \to \infty} c _ {n,i} = 1$ for each fixed $i$; for any cutoff $M \ge 1$ and $n \gt M$, $0 \le 1 - c _ {n,i} \lt 1$ ($0 \le i \le n$) yields $\vert\exp(x) - (1 + x/n)^{n}\vert = \vert\sum _ {i=0}^{n} \frac{x^{i}}{i!}(1 - c _ {n,i}) + \sum _ {i=n+1}^{\infty} \frac{x^{i}}{i!}\vert \le \sum _ {i=0}^{M} \frac{\vert x\vert^{i}}{i!}(1 - c _ {n,i}) + \sum _ {i=M+1}^{\infty} \frac{\vert x\vert^{i}}{i!}$, which is made $\lt \epsilon$ by choosing $M$ with tail $\lt \epsilon/2$ and then $n$ large so the finite sum is $\lt \epsilon/2$.

**Note.** Section A.4 Exponential. Source passage: Appendix_A/Appendix_A.md, lines 100-106; manuscript p. 374.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L67-L76). Also: [`theorem_A_7_part1`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L32-L40), [`theorem_A_7_part5`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L60-L65)
