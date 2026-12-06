[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Definition 7.4

**Depends on:** none

**Statement.**
**Definition 7.4** A function $h(x)$ is **continuous** at $x=c$ if for all ${\epsilon\gt0}$ there is some ${\delta\gt0}$ such that $\Vert x-c\Vert \leq$ $\delta$ implies $\Vert h(x)-h(c)\Vert \leq \epsilon$.

**Note (addendum).** Mathematical completion: Formally, let $h : D \to ℝ^{\ell}$ be defined on a subset $D \subseteq ℝ^{m}$ ($m, \ell \ge 1$) with $c \in D$; continuity of $h$ at $c$ relative to $D$ (`ContinuousWithinAt h D c` in `Mathlib`, or `ContinuousAt h c` when $D = ℝ^{m}$) requires that for every ${\epsilon \gt 0}$ there exists ${\delta \gt 0}$ such that for all $x \in D$ with $\Vert x - c\Vert \le \delta$, $\Vert h(x) - h(c)\Vert \le \epsilon$ (when $c$ lies in the interior $\mathop{\mathrm{int}}\nolimits(D)$, choosing ${\delta \gt 0}$ small enough that $\lbrace x \in ℝ^{m} : \Vert x - c\Vert \le \delta\rbrace \subseteq D$ ensures $h(x)$ is defined throughout the closed $\delta$-ball). Quantifying over all ${\epsilon \gt 0}$ makes this weak-inequality formulation equivalent to the standard strict-inequality formulation ($\Vert x - c\Vert \lt \delta^{\prime} \implies \Vert h(x) - h(c)\Vert \lt \epsilon$).

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 270-270; manuscript p. 155.
