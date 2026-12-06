[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Definition A.1

**Depends on:** none

**Statement.**
**Definition A.1** A sequence $a _ {n}$ has the **limit** $a$, written $a _ {n} \rightarrow a$ as $n \rightarrow \infty$, or alternatively as $\lim _ {n \rightarrow \infty} a _ {n}=a$, if for all ${\delta\gt0}$ there is some $n _ {\delta}\lt\infty$ such that for all $n \geq n _ {\delta},\left\vert a _ {n}-a\right\vert \leq \delta$.

**Note (addendum).** Mathematical completion: For a sequence $(a _ {n}) _ {n \ge 1}$ in $ℝ$ (or $ℂ$) and a finite limit $a \in ℝ$ (or $ℂ$; `Filter.Tendsto a Filter.atTop (nhds a)` in `Mathlib`, Rudin (1976, Definition 3.1)), the weak inequality $\vert a _ {n} - a\vert \le \delta$ for all ${\delta \gt 0}$ is equivalent to the strict condition $\vert a _ {n} - a\vert \lt \delta$ (apply the definition to $\delta/2$), and any limit that exists is unique: if $a _ {n} \to a$ and $a _ {n} \to b$, then $\vert a - b\vert \le \vert a - a _ {n}\vert + \vert a _ {n} - b\vert \le 2\delta$ for $n \ge \max(n _ {\delta}^{(a)}, n _ {\delta}^{(b)})$ and all ${\delta \gt 0}$, forcing $a = b$. For extended-real limits $a \in \lbrace-\infty, +\infty\rbrace$ (implicitly permitted by contrast in `Definition A.2`, `Definition A.3`, `Definition A.4`, and `Theorem A.1`; `Filter.atTop` / `Filter.atBot` in `Mathlib`), $\vert a _ {n} - a\vert$ is undefined; instead $a _ {n} \to +\infty$ means that for every $M \in ℝ$ there exists $n _ {M} \lt \infty$ such that $a _ {n} \ge M$ for all $n \ge n _ {M}$, and $a _ {n} \to -\infty$ means $a _ {n} \le M$ for all $n \ge n _ {M}$.

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 7-7; manuscript p. 372.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)
