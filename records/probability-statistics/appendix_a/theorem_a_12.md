[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.12

**Depends on:** Definition A.1, Definition A.13

**Regime.** deterministic; real-valued functions f(x) and g(x) vanishing as x -> c

**Delivers.** equality of the limit of f(x)/g(x) and the limit of f'(x)/g'(x) as x -> c

**Statement.**
**Theorem A.12** **L'Hôpital's Rule**. For real-valued functions $f(x)$ and $g(x)$ such that $\lim _ {x \rightarrow c} f(x)=0, \lim _ {x \rightarrow c} g(x)=0$, and $\lim _ {x \rightarrow c} \frac{f(x)}{g(x)}$ exists, then

$$
    \lim _ {x \rightarrow c} \frac{f(x)}{g(x)}=\lim _ {x \rightarrow c} \frac{f^{\prime}(x)}{g^{\prime}(x)} .
$$

**Proof.** Not proved in source.

**Note (printed slip).** The hypothesis prints $\text{'}\lim _ {x \rightarrow c} \frac{f(x)}{g(x)}$ exists'; read $\text{'}\lim _ {x \rightarrow c} \frac{f^{\prime}(x)}{g^{\prime}(x)}$ exists'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.12): In addition to correcting the hypothesis to existence of $L := \lim _ {x \to c} (f^{\prime}(x)/g^{\prime}(x)) \in [-\infty, +\infty]$ (see printed-slip note; the converse fails for $f(x) = x^{2}\sin(1/x)$ and $g(x) = x$ at $c = 0$, where $f(x)/g(x) \to 0$ while $f^{\prime}(x)/g^{\prime}(x) = 2x\sin(1/x) - \cos(1/x)$ has no limit), assume that $f, g$ are differentiable on $I \setminus \lbrace c\rbrace$ for an open interval $I \subseteq ℝ$ containing $c \in ℝ$ (or on $(R, \infty)$ / $(-\infty, -R)$ if $c = \pm\infty$) and that $g^{\prime}(x) \ne 0$ for all $x \in I \setminus \lbrace c\rbrace$ (`HasDerivAt.lhopital_zero_nhdsNE` in `Mathlib`; Rudin (1976, Theorem 5.13)). *Proof* for $c \in ℝ$: define $\tilde{f}, \tilde{g} : I \to ℝ$ equal to $f, g$ on $I \setminus \lbrace c\rbrace$ and $\tilde{f}(c) := \tilde{g}(c) := 0$; since differentiability implies continuity (`Definition A.13`) and $\lim _ {t \to c} f(t) = \lim _ {t \to c} g(t) = 0$, $\tilde{f}$ and $\tilde{g}$ are continuous on all of $I$. For any $x \in I$ with $x \gt c$ (the case $x \lt c$ is symmetric on $[x, c]$), $\tilde{g}(x) \ne 0$, else `Theorem A.14` on $[c, x] \subset I$ would give $\xi \in (c, x)$ with $g^{\prime}(\xi) = 0$. Applying `Theorem A.14` to $h(t) := \tilde{f}(t)\tilde{g}(x) - \tilde{g}(t)\tilde{f}(x)$ on $[c, x]$ (continuous on $[c, x]$, differentiable on $(c, x)$, with $h(c) = h(x) = 0$) yields $\xi _ {x} \in (c, x)$ such that $0 = h^{\prime}(\xi _ {x}) = f^{\prime}(\xi _ {x})\tilde{g}(x) - g^{\prime}(\xi _ {x})\tilde{f}(x)$ (Cauchy's Mean Value Theorem; Rudin (1976, Theorem 5.9)), whence $f(x)/g(x) = f^{\prime}(\xi _ {x})/g^{\prime}(\xi _ {x})$. As $x \to c$, $\xi _ {x} \to c$, so $f(x)/g(x) \to L$. The rule also holds for $c = \pm\infty$ via $t = 1/x$ ($\frac{(f(1/t))^{\prime}}{(g(1/t))^{\prime}} = \frac{-t^{-2}f^{\prime}(1/t)}{-t^{-2}g^{\prime}(1/t)} = \frac{f^{\prime}(1/t)}{g^{\prime}(1/t)}$) and for the $\infty/\infty$ form $\lim _ {x \to c} \vert g(x)\vert = \infty$ (Rudin (1976, Theorem 5.13)).

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 158-162; manuscript p. 375.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L150-L161). Also: [`theorem_A_12_atTop`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L163-L173), [`theorem_A_12_atBot`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L175-L185)
