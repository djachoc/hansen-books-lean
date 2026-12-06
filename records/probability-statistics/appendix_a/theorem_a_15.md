[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.15

**Depends on:** Definition A.1, Definition A.8, Definition A.13

**Regime.** deterministic; positive integer s and function f(x) that is s times differentiable at a

**Delivers.** s-th order Taylor polynomial expansion around a with Peano remainder r(x) = o((x - a)^s)

**Statement.**
**Theorem A.15** **Taylor's Theorem**. Let $s$ be a positive integer. If $f(x)$ is $s$ times differentiable at $a$, then there exists a function $r(x)$ such that

$$
    f(x)=f(a)+f^{\prime}(a)(x-a)+\frac{f^{\prime \prime}(a)}{2}(x-a)^{2}+\cdots+\frac{f^{(s)}(a)}{s!}(x-a)^{s}+r(x)
$$

where

$$
    \lim _ {x \rightarrow a} \frac{r(x)}{(x-a)^{s}}=0 .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.15): Being $\text{"}s$ times differentiable at $a$\" requires $f, f^{\prime}, \dots, f^{(s-1)}$ to exist on an open neighborhood $(a - \delta, a + \delta)$ (${\delta \gt 0}$) while $f^{(s)}(a) \in ℝ$ need only exist at the single point $a$ (`taylor_isLittleO` in `Mathlib` covers only the stronger hypothesis that $f$ is $C^{s}$ on a convex neighborhood of $a$). *Proof* (Peano remainder): Define $r(x) := f(x) - \sum _ {k=0}^{s} \frac{f^{(k)}(a)}{k!}(x - a)^{k}$ on $(a - \delta, a + \delta)$. For $s = 1$, $r(x)/(x - a) = (f(x) - f(a))/(x - a) - f^{\prime}(a) \to 0$ as $x \to a$ by `Definition A.13`. For $s \ge 2$, $r, r^{\prime}, \dots, r^{(s-1)}$ exist on $(a - \delta, a + \delta)$ (so $r, r^{\prime}, \dots, r^{(s-2)}$ are continuous on $(a - \delta, a + \delta)$ by `Definition A.13`), $r(a) = r^{\prime}(a) = \cdots = r^{(s-1)}(a) = 0$, and $r^{(s)}(a) = 0$. Fix $x \in (a - \delta, a + \delta) \setminus \lbrace a\rbrace$; applying `Theorem A.14` successively $(s - 1)$ times to $r, r^{\prime}, \dots, r^{(s-2)}$ between $a$ and the preceding intermediate point produces $x _ {1}, \dots, x _ {s-1}$ with $0 \lt \vert x _ {s-1} - a\vert \lt \cdots \lt \vert x _ {1} - a\vert \lt \vert x - a\vert$ and $\vert r(x)\vert = \vert r^{(s-1)}(x _ {s-1})\vert\thinspace\vert x _ {s-2} - a\vert\cdots\vert x _ {1} - a\vert\thinspace\vert x - a\vert \le \vert r^{(s-1)}(x _ {s-1})\vert\thinspace\vert x - a\vert^{s-1}$. Dividing by $\vert x - a\vert^{s} \gt 0$ and using $\vert x _ {s-1} - a\vert/\vert x - a\vert \lt 1$ gives $\vert r(x)/(x - a)^{s}\vert \le \frac{\vert r^{(s-1)}(x _ {s-1}) - r^{(s-1)}(a)\vert}{\vert x _ {s-1} - a\vert}\frac{\vert x _ {s-1} - a\vert}{\vert x - a\vert} \le \vert\frac{r^{(s-1)}(x _ {s-1}) - r^{(s-1)}(a)}{x _ {s-1} - a}\vert \to \vert r^{(s)}(a)\vert = 0$ as $x \to a$. For multivariate $f : U \subseteq ℝ^{k} \to ℝ$ twice differentiable at an interior point $𝒂 \in U$ (with symmetric Hessian $\nabla^{2}f(𝒂)$ when $f$ is $C^{2}$ near $𝒂$ by Young's theorem, Magnus and Neudecker (2019, Theorem 6.4)), the second-order Peano Taylor expansion is $f(𝒙) = f(𝒂) + \nabla f(𝒂)^{\prime}(𝒙 - 𝒂) + \frac{1}{2}(𝒙 - 𝒂)^{\prime}\nabla^{2} f(𝒂)(𝒙 - 𝒂) + o(\Vert 𝒙 - 𝒂\Vert^{2})$ as $𝒙 \to 𝒂$ (Magnus and Neudecker (2019, Theorem 6.7)).

**Note.** The paragraph immediately following calls $r(x)$ the remainder and notes that it is of smaller order than $(x - a)^{s}$. Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 186-196; manuscript p. 376.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L357-L368)
