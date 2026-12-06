[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.16

**Depends on:** Definition A.8, Definition A.12, Definition A.13

**Regime.** deterministic; positive integer s and function f with f^{(s-1)} continuous on [a, b] and differentiable on (a, b)

**Delivers.** s-th order Taylor expansion of f(b) around a with mean-value remainder evaluated at some c in (a, b)

**Statement.**
**Theorem A.16** **Taylor's Theorem, Mean-Value Form**. Let $s$ be a positive integer. If $f^{(s-1)}(x)$ is continuous on $[a, b]$ and differentiable on $(a, b)$, then there exists a point $c \in(a, b)$ such that

$$
    f(b)=f(a)+f^{\prime}(a)(x-a)+\frac{f^{\prime \prime}(a)}{2}(b-a)^{2}+\cdots+\frac{f^{(s)}(c)}{s!}(b-a)^{s} .
$$

**Proof.** Not proved in source.

**Note (printed slip).** The displayed expansion prints $\text{'}f^{\prime}(a)(x-a)$' in the first-order term; read $\text{'}f^{\prime}(a)(b-a)$'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.16): Assume $-\infty \lt a \lt b \lt \infty$ (a symmetric formula holds for $b \lt a$ with $c$ strictly between $a$ and $b$), $f, f^{\prime}, \dots, f^{(s-1)}$ exist and are continuous on $[a, b]$, and $f^{(s-1)}$ is differentiable on $(a, b)$ with derivative $f^{(s)}$ (`taylor_mean_remainder_lagrange` in `Mathlib`; Rudin (1976, Theorem 5.15)). *Proof* (reading the first-order term as $f^{\prime}(a)(b - a)$; see printed-slip note): define $K \in ℝ$ uniquely via $f(b) = \sum _ {k=0}^{s-1} \frac{f^{(k)}(a)}{k!}(b - a)^{k} + \frac{K}{s!}(b - a)^{s}$ (since $b - a \ne 0$), and set $\varphi(t) := f(b) - \sum _ {k=0}^{s-1} \frac{f^{(k)}(t)}{k!}(b - t)^{k} - \frac{K}{s!}(b - t)^{s}$ for $t \in [a, b]$. Then $\varphi$ is continuous on $[a, b]$ with $\varphi(a) = \varphi(b) = 0$, and on $(a, b)$ the product-rule derivatives $-\frac{d}{dt}(\frac{f^{(k)}(t)}{k!}(b - t)^{k}) = -\frac{f^{(k+1)}(t)}{k!}(b - t)^{k} + \frac{f^{(k)}(t)}{(k - 1)!}(b - t)^{k-1}$ ($1 \le k \le s - 1$) telescope with $-f^{\prime}(t)$ to give $\varphi^{\prime}(t) = -\frac{(b - t)^{s-1}}{(s - 1)!}(f^{(s)}(t) - K)$. By `Theorem A.14` applied to $\varphi$ on $[a, b]$, there exists $c \in (a, b)$ with $\varphi^{\prime}(c) = 0$; since $b - c \gt 0$, this forces $K = f^{(s)}(c)$. When $f^{(s)}$ is integrable on $[a, b]$, repeated integration by parts (`Theorem A.21`) yields the exact integral remainder $\frac{1}{(s - 1)!}\int _ {a}^{b} (b - t)^{s-1} f^{(s)}(t)\thinspace dt$ (`taylor_integral_remainder_of_absolutelyContinuous`), while for $f \in C^{2}(U)$ on convex $U \subseteq ℝ^{k}$, applying the $s = 2$ univariate formula to $t \mapsto f(𝒂 + t(𝒃 - 𝒂))$ on $[0, 1]$ yields the multivariate Lagrange Taylor expansion $f(𝒃) = f(𝒂) + \nabla f(𝒂)^{\prime}(𝒃 - 𝒂) + \frac{1}{2}(𝒃 - 𝒂)^{\prime}\nabla^{2}f(𝒂 + \theta(𝒃 - 𝒂))(𝒃 - 𝒂)$ for some $\theta \in (0, 1)$ (Magnus and Neudecker (2019, Theorem 6.11)).

**Note.** Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 200-204; manuscript p. 376.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L380-L415)
