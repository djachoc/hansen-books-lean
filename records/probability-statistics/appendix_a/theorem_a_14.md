[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.14

**Depends on:** Definition A.12, Definition A.13

**Regime.** deterministic; real-valued function f continuous on [a, b] and differentiable on (a, b)

**Delivers.** existence of c in (a, b) with f'(c) = (f(b) - f(a)) / (b - a)

**Statement.**
**Theorem A.14** **Mean Value Theorem**. If $f(x)$ is continuous on $[a, b]$ and differentiable on $(a, b)$ then there exists a point $c \in(a, b)$ such that

$$
    f^{\prime}(c)=\frac{f(b)-f(a)}{b-a} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.14): Requires $-\infty \lt a \lt b \lt \infty$ and $f$ to be real-valued (`exists_hasDerivAt_eq_slope` in `Mathlib`; Rudin (1976, Theorem 5.10) — the equality form fails for vector- or complex-valued functions, as $f(t) = (\cos t, \sin t)$ on $[0, 2\pi]$ satisfies $f(2\pi) - f(0) = (0, 0)$ while $\Vert f^{\prime}(t)\Vert = 1 \ne 0$ everywhere). *Proof*: Define $g(x) := f(x) - f(a) - \frac{f(b) - f(a)}{b - a}(x - a)$ on $[a, b]$. By `Definition A.12` and `Theorem A.11`, $g$ is continuous on the compact interval $[a, b]$, differentiable on $(a, b)$ with $g^{\prime}(x) = f^{\prime}(x) - \frac{f(b) - f(a)}{b - a}$, and satisfies $g(a) = g(b) = 0$. By Weierstrass's Extreme Value Theorem (Bass (2024, Proposition 1.2); Rudin (1976, Theorem 4.16)), $g$ attains its maximum $M$ and minimum $m$ on $[a, b]$. If $M = m = 0$, then $g \equiv 0$ and $g^{\prime}(c) = 0$ for every $c \in (a, b)$; otherwise either $M \gt 0$ or $m \lt 0$, so $g(a) = g(b) = 0$ forces $g$ to attain an extremum at an interior point $c \in (a, b)$. At an interior maximum $c$ (an interior minimum is symmetric), $(g(c + h) - g(c))/h \le 0$ for $h \gt 0$ and ${\ge 0}$ for $h \lt 0$ ($c + h \in (a, b){}$), so letting $h \to 0$ gives $g^{\prime}(c) = 0$ (Fermat's theorem; Rudin (1976, Theorem 5.8)), i.e., $f^{\prime}(c) = (f(b) - f(a))/(b - a)$ (note that for $b \lt a$ with $f$ continuous on $[b, a]$ and differentiable on $(b, a)$, $f(b) = f(a) + f^{\prime}(c)(b - a)$ likewise holds for some $c \in (b, a){}$). For multivariate scalar $f : U \subseteq ℝ^{k} \to ℝ$ Fréchet-differentiable on an open set containing the segment $\lbrace 𝒂 + t(𝒃 - 𝒂) : t \in [0, 1]\rbrace$, applying `Theorem A.14` and the multivariable chain rule (Magnus and Neudecker (2019, Theorem 5.8)) to $\phi(t) := f(𝒂 + t(𝒃 - 𝒂))$ on $[0, 1]$ yields $\theta \in (0, 1)$ such that $f(𝒃) - f(𝒂) = \nabla f(𝒂 + \theta(𝒃 - 𝒂))^{\prime}(𝒃 - 𝒂)$ (Magnus and Neudecker (2019, Theorem 5.10)).

**Note.** The paragraph immediately following rewrites the identity in the additive form $f(b) = f(a) + f^{\prime}(c)(b - a)$. Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 174-178; manuscript p. 375.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L231-L238)
