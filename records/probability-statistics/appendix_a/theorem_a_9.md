[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.9

**Depends on:** Definition A.13

**Regime.** deterministic; differentiable real-valued functions f(x) and g(x)

**Delivers.** chain rule formula for the derivative of f(g(x))

**Statement.**
**Theorem A.9** **Chain Rule of Differentiation**. For real-valued functions $f(x)$ and $g(x)$

$$
    \frac{d}{d x} f(g(x))=f^{\prime}(g(x)) g^{\prime}(x) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.9): Assume $g : U \to ℝ$ is differentiable at $x \in U$ ($U \subseteq ℝ$ open) and $f : V \to ℝ$ is differentiable at $y := g(x) \in V$ ($V \subseteq ℝ$ open, with $g(U _ {0}) \subseteq V$ on an open neighborhood $U _ {0} \subseteq U$ of $x$; `HasDerivAt.comp` in `Mathlib`, Rudin (1976, Theorem 5.5)). *Proof* (avoiding division by $g(x + h) - g(x)$, which may vanish for arbitrarily small $h \ne 0$, e.g. $g(t) = t^{2}\sin(1/t)$ at $x = 0$): define $\varphi : V \to ℝ$ by $\varphi(t) := (f(t) - f(y))/(t - y) - f^{\prime}(y)$ for $t \ne y$ and $\varphi(y) := 0$. Differentiability of $f$ at $y$ (`Definition A.13`) implies $\lim _ {t \to y} \varphi(t) = 0 = \varphi(y)$ ($\varphi$ is continuous at $y$), and $f(t) - f(y) = (f^{\prime}(y) + \varphi(t))(t - y)$ holds identically for every $t \in V$ including $t = y$. Setting $t = g(x + h)$ for small $h \ne 0$ ($x + h \in U _ {0}$) gives $(f(g(x + h)) - f(g(x)))/h = (f^{\prime}(g(x)) + \varphi(g(x + h)))(g(x + h) - g(x))/h$; since $g$ is continuous at $x$ (`Definition A.13`), $g(x + h) \to y$ and $\varphi(g(x + h)) \to 0$ as $h \to 0$, yielding $f^{\prime}(g(x))g^{\prime}(x)$. More generally, for Fréchet-differentiable $𝒈 : U \subseteq ℝ^{k} \to V \subseteq ℝ^{m}$ and $𝒇 : V \to ℝ^{p}$, the Jacobian matrix of $𝒇 \circ 𝒈$ at $𝒙$ is $\mathrm{D}(𝒇 \circ 𝒈)(𝒙) = \mathrm{D}𝒇(𝒈(𝒙))\thinspace\mathrm{D}𝒈(𝒙)$ (`HasFDerivAt.comp`; Magnus and Neudecker (2019, Theorem 5.8), used in the multivariate delta method).

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 140-144; manuscript p. 375.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L126-L132)
