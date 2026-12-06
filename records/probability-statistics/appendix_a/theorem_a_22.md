[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.22

**Depends on:** Definition A.13, Definition A.14, Definition A.17

**Regime.** deterministic; differentiable limits a(x), b(x) and bivariate function f(x, t) differentiable in x

**Delivers.** Leibniz differentiation under the integral sign with variable or constant limits

**Statement.**
**Theorem A.22** **Leibniz Rule**. For real-valued functions $a(x), b(x)$, and $f(x, t)$

$$
    \frac{d}{d x} \int _ {a(x)}^{b(x)} f(x, t) d t=f(x, b(x)) \frac{d}{d x} b(x)-f(x, a(x)) \frac{d}{d x} a(x)+\int _ {a(x)}^{b(x)} \frac{\partial}{\partial x} f(x, t) d t .
$$

When $a$ and $b$ are constants it simplifies to

$$
    \frac{d}{d x} \int _ {a}^{b} f(x, t) d t=\int _ {a}^{b} \frac{\partial}{\partial x} f(x, t) d t .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.22): Interchanging $\frac{d}{dx}$ and $\int$ fails without domination even on compact intervals: for $f(x, t) = x^{3}t^{-2}e^{-x^{2}/t}$ on $t \in (0, 1]$ and $f(x, 0) = 0$, substituting $u = x^{2}/t$ ($du = -x^{2}t^{-2}\thinspace dt$ for $x \ne 0$) gives $\int _ {0}^{1} f(x, t)\thinspace dt = x\int _ {x^{2}}^{\infty} e^{-u}\thinspace du = x e^{-x^{2}}$ for all $x \in ℝ$, whose derivative at $x = 0$ is ${1}$, whereas $\partial _ {x} f(0, t) = 0$ for every $t \in [0, 1]$ gives $\int _ {0}^{1} \partial _ {x} f(0, t)\thinspace dt = 0 \ne 1$. Exact hypotheses and proofs: (1) *Measure-theoretic differentiation under the integral sign* (`hasDerivAt_integral_of_dominated_loc_of_deriv_le` in `Mathlib`): On any measure space $(𝒯, ℱ, \mu)$ (including unbounded intervals in `Theorem 2.17`, `Theorem 2.18`, and `Definition A.20`), let $U \subseteq ℝ$ be open and $x _ {0} \in U$, and assume $t \mapsto f(x, t)$ lies in $ℒ^{1}(\mu)$ for all $x \in U$, and that for $\mu$-a.e. $t$, for all $x \in U$, $\partial _ {x} f(x, t)$ exists and $\vert\partial _ {x} f(x, t)\vert \le g(t)$, with $g \in ℒ^{1}(\mu)$ (`Definition A.19`). For any sequence $h _ {n} \to 0$ ($h _ {n} \ne 0$, $x _ {0} + h _ {n} \in U$), `Theorem A.14` gives $\xi _ {n}(t)$ strictly between $x _ {0}$ and $x _ {0} + h _ {n}$ such that $\vert\frac{f(x _ {0}+h _ {n}, t) - f(x _ {0}, t)}{h _ {n}}\vert = \vert\partial _ {x} f(\xi _ {n}(t), t)\vert \le g(t) \in ℒ^{1}(\mu)$; since these measurable difference quotients converge $\mu$-a.e. to $\partial _ {x} f(x _ {0}, t)$, `Theorem A.26` (Bass (2024, Theorem 7.9)) yields $\partial _ {x} f(x _ {0}, \cdot) \in ℒ^{1}(\mu)$ and $\frac{d}{dx}\big\vert _ {x=x _ {0}} \int _ {𝒯} f(x, t)\thinspace d\mu(t) = \int _ {𝒯} \partial _ {x} f(x _ {0}, t)\thinspace d\mu(t)$. (2) *Variable limits* (Rudin (1976, Theorem 9.42)): Assume $a, b : U \to J$ ($U, J \subseteq ℝ$ open intervals) are differentiable at $x _ {0} \in U$ and both $f$ and $\partial _ {x} f$ are jointly continuous on $U \times J$. On a compact subrectangle $K _ {1} \times K _ {2} \subset U \times J$ whose interior contains $\lbrace x _ {0}\rbrace \times [\min(a(x _ {0}), b(x _ {0})), \max(a(x _ {0}), b(x _ {0}))]$, $\partial _ {x} f$ is bounded ($\vert\partial _ {x}f\vert \le M$ by Bass (2024, Proposition 1.2)), so $G(x, u, v) := \int _ {u}^{v} f(x, t)\thinspace dt$ has continuous partial derivatives $\partial _ {x} G(x, u, v) = \int _ {u}^{v} \partial _ {x} f(x, t)\thinspace dt$ (by (1) with constant majorant $M$ on $K _ {2}$ and uniform continuity of $\partial _ {x}f$ on $K _ {1} \times K _ {2}$), $\partial _ {v} G(x, u, v) = f(x, v)$, and $\partial _ {u} G(x, u, v) = -f(x, u)$ (by `Theorem A.19`). By Magnus and Neudecker (2019, Theorem 5.7) and Magnus and Neudecker (2019, Theorem 5.8), $G$ is Fréchet-differentiable and the multivariable chain rule applied to $x \mapsto G(x, a(x), b(x))$ at $x _ {0}$ yields $f(x _ {0}, b(x _ {0}))b^{\prime}(x _ {0}) - f(x _ {0}, a(x _ {0}))a^{\prime}(x _ {0}) + \int _ {a(x _ {0})}^{b(x _ {0})} \partial _ {x} f(x _ {0}, t)\thinspace dt$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 276-286; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L285-L306). Also: [`theorem_A_22_var_limits`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L261-L283), [`theorem_A_22_const_limits`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L151-L166), [`theorem_A_22_const_limits_measure`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L132-L149)
