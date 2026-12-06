[Probability and Statistics: records](../README.md) / [`appendix_a`](../appendix_a.md) / part 3 of 4

### Theorem A.19

**Depends on:** Definition A.12, Definition A.13, Definition A.17

**Regime.** deterministic; continuous real-valued function f(x) on [a, b]

**Delivers.** differentiability of F(x) = int_a^x f(t) dt on (a, b) with F'(x) = f(x)

**Statement.**
**Theorem A.19** **First Fundamental Theorem of Calculus**. Let $f(x)$ be a continuous real-valued function on $[a, b]$ and define $F(x)=\int _ {a}^{x} f(t) d t$. Then $F(x)$ has derivative $F^{\prime}(x)=f(x)$ for all $x \in(a, b)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.19): Assume $-\infty \lt a \lt b \lt \infty$ (`intervalIntegral.integral_hasStrictDerivAt_right` in `Mathlib`; Rudin (1976, Theorem 6.20), where one-sided derivatives $F^{\prime} _ {+}(a) = f(a)$ and $F^{\prime} _ {-}(b) = f(b)$ also hold at the endpoints). *Proof*: Continuity of $f$ on $[a, b]$ ensures $f$ is bounded and Riemann integrable on $[a, x]$ for every $x \in [a, b]$ (`Definition A.17`; Bass (2024, Theorem 9.1)). Fix $x \in (a, b)$ and ${\epsilon \gt 0}$; by `Definition A.12`, choose ${\delta \gt 0}$ with $(x - \delta, x + \delta) \subseteq (a, b)$ such that $\vert f(t) - f(x)\vert \le \epsilon$ whenever $\vert t - x\vert \le \delta$. For $0 \lt \vert h\vert \le \delta$, interval additivity of the integral ($\int _ {a}^{x+h} f - \int _ {a}^{x} f = \int _ {x}^{x+h} f$, oriented so $\int _ {x}^{x+h} f := -\int _ {x+h}^{x} f$ when $h \lt 0$) and $\int _ {x}^{x+h} 1\thinspace dt = h$ give $\frac{F(x+h) - F(x)}{h} - f(x) = \frac{1}{h}\int _ {x}^{x+h}(f(t) - f(x))\thinspace dt$, so $\vert\frac{F(x+h) - F(x)}{h} - f(x)\vert \le \frac{1}{\vert h\vert}\int _ {\min(x, x+h)}^{\max(x, x+h)} \vert f(t) - f(x)\vert\thinspace dt \le \frac{1}{\vert h\vert} \cdot \epsilon\vert h\vert = \epsilon$, proving $F^{\prime}(x) = f(x)$ (justifying `Theorem 2.3` at continuity points of a density). More generally, for any Lebesgue-integrable $f \in ℒ^{1}([a, b])$, $F(x) = \int _ {a}^{x} f(t)\thinspace dt$ is absolutely continuous on $[a, b]$ and $F^{\prime}(x) = f(x)$ holds at every Lebesgue point of $f$, hence Lebesgue-almost everywhere on $(a, b)$ by Lebesgue's Differentiation Theorem (Bass (2024, Theorem 14.5)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 256-256; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L94-L106)

---

### Theorem A.20

**Depends on:** Definition A.13, Definition A.17

**Regime.** deterministic; real-valued function f(x) on [a, b] with antiderivative F'(x) = f(x)

**Delivers.** evaluation identity int_a^b f(x) dx = F(b) - F(a)

**Statement.**
**Theorem A.20** **Second Fundamental Theorem of Calculus**. Let $f(x)$ be a real-valued function on $[a, b]$ and $F(x)$ an antiderivative satisfying $F^{\prime}(x)=f(x)$. Then

$$
    \int _ {a}^{b} f(x) d x=F(b)-F(a) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.20): The literal statement omits essential integrability and regularity hypotheses without which it is false: (i) $F(x) = x^{2}\sin(1/x^{2})$ ($x \ne 0$), $F(0) = 0$, is differentiable everywhere on $[0, 1]$ with derivative $f = F^{\prime} \notin ℒ^{1}([0, 1])$ (and Volterra's function has a bounded everywhere-defined derivative $F^{\prime}$ that is discontinuous on a set of positive measure, hence not Riemann integrable by Bass (2024, Theorem 9.1)); (ii) in the Lebesgue setting, if $F^{\prime} = f$ holds only almost everywhere, continuity of $F$ does not suffice (the Cantor–Lebesgue singular function $F$ on $[0, 1]$ is continuous and non-decreasing with $F^{\prime} = 0$ a.e., yet $\int _ {0}^{1} 0\thinspace dx = 0 \ne 1 = F(1) - F(0)$; Bass (2024, Theorem 14.8) and Bass (2024, Section 14.3)). Exact valid regimes ($-\infty \lt a \lt b \lt \infty$; `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` in `Mathlib`): (1) *Riemann setting* (Rudin (1976, Theorem 6.21)): Assume $f$ is Riemann integrable on $[a, b]$, $F$ is continuous on $[a, b]$, and $F^{\prime}(x) = f(x)$ for all $x \in (a, b)$. For any partition $a = x _ {0} \lt x _ {1} \lt \cdots \lt x _ {m} = b$, applying `Theorem A.14` to $F$ on each $[x _ {i-1}, x _ {i}]$ yields $t _ {i} \in (x _ {i-1}, x _ {i})$ with $F(x _ {i}) - F(x _ {i-1}) = f(t _ {i})(x _ {i} - x _ {i-1})$; summing telescopes to $F(b) - F(a) = \sum _ {i=1}^{m} f(t _ {i})(x _ {i} - x _ {i-1})$, and letting $\max _ {i}(x _ {i} - x _ {i-1}) \to 0$ in `Definition A.17` yields $\int _ {a}^{b} f(x)\thinspace dx = F(b) - F(a)$. (2) *Lebesgue setting* (Bass (2024, Theorem 14.16)): Assume $F : [a, b] \to ℝ$ is **absolutely continuous** on $[a, b]$ (for every ${\epsilon \gt 0}$ there exists ${\delta \gt 0}$ such that $\sum _ {j=1}^{m}(b _ {j} - a _ {j}) \lt \delta$ on disjoint subintervals implies $\sum _ {j=1}^{m}\vert F(b _ {j}) - F(a _ {j})\vert \lt \epsilon$), so $F^{\prime} =: f \in ℒ^{1}([a, b])$ exists a.e. and $\int _ {a}^{b} f(x)\thinspace dx = F(b) - F(a)$ (which also holds whenever $F$ is differentiable *everywhere* on $[a, b]$ and $F^{\prime} \in ℒ^{1}([a, b])$; Rudin (1976, Theorem 11.35)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 258-262; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L108-L118)

---

### Theorem A.21

**Depends on:** Definition A.13, Definition A.17, Definition A.18

**Regime.** deterministic; differentiable real-valued functions u(x) and v(x)

**Delivers.** definite and indefinite integration-by-parts identities

**Statement.**
**Theorem A.21** **Integration by Parts**. For real-valued functions $u(x)$ and $v(x)$

$$
    \int _ {a}^{b} u(x) v^{\prime}(x) d x=u(b) v(b)-u(a) v(a)-\int _ {a}^{b} u^{\prime}(x) v(x) d x .
$$

It is often written compactly as

$$
    \int u d v=u v-\int v d u .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.21): Assume $-\infty \lt a \lt b \lt \infty$ and either (i) $u, v$ are continuous on $[a, b]$, differentiable on $(a, b)$, and $u^{\prime}, v^{\prime}$ are Riemann integrable on $[a, b]$ (e.g., $u, v \in C^{1}([a, b])$; Rudin (1976, Theorem 6.22)), or (ii) in the Lebesgue setting, $u$ and $v$ are absolutely continuous on $[a, b]$ (`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul` in `Mathlib`; Bass (2024, Theorem 14.16), since boundedness of continuous $u, v$ on $[a, b]$ and $u^{\prime}, v^{\prime} \in ℒ^{1}([a, b])$ make $F := u v$ absolutely continuous with $uv^{\prime}, u^{\prime}v \in ℒ^{1}([a, b]){}$). *Proof*: Set $F(x) := u(x)v(x)$; by the product rule (`Theorem A.10`), $F^{\prime}(x) = u^{\prime}(x)v(x) + u(x)v^{\prime}(x)$ on $(a, b)$ (or a.e.), so `Theorem A.20` and `Theorem A.17` give $u(b)v(b) - u(a)v(a) = \int _ {a}^{b} u^{\prime}(x)v(x)\thinspace dx + \int _ {a}^{b} u(x)v^{\prime}(x)\thinspace dx$, which rearranges to the stated identity. For Riemann–Stieltjes integrals (`Definition A.18`), Abel summation of Riemann–Stieltjes sums yields the companion identity $\int _ {a}^{b} u(x)\thinspace dv(x) = u(b)v(b) - u(a)v(a) - \int _ {a}^{b} v(x)\thinspace du(x)$ whenever one of the two integrals exists (used in tail-integral expectation identities `Definition (2.26 positive and negative half-line integrals)`). For improper integrals over $(-\infty, \infty)$ or $(0, \infty)$ (as in `Theorem A.28` item 2 and `Theorem 5.4`), one applies the formula on $[A, B]$ and verifies that $\lim _ {B \to b^{-}} u(B)v(B)$, $\lim _ {A \to a^{+}} u(A)v(A)$, and one of the improper integrals converge finitely.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 264-274; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L120-L130)

---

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

---

### Theorem A.23

**Depends on:** Definition A.17, Definition A.19

**Regime.** deterministic; integrable bivariate function f(x, y) on X x Y

**Delivers.** interchange of order of iterated integration

**Statement.**
**Theorem A.23** **Fubini's Theorem**. If $f(x, y)$ is integrable then

$$
    \int _ {𝒴} \int _ {𝒳} f(x, y) d x d y=\int _ {𝒳} \int _ {𝒴} f(x, y) d y d x .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.23): Requires $(𝒳, 𝒜, \mu)$ and $(𝒴, ℬ, \nu)$ to be $\sigma$-finite measure spaces, $f : 𝒳 \times 𝒴 \to ℝ$ to be $(𝒜 \otimes ℬ)$-measurable, and $f$ to be *jointly* integrable on the product space, $\iint _ {𝒳 \times 𝒴} \vert f(x, y)\vert\thinspace d(\mu \otimes \nu) \lt \infty$ (`Definition A.19`; `MeasureTheory.integral_prod` in `Mathlib`, Bass (2024, Theorem 11.3) and Davidson (1994, Theorem 4.22)). Omitting $\sigma$-finiteness fails (on $[0, 1]^{2}$ with Lebesgue measure $\mu$, counting measure $\nu$, and $f = \mathbb{1} _ {\lbrace x=y\rbrace}$, the iterated integrals are ${0}$ and ${1}$), and omitting joint $ℒ^{1}(\mu \otimes \nu)$ integrability fails even when both iterated integrals exist finitely (on $(0, 1)^{2}$, $f(x, y) = (x^{2} - y^{2})/(x^{2} + y^{2})^{2} = \partial _ {x}(-x/(x^{2} + y^{2}))$ has $\int _ {0}^{1}(\int _ {0}^{1} f\thinspace dx)\thinspace dy = -\pi/4 \ne +\pi/4 = \int _ {0}^{1}(\int _ {0}^{1} f\thinspace dy)\thinspace dx$ because $\iint _ {(0,1)^{2}} \vert f\vert\thinspace dx\thinspace dy = \infty$). Companion **Tonelli's Theorem** (`MeasureTheory.lintegral_prod` in `Mathlib`; Bass (2024, Theorem 11.3) and Davidson (1994, Theorem 4.21)): if $f : 𝒳 \times 𝒴 \to [0, \infty]$ is $(𝒜 \otimes ℬ)$-measurable on $\sigma$-finite spaces, then without prior integrability both iterated integrals exist and equal $\iint _ {𝒳 \times 𝒴} f\thinspace d(\mu \otimes \nu) \in [0, \infty]$ (giving the standard criterion $\int _ {𝒴}(\int _ {𝒳} \vert f\vert\thinspace d\mu)\thinspace d\nu \lt \infty \implies f \in ℒ^{1}(\mu \otimes \nu){}$). *Complete proof*: (1) Assume first $\mu(𝒳) \lt \infty$ and $\nu(𝒴) \lt \infty$ (Davidson (1994, Lemma 4.20)). The measurable rectangles $𝒫 := \lbrace A \times B : A \in 𝒜, B \in ℬ\rbrace$ form a $\pi$-system generating $𝒜 \otimes ℬ$. Let $ℒ$ be the collection of $E \in 𝒜 \otimes ℬ$ such that $y \mapsto \mu(E^{y})$ ($E^{y} := \lbrace x : (x, y) \in E\rbrace \in 𝒜$) is $ℬ$-measurable, $x \mapsto \nu(E _ {x})$ ($E _ {x} := \lbrace y : (x, y) \in E\rbrace \in ℬ$) is $𝒜$-measurable, and $\int _ {𝒴} \mu(E^{y})\thinspace d\nu(y) = (\mu \otimes \nu)(E) = \int _ {𝒳} \nu(E _ {x})\thinspace d\mu(x)$. For $E = A \times B \in 𝒫$, $\mu(E^{y}) = \mu(A)\mathbb{1} _ {B}(y)$ and $\nu(E _ {x}) = \nu(B)\mathbb{1} _ {A}(x)$ give $\mu(A)\nu(B) = (\mu \otimes \nu)(A \times B)$, so $𝒫 \subseteq ℒ$ and $𝒳 \times 𝒴 \in ℒ$; for $E \subseteq F$ in $ℒ$, finiteness of ${\mu, \nu}$ gives $\mu((F \setminus E)^{y}) = \mu(F^{y}) - \mu(E^{y})$ and closes $ℒ$ under proper differences by `Theorem A.17`; for $E _ {n} \uparrow E$ with $E _ {n} \in ℒ$, continuity of measure from below and `Theorem A.25` close $ℒ$ under countable increasing unions. By Dynkin's $\pi\text{-}\lambda$ theorem (Davidson (1994, Theorem 1.27)), $ℒ = 𝒜 \otimes ℬ$. (2) For $\sigma$-finite ${\mu, \nu}$, choose $X _ {m} \uparrow 𝒳$ ($X _ {m} \in 𝒜, \mu(X _ {m}) \lt \infty$) and $Y _ {m} \uparrow 𝒴$ ($Y _ {m} \in ℬ, \nu(Y _ {m}) \lt \infty$), apply (1) to the finite measures $\mu(\cdot \cap X _ {m}), \nu(\cdot \cap Y _ {m})$, and let $m \to \infty$ via `Theorem A.25` twice to establish the identity on indicators $\mathbb{1} _ {E}$ for all $E \in 𝒜 \otimes ℬ$. (3) `Theorem A.17` extends the identity to nonnegative $(𝒜 \otimes ℬ)$-measurable simple functions $s _ {n}$, and choosing $0 \le s _ {n} \uparrow f$ and applying `Theorem A.25` twice proves Tonelli's theorem for all measurable $f \ge 0$. (4) For $f \in ℒ^{1}(\mu \otimes \nu)$, decompose $f = f^{+} - f^{-}$ with $0 \le f^{\pm} \le \vert f\vert$; by (3), $g^{\pm}(y) := \int _ {𝒳} f^{\pm}(x, y)\thinspace d\mu(x)$ are $ℬ$-measurable with $\int _ {𝒴} g^{\pm}\thinspace d\nu = \iint f^{\pm}\thinspace d(\mu \otimes \nu) \lt \infty$, so $N := \lbrace y : g^{+}(y) = \infty \text{ or } g^{-}(y) = \infty\rbrace \in ℬ$ has $\nu(N) = 0$. For $y \notin N$, $f(\cdot, y) \in ℒ^{1}(\mu)$ with $\int _ {𝒳} f(x, y)\thinspace d\mu(x) = g^{+}(y) - g^{-}(y)$ (setting the integrand to ${0}$ on the $\nu$-null set $N$), and subtracting the finite Tonelli identities for $f^{+}$ and $f^{-}$ via `Theorem A.17` yields $\int _ {𝒴}(\int _ {𝒳} f\thinspace d\mu)\thinspace d\nu = \iint f\thinspace d(\mu \otimes \nu) = \int _ {𝒳}(\int _ {𝒴} f\thinspace d\nu)\thinspace d\mu$ (justifying `Theorem 4.1`, `Theorem 4.5`, and `Theorem A.27`).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 288-292; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L308-L315). Also: [`theorem_A_23_tonelli`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L317-L323)

---

### Theorem A.24

**Depends on:** Definition A.3, Definition A.17

**Regime.** deterministic; sequence of non-negative functions f_n

**Delivers.** inequality int liminf f_n(x) dx <= liminf int f_n(x) dx

**Statement.**
**Theorem A.24** **Fatou's Lemma**. If $f _ {n}$ is a sequence of non-negative functions then

$$
    \int \liminf _ {n \rightarrow \infty} f _ {n}(x) d x \leq \liminf _ {n \rightarrow \infty} \int f _ {n}(x) d x .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.24): This is a Lebesgue-integral theorem on a measure space $(𝒳, ℱ, \mu)$ (`MeasureTheory.lintegral_liminf_le` in `Mathlib`; Bass (2024, Theorem 7.8) and Davidson (1994, Lemma 4.11)), requiring each $f _ {n} : 𝒳 \to [0, \infty]$ to be $(ℱ, ℬ([0, \infty]))$-measurable and $f _ {n} \ge 0$ $\mu$-a.e. (more generally $f _ {n} \ge -h$ $\mu$-a.e. for a fixed nonnegative $h \in ℒ^{1}(\mu)$, proved by applying the nonnegative case to $f _ {n} + h \ge 0$ and subtracting $\int h\thinspace d\mu \lt \infty$). Nonnegativity (or an $ℒ^{1}(\mu)$ lower bound) cannot be dropped: for $f _ {n} = -\mathbb{1} _ {[n, n+1]}$ on $ℝ$, $\int _ {-\infty}^{\infty} \liminf _ {n \to \infty} f _ {n}(x)\thinspace dx = 0 \gt -1 = \liminf _ {n \to \infty} \int _ {-\infty}^{\infty} f _ {n}(x)\thinspace dx$, while $f _ {n} = \mathbb{1} _ {[n, n+1]} \ge 0$ shows strict inequality ${0 \lt 1}$ can occur. *Proof* via `Theorem A.25`: define $g _ {n}(x) := \inf _ {m \ge n} f _ {m}(x)$; each $g _ {n}$ is measurable with $0 \le g _ {n} \le g _ {n+1}$ and $g _ {n}(x) \uparrow \liminf _ {n \to \infty} f _ {n}(x)$ by `Definition A.3`. For every $m \ge n$, $g _ {n} \le f _ {m}$ gives $\int g _ {n}\thinspace d\mu \le \int f _ {m}\thinspace d\mu$ (Bass (2024, Proposition 7.5)), so $\int g _ {n}\thinspace d\mu \le \inf _ {m \ge n} \int f _ {m}\thinspace d\mu$; letting $n \to \infty$ and applying `Theorem A.25` to $(g _ {n})$ yields $\int \liminf _ {n \to \infty} f _ {n}\thinspace d\mu = \lim _ {n \to \infty} \int g _ {n}\thinspace d\mu \le \liminf _ {n \to \infty} \int f _ {n}\thinspace d\mu$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 294-298; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L325-L331)

---

### Theorem A.25

**Depends on:** Definition A.1, Definition A.17

**Regime.** deterministic; increasing sequence of functions f_n(x) converging pointwise to f(x)

**Delivers.** convergence of integrals int f_n(x) dx -> int f(x) dx as n -> infinity

**Statement.**
**Theorem A.25** **Monotone Convergence Theorem**. If $f _ {n}(x)$ is an increasing sequence of functions which converges pointwise to $f(x)$ then $\int f _ {n}(x) d x \rightarrow \int f(x) d x$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.25): The literal statement omits nonnegativity (or an integrable lower bound) and measurability, without which it is false: on $ℝ$, $f _ {n} = -\mathbb{1} _ {[n, \infty)}$ (or $f _ {n} = -(1/n)\mathbb{1} _ {[0, \infty)}$ in Bass (2024, Example 7.2)) satisfies $f _ {1} \le f _ {2} \le \cdots$ and $f _ {n}(x) \uparrow 0$ pointwise everywhere, yet $\int f _ {n}(x)\thinspace dx = -\infty \not\to 0 = \int 0\thinspace dx$, while for Riemann integrals on $[0, 1]$ enumerating $ℚ \cap [0, 1] = \lbrace q _ {1}, q _ {2}, \dots\rbrace$ and setting $f _ {n} = \mathbb{1} _ {\lbrace q _ {1}, \dots, q _ {n}\rbrace} \uparrow \mathbb{1} _ {ℚ \cap [0, 1]}$ fails because the pointwise limit is not Riemann integrable (`Definition A.17`; Bass (2024, Example 9.2)). Exact Lebesgue statement and proof (`MeasureTheory.lintegral_iSup` in `Mathlib`; Bass (2024, Theorem 7.1), Davidson (1994, Theorem 4.5), and Davidson (1994, Corollary 4.9)): on a measure space $(𝒳, ℱ, \mu)$, let $(f _ {n}) _ {n \ge 1}$ be measurable functions with $0 \le f _ {1} \le f _ {2} \le \cdots$ $\mu$-a.e. and $f _ {n} \uparrow f$ $\mu$-a.e. in $[0, \infty]$ (or $f _ {1} \ge -h$ $\mu$-a.e. with $h \in ℒ^{1}(\mu)$, proved by shifting $f _ {n} + h \ge 0$). Modifying $(f _ {n})$ and $f$ to ${0}$ on the $\mu$-null exceptional set leaves all integrals unchanged (Bass (2024, Proposition 7.5)), so assume $0 \le f _ {n}(x) \le f _ {n+1}(x) \uparrow f(x)$ everywhere. Monotonicity gives $\int f _ {n}\thinspace d\mu \le \int f _ {n+1}\thinspace d\mu \le \int f\thinspace d\mu$, so $L := \lim _ {n \to \infty} \int f _ {n}\thinspace d\mu \le \int f\thinspace d\mu$ in $[0, \infty]$. Conversely, for any nonnegative simple measurable function $s = \sum _ {j=1}^{m} \alpha _ {j}\mathbb{1} _ {E _ {j}} \le f$ and any $c \in (0, 1)$, the measurable sets $A _ {n} := \lbrace x \in 𝒳 : f _ {n}(x) \ge c s(x)\rbrace$ satisfy $A _ {1} \subseteq A _ {2} \subseteq \cdots$ and $\bigcup _ {n=1}^{\infty} A _ {n} = 𝒳$ (since if $s(x) = 0$ then $x \in A _ {1}$, while if $s(x) \gt 0$ then $f(x) \ge s(x) \gt cs(x)$ implies $f _ {n}(x) \ge cs(x)$ for large $n$); continuity of $\mu$ from below gives $L \ge \lim _ {n \to \infty} \int _ {A _ {n}} f _ {n}\thinspace d\mu \ge c \lim _ {n \to \infty} \sum _ {j=1}^{m} \alpha _ {j}\mu(E _ {j} \cap A _ {n}) = c\sum _ {j=1}^{m} \alpha _ {j}\mu(E _ {j}) = c\int s\thinspace d\mu$. Letting $c \uparrow 1$ and taking the supremum over all simple $0 \le s \le f$ gives $L \ge \int f\thinspace d\mu$, hence $\lim _ {n \to \infty} \int f _ {n}\thinspace d\mu = \int f\thinspace d\mu$ (also yielding termwise series integration $\int \sum _ {k=1}^{\infty} u _ {k}\thinspace d\mu = \sum _ {k=1}^{\infty} \int u _ {k}\thinspace d\mu$ for measurable $u _ {k} \ge 0$; Bass (2024, Proposition 7.6)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 300-300; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L333-L342). Also: [`theorem_A_25_bochner`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L344-L352)

---

### Theorem A.26

**Depends on:** Definition A.1, Definition A.17, Definition A.19

**Regime.** deterministic; sequence f_n(x) converging pointwise to f(x) with &#124;f_n(x)&#124; <= g(x) for an integrable function g(x)

**Delivers.** integrability of f(x) and convergence int f_n(x) dx -> int f(x) dx as n -> infinity

**Statement.**
**Theorem A.26** **Dominated Convergence Theorem**. If $f _ {n}(x)$ is a sequence of functions which converges pointwise to $f(x)$ and $\left\vert f _ {n}(x)\right\vert \leq g(x)$ where $g(x)$ is integrable, then $f(x)$ is integrable and $\int f _ {n}(x) d x \rightarrow \int f(x) d x$ as $n \rightarrow \infty$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.26): On a measure space $(𝒳, ℱ, \mu)$, assume each $f _ {n} : 𝒳 \to ℝ$ is $(ℱ, ℬ(ℝ))$-measurable, $g \in ℒ^{1}(\mu)$ (`Definition A.19`, nonnegative measurable with $\int _ {𝒳} g\thinspace d\mu \lt \infty$), $\vert f _ {n}\vert \le g$ $\mu$-a.e. for all $n \ge 1$, and $f _ {n} \to f$ $\mu$-a.e. (`MeasureTheory.tendsto_integral_of_dominated_convergence` in `Mathlib`; Bass (2024, Theorem 7.9) and Davidson (1994, Theorem 4.12)). Integrable domination cannot be omitted: both the escaping bump $f _ {n} = \mathbb{1} _ {[n, n+1]}$ on $ℝ$ and the concentration spike $f _ {n} = n\mathbb{1} _ {(0, 1/n)}$ on $(0, 1)$ (Bass (2024, Example 7.3)) satisfy $f _ {n}(x) \to 0$ pointwise everywhere while $\int f _ {n}(x)\thinspace dx = 1 \not\to 0$. *Proof* via `Theorem A.24` (Bass (2024, Theorem 7.8)): modifying $(f _ {n}), f, g$ on a combined $\mu$-null set so $\vert f _ {n}(x)\vert \le g(x)$ and $f _ {n}(x) \to f(x)$ hold everywhere preserves measurability of $f$ and all integrals; taking limits in $\vert f _ {n}(x)\vert \le g(x)$ gives $\vert f(x)\vert \le g(x)$, so $f \in ℒ^{1}(\mu)$ with $\int \vert f\vert\thinspace d\mu \le \int g\thinspace d\mu \lt \infty$. Moreover, $h _ {n} := 2g - \vert f _ {n} - f\vert \ge 0$ is measurable and satisfies $\liminf _ {n \to \infty} h _ {n} = 2g$; applying `Theorem A.24` and `Theorem A.17` gives $\int 2g\thinspace d\mu \le \liminf _ {n \to \infty} \int (2g - \vert f _ {n} - f\vert)\thinspace d\mu = \int 2g\thinspace d\mu - \limsup _ {n \to \infty} \int \vert f _ {n} - f\vert\thinspace d\mu$. Subtracting the finite number $\int 2g\thinspace d\mu \in [0, \infty)$ forces $\limsup _ {n \to \infty} \int \vert f _ {n} - f\vert\thinspace d\mu \le 0$, so $\lim _ {n \to \infty} \int \vert f _ {n} - f\vert\thinspace d\mu = 0$ and $\vert\int f _ {n}\thinspace d\mu - \int f\thinspace d\mu\vert \le \int \vert f _ {n} - f\vert\thinspace d\mu \to 0$ (Bass (2024, Proposition 7.7)).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 302-302; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L354-L371)

---

### Theorem A.27

**Depends on:** Definition A.10, Definition A.17, Theorem A.23

**Regime.** deterministic; improper Gaussian integral over R

**Delivers.** closed-form identity int\_{-infinity}^{infinity} exp(-x^2) dx = sqrt(pi)

**Statement.**
**Theorem A.27** $\int _ {-\infty}^{\infty} \exp \left(-x^{2}\right) d x=\sqrt{\pi}$.

**Proof.**


$$
    \begin{aligned}
    \left(\int _ {0}^{\infty} \exp \left(-x^{2}\right) d x\right)^{2} & =\int _ {0}^{\infty} \exp \left(-x^{2}\right) d x \int _ {0}^{\infty} \exp \left(-y^{2}\right) d y \cr
    & =\int _ {0}^{\infty} \int _ {0}^{\infty} \exp \left(-\left(x^{2}+y^{2}\right)\right) d x d y \cr
    & =\int _ {0}^{\infty} \int _ {0}^{\pi / 2} r \exp \left(-r^{2}\right) d \theta d r \cr
    & =\frac{\pi}{2} \int _ {0}^{\infty} r \exp \left(-r^{2}\right) d r \cr
    & =\frac{\pi}{4} .
    \end{aligned}
$$

The third equality is the key. It makes the change-of-variables to polar coordinates $x=r \cos \theta$ and $y=r \sin \theta$ so that $x^{2}+y^{2}=r^{2}$. The Jacobian of this transformation is $r$. The region of integration in the $(x, y)$ units is the positive orthont (upper-right region), which corresponds to integrating $\theta$ from 0 to $\pi / 2$ in polar coordinates. The final two equalities are simple integration. Taking the square root we obtain

$$
    \int _ {0}^{\infty} \exp \left(-x^{2}\right) d x=\frac{\sqrt{\pi}}{2} .
$$

Since the integrals over the positive and negative real line are identical we obtain the stated result.

**Note (addendum).** Mathematical completion (valid proof of Theorem A.27): Completing the measure-theoretic and analytical justifications of the printed proof (`integral_gaussian` in `Mathlib`): (1) $I _ {+} := \int _ {0}^{\infty} e^{-x^{2}}\thinspace dx$ is finite and strictly positive since $e^{-1} \le \int _ {0}^{1} e^{-x^{2}}\thinspace dx \le I _ {+} \le \int _ {0}^{1} 1\thinspace dx + \int _ {1}^{\infty} e^{-x}\thinspace dx = 1 + e^{-1} \lt \infty$ (using $x^{2} \ge x$ for $x \ge 1$ and item 5 of `Theorem A.7`). (2) Combining the product $I _ {+}^{2} = (\int _ {0}^{\infty} e^{-x^{2}}\thinspace dx)(\int _ {0}^{\infty} e^{-y^{2}}\thinspace dy)$ into the double integral $\int _ {0}^{\infty}\int _ {0}^{\infty} e^{-(x^{2}+y^{2})}\thinspace dx\thinspace dy$ is justified by Tonelli's Theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) because $(x, y) \mapsto e^{-x^{2}}e^{-y^{2}} = e^{-(x^{2}+y^{2})} \gt 0$ (item 4 of `Theorem A.7`) is continuous and nonnegative on $(0, \infty)^{2}$. (3) The polar coordinate step invokes the multivariate $C^{1}$-diffeomorphism change-of-variables theorem ($\int _ {V} h(𝒖)\thinspace d𝒖 = \int _ {U} h(\Phi(𝒗))\vert\det \mathrm{D}\Phi(𝒗)\vert\thinspace d𝒗$ for open $U, V \subseteq ℝ^{k}$, a $C^{1}$-diffeomorphism $\Phi : U \to V$, and measurable $h \ge 0$; Davidson (1994, Theorem 8.18) and Rudin (1976, Theorem 10.9)): here $\Phi(r, \theta) := (r\cos\theta, r\sin\theta)$ maps $U = (0, \infty) \times (0, \pi/2)$ bijectively onto the open positive orthant $V = (0, \infty)^{2}$ (with smooth inverse $(x, y) \mapsto (\sqrt{x^{2}+y^{2}}, \arctan(y/x)){}$) and has Jacobian determinant $\det\bigl[\substack{\cos\theta\cr \sin\theta}\mkern4mu \substack{-r\sin\theta\cr r\cos\theta}\bigr] = r(\cos^{2}\theta + \sin^{2}\theta) = r \gt 0$. (4) By Tonelli's Theorem and `Theorem A.20` with antiderivative $F(r) = -\frac{1}{2}e^{-r^{2}}$, $\int _ {0}^{\infty} r e^{-r^{2}}\thinspace dr = \lim _ {R \to \infty} (\frac{1}{2} - \frac{1}{2}e^{-R^{2}}) = \frac{1}{2}$, giving $I _ {+}^{2} = \frac{\pi}{2}\cdot\frac{1}{2} = \frac{\pi}{4}$, $I _ {+} = \frac{\sqrt{\pi}}{2} \gt 0$, and $\int _ {-\infty}^{\infty} e^{-x^{2}}\thinspace dx = 2I _ {+} = \sqrt{\pi}$ via $x \mapsto -x$ on $(-\infty, 0)$ (Davidson (1994, Theorem 8.12)); rescaling $x = (z - \mu)/(\sqrt{2}\sigma)$ for ${\sigma \gt 0}$ immediately normalizes the $\mathrm{N}(\mu, \sigma^{2})$ density $\int _ {-\infty}^{\infty} \frac{1}{\sqrt{2\pi}\sigma}\exp(-(z - \mu)^{2}/(2\sigma^{2}))\thinspace dz = 1$ in `Theorem 5.1`.

**Note.** Section A.9 Gaussian Integral. Source passage: Appendix_A/Appendix_A.md, lines 306-306; proof lines 308-326; manuscript p. 378.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L375-L379)

---

### Definition A.20

**Depends on:** Definition A.10, Definition A.17

**Statement.**
**Definition A.20** The **gamma function** for $x\gt0$ is

$$
    \Gamma(x)=\int _ {0}^{\infty} t^{x-1} e^{-t} d t .
$$

**Note (addendum).** Mathematical completion: Convergence of the improper Lebesgue/Riemann integral $\Gamma(x) = \int _ {0}^{\infty} t^{x-1}e^{-t}\thinspace dt$ (`Real.Gamma` in `Mathlib`; Rudin (1976, Definition 8.17), and Gupta and Nagar (1999, Theorem 1.4.1) at $p = 1$) at both $t \to 0^{+}$ and $t \to +\infty$ holds if and only if $x \gt 0$ (or $\mathop{\mathrm{Re}}\nolimits(x) \gt 0$ over $ℂ$): on $(0, 1]$, $0 \lt t^{x-1}e^{-t} \le t^{x-1}$ has finite integral $\lim _ {\epsilon \downarrow 0} \int _ {\epsilon}^{1} t^{x-1}\thinspace dt = 1/x \lt \infty$ for $x \gt 0$ (`Theorem A.18` item 1; whereas for $x \le 0$, $t^{x-1}e^{-t} \ge e^{-1}t^{-1}$ on $(0, 1]$ diverges to $+\infty$ by `Theorem A.18` item 3); on $[1, \infty)$, choosing an integer $m \ge \max(1, x + 1)$ gives $e^{t/2} \ge (t/2)^{m}/m!$ from `Definition A.10`, so $t^{x-1}e^{-t} = t^{x-1}e^{-t/2}e^{-t/2} \le 2^{m}m! t^{x-1-m}e^{-t/2} \le 2^{m}m! e^{-t/2} \in ℒ^{1}([1, \infty))$. Hence $\Gamma(x) \in (0, \infty)$ is well-defined and strictly positive on $(0, \infty)$ (normalizing `Definition (3.17 gamma distribution)` and `Definition (3.16 chi-square distribution)`); moreover, on every compact $[a, b] \subset (0, \infty)$ and integer $k \ge 1$, $\vert\partial _ {x}^{k}(t^{x-1}e^{-t})\vert = \vert\log t\vert^{k}t^{x-1}e^{-t} \le \vert\log t\vert^{k}(t^{a-1} + t^{b-1})e^{-t} \in ℒ^{1}((0, \infty))$, so $\Gamma \in C^{\infty}((0, \infty))$ by `Theorem A.22`.

**Note.** The text notes that the gamma function is not available in closed form and is evaluated numerically. Section A.10 Gamma Function. Source passage: Appendix_A/Appendix_A.md, lines 330-334; manuscript p. 378.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Theorem A.28

**Depends on:** Definition A.1, Definition A.8, Definition A.10, Definition A.17, Definition A.20, Theorem A.18, Theorem A.21, Theorem A.27

**Regime.** deterministic; positive real argument x > 0 (positive integer n in Item 1, x > 1 in Item 2, scale beta > 0 in Item 3, x -> infinity in Item 8)

**Delivers.** factorial relation, functional equation, scaled exponential integral, values at 1 and 1/2, asymptotic ratio, Legendre's Duplication Formula, and Stirling's Approximation

**Statement.**
**Theorem A.28** **Properties of the gamma function**

1. For positive integer $n$, $\Gamma(n)=(n-1)!$
2. For $x\gt1$, $\Gamma(x)=(x-1) \Gamma(x-1)$.
3. $\int _ {0}^{\infty} t^{x-1} \exp (-\beta t) d t=\beta^{-\alpha} \Gamma(x)$.
4. $\Gamma(1)=1$.
5. $\Gamma(1 / 2)=\sqrt{\pi}$.
6. $\lim _ {n \rightarrow \infty} \frac{\Gamma(n+x)}{\Gamma(n) n^{x}}=1$.
7. **Legendre's Duplication Formula**: $\Gamma(x) \Gamma\left(x+\frac{1}{2}\right)=2^{1-2 x} \sqrt{\pi} \Gamma(2 x)$.
8. **Stirling's Approximation**: $\Gamma(x+1)=\sqrt{2 \pi x}\left(\frac{x}{e}\right)^{x}\left(1+O\left(\frac{1}{x}\right)\right)$ as $x \rightarrow \infty$.

**Proof.** Not proved in source. Following the statement, the text outlines proof methods for Parts 1-5 (integration by parts, change of variables, exponential integral, and the Gaussian integral) and states: "Proofs of the remaining properties are advanced and not provided."

**Note (printed slip).** Item 3 prints $\text{'}\beta^{-\alpha} \Gamma(x)$' on the right-hand side; read $\text{'}\beta^{-x} \Gamma(x)$'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.28): Exact parameter domains and complete self-contained proofs of all eight properties (`Real.Gamma_nat_eq_factorial`, `Real.Gamma_add_one`, `Real.Gamma_one`, `Real.Gamma_one_half_eq`, `Real.Gamma_mul_Gamma_add_half`, and `Stirling.tendsto_stirlingSeq_sqrt_pi` in `Mathlib`; Rudin (1976, Theorem 8.18), Rudin (1976, Theorem 8.20), Rudin (1976, Theorem 8.22), and Gupta and Nagar (1999, Theorem 1.4.2) at $p = 1$): (4) $\Gamma(1) = \int _ {0}^{\infty} e^{-t}\thinspace dt = \lim _ {R \to \infty}(1 - e^{-R}) = 1$ by `Theorem A.20`. (2) For $x \gt 1$, `Theorem A.21` on $[\epsilon, R]$ gives $\int _ {\epsilon}^{R} t^{x-1}e^{-t}\thinspace dt = [-t^{x-1}e^{-t}] _ {\epsilon}^{R} + (x - 1)\int _ {\epsilon}^{R} t^{x-2}e^{-t}\thinspace dt$; since $x \gt 1$, $\epsilon^{x-1}e^{-\epsilon} \to 0$ as ${\epsilon \downarrow 0}$ and $R^{x-1}e^{-R} \to 0$ as $R \to \infty$ (`Definition A.20`), yielding $\Gamma(x) = (x - 1)\Gamma(x - 1)$ (equivalently $\Gamma(y + 1) = y\Gamma(y)$ for all $y \gt 0$). (1) Induction on $n \in ℤ _ {\ge 1}$ from items 4 and 2 with `Result (A.3 factorial recurrence)` gives $\Gamma(n) = (n - 1)!$. (3) Requires $x \gt 0$ and ${\beta \gt 0}$ (omitted in the printed statement); substituting $u = \beta t$ ($dt = \beta^{-1}\thinspace du$; Davidson (1994, Theorem 8.12)) yields the corrected formula $\beta^{-x}\Gamma(x)$ (see printed-slip note; normalizing `Definition (3.17 gamma distribution)`). (5) Substituting $t = u^{2}$ ($dt = 2u\thinspace du$ on $(0, \infty){}$) gives $\Gamma(1/2) = 2\int _ {0}^{\infty} e^{-u^{2}}\thinspace du = \sqrt{\pi}$ by `Theorem A.27`. (6) Holds for every $x \in ℝ$ ($n \gt \max(0, -x){}$): for $u, v \gt 0$ and $\lambda \in (0, 1)$, Hölder's inequality (`Definition A.19`; Bass (2024, Proposition 15.1)) with $p = 1/\lambda, q = 1/(1 - \lambda)$ gives $\Gamma(\lambda u + (1 - \lambda)v) = \int _ {0}^{\infty} (t^{u-1}e^{-t})^{\lambda}(t^{v-1}e^{-t})^{1-\lambda}\thinspace dt \le \Gamma(u)^{\lambda}\Gamma(v)^{1-\lambda}$, so $g := \log\Gamma$ is convex on $(0, \infty)$ (Bohr–Mollerup property; Rudin (1976, Theorem 8.19)). For $x \in (0, 1)$ and integer $n \ge 2$, monotonicity of secant slopes of convex $g$ across $n - 1 \lt n \lt n + x \lt n + 1$ gives $x(g(n) - g(n - 1)) \le g(n + x) - g(n) \le x(g(n + 1) - g(n))$; since $g(m + 1) - g(m) = \log m$ by item 2, subtracting $x\log n$ and exponentiating gives $((n - 1)/n)^{x} \le \Gamma(n + x)/(\Gamma(n)n^{x}) \le 1$, which squeezes to ${1}$ as $n \to \infty$, and writing general $x = m + r$ ($m := \lfloor x \rfloor \in ℤ, r \in [0, 1){}$) gives $\frac{\Gamma(n+x)}{\Gamma(n)n^{x}} = \frac{\Gamma(n+r)}{\Gamma(n)n^{r}} \cdot \frac{\Gamma(n+r+m)}{\Gamma(n+r)n^{m}} \to 1 \cdot 1 = 1$ by repeated item 2. (7) For $u, v \gt 0$, define the Beta function $B(u, v) := \int _ {0}^{1} s^{u-1}(1 - s)^{v-1}\thinspace ds$ (`Definition (3.20 beta distribution and beta function)`); Tonelli's Theorem (`Theorem A.23`) and the $C^{1}$-diffeomorphism $(w, s) \in (0, \infty) \times (0, 1) \mapsto (ws, w(1 - s)) \in (0, \infty)^{2}$ (Jacobian determinant $\det\bigl[\substack{s\cr 1-s}\mkern4mu \substack{w\cr -w}\bigr] = -w$, absolute Jacobian $w$; Davidson (1994, Theorem 8.18)) yield $\Gamma(u)\Gamma(v) = \int _ {0}^{\infty}\int _ {0}^{1} w^{u+v-1}e^{-w}s^{u-1}(1 - s)^{v-1}\thinspace ds\thinspace dw = \Gamma(u + v)B(u, v)$ (Rudin (1976, Theorem 8.20); Gupta and Nagar (1999, Theorem 1.4.2)). For $x \gt 0$, symmetry of $s(1 - s)$ around $s = 1/2$ and the substitutions $s = (1 - z)/2$ ($s(1 - s) = (1 - z^{2})/4, d s = -d z/2$) then $z = \sqrt{y}$ ($dz = \frac{1}{2}y^{-1/2}\thinspace dy$) give $B(x, x) = 2\int _ {0}^{1/2} (s(1 - s))^{x-1}\thinspace ds = 2^{2-2x}\int _ {0}^{1} (1 - z^{2})^{x-1}\thinspace dz = 2^{1-2x}\int _ {0}^{1} y^{-1/2}(1 - y)^{x-1}\thinspace dy = 2^{1-2x}B(1/2, x)$, i.e., $\Gamma(x)^{2}/\Gamma(2x) = 2^{1-2x}\sqrt{\pi}\Gamma(x)/\Gamma(x + 1/2)$ by item 5, which rearranges (canceling $\Gamma(x) \gt 0$) to Legendre's formula. (8) For $x \gt 0$, set $r(x) := \log\Gamma(x) - (x - 1/2)\log x + x = \log(\Gamma(x + 1)/(x^{1/2}(x/e)^{x}))$ (by item 2). Setting $t := 1/(2x + 1) \in (0, 1)$ so ${1} + 1/x = (1 + t)/(1 - t)$ and $\log((1 + t)/(1 - t)) = 2\sum _ {k=0}^{\infty} t^{2k+1}/(2k + 1)$ (integrating $2(1 - u^{2})^{-1} = 2\sum _ {k=0}^{\infty} u^{2k}$ on $[0, t]$) gives $r(x + 1) - r(x) = 1 - (x + 1/2)\log(1 + 1/x) = -\sum _ {k=1}^{\infty} t^{2k}/(2k + 1)$. Since $0 \lt \sum _ {k=1}^{\infty} t^{2k}/(2k + 1) \lt \sum _ {k=1}^{\infty} t^{2k}/3 = t^{2}/(3(1 - t^{2})) = 1/(12x(x + 1)) = 1/(12x) - 1/(12(x + 1))$, telescoping over $x, x + 1, \dots, x + m - 1$ gives $-1/(12x) + 1/(12(x + m)) \lt r(x + m) - r(x) \lt 0$. Thus $(r(n)) _ {n \ge 1}$ is strictly decreasing and bounded below by $r(1) - 1/12$, hence converges to a finite limit $C := \lim _ {n \to \infty} r(n) \in ℝ$; item 6 gives $r(x + m) - r(m) = \log\frac{\Gamma(m+x)}{\Gamma(m)m^{x}} + (m + x - \frac{1}{2})\log\frac{m}{m+x} + x \to 0 - x + x = 0$ as $m \to \infty$ (since $(m + x - 1/2)\log(1 - x/(m + x)) \to -x$), so $\lim _ {m \to \infty} r(x + m) = C$ and letting $m \to \infty$ yields $0 \lt r(x) - C \lt 1/(12x)$ for all $x \gt 0$. Finally, taking logarithms of item 7 at $x = n$ and substituting $\log\Gamma(y) = (y - 1/2)\log y - y + C + o(1)$ at $y = n, n + 1/2, 2n$ gives $(2n - 1/2)\log n - 2n + 2C + o(1) = \frac{1}{2}\log(2\pi) + (2n - 1/2)\log n - 2n + C + o(1)$ (using $n\log(1 + 1/(2n)) \to 1/2$), forcing $C = \frac{1}{2}\log(2\pi)$; hence $\Gamma(x + 1) = \sqrt{2\pi x}(x/e)^{x}\exp(\delta(x))$ with $0 \lt \delta(x) \lt 1/(12x)$ for all $x \gt 0$ (Robbins–Stirling bounds; cf. Rudin (1976, Theorem 8.22)), which implies $\vert\exp(\delta(x)) - 1\vert \le e^{1/(12x)}\delta(x) = O(1/x)$ as $x \to \infty$.

**Note.** Section A.10 Gamma Function. Source passage: Appendix_A/Appendix_A.md, lines 338-347; manuscript p. 378-379.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (4) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L858-L882). Also: [`theorem_A_28_part1`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L383-L388), [`theorem_A_28_part8`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L844-L856), [`theorem_A_28_part6_real`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L570-L607), [`theorem_A_28_part8_div`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L685-L842)

---

[Previous part](part_02.md) · [Next part](part_04.md)
