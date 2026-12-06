[Probability and Statistics: records](../README.md) / [`appendix_a`](../appendix_a.md) / part 2 of 4

### Definition A.12

**Depends on:** none

**Statement.**
**Definition A.12** A function $f(x)$ is **continuous** at $x=c$ if for all ${\epsilon\gt0}$ there is some ${\delta\gt0}$ such that $\Vert x-c\Vert \leq \delta$ implies $\Vert f(x)-f(c)\Vert \leq \epsilon$.

**Note (addendum).** Mathematical completion: For a function $f : D \to ℝ^{m}$ on a subset $D \subseteq ℝ^{k}$ and a point $c \in D$ (with $\Vert\cdot\Vert$ denoting the Euclidean norm on $ℝ^{k}$ and $ℝ^{m}$, reducing to $\vert\cdot\vert$ when $k = m = 1$; `ContinuousWithinAt f D c` in `Mathlib`, Magnus and Neudecker (2019, Definition 5.1) and Rudin (1976, Definition 4.5)), the implication must be quantified over $x \in D$ satisfying $\Vert x - c\Vert \le \delta$; this subspace restriction is essential when $c$ is a boundary point of $D$, such as $c \in \lbrace a, b\rbrace$ for continuity on a closed interval $D = [a, b]$ in `Theorem A.14` and `Theorem A.16` (where continuity on compact $D$ implies boundedness, attainment of extrema, and uniform continuity; Bass (2024, Proposition 1.2) and Davidson (1994, Theorem 2.19)). Replacing the weak inequalities $\Vert x - c\Vert \le \delta$ and $\Vert f(x) - f(c)\Vert \le \epsilon$ by strict inequalities $\lt$ yields an equivalent definition.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 124-124; manuscript p. 374.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (4) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.13

**Depends on:** Definition A.1

**Statement.**
**Definition A.13** The **derivative** of $f(x)$, denoted $f^{\prime}(x)$ or $\frac{d}{d x} f(x)$, is

$$
    \frac{d}{d x} f(x)=\lim _ {h \rightarrow 0} \frac{f(x+h)-f(x)}{h} .
$$

A function $f(x)$ is **differentiable** if the derivative exists and is unique.

**Note (addendum).** Mathematical completion: Differentiability of $f$ at $x \in ℝ$ (`DifferentiableAt ℝ f x` / `HasDerivAt f L x` in `Mathlib`; Rudin (1976, Definition 5.1)) requires $f$ to be real-valued on an open neighborhood $(x - r, x + r)$ ($r \gt 0$) and requires the punctured limit $L := \lim _ {h \to 0} (f(x + h) - f(x))/h$ to exist as a *finite* real number $L \in ℝ$: for every ${\epsilon \gt 0}$ there exists $\delta \in (0, r)$ such that $0 \lt \vert h\vert \le \delta$ implies $\vert(f(x + h) - f(x))/h - L\vert \le \epsilon$ (uniqueness of $L$ in $ℝ$ is then automatic by `Definition A.1`). Moreover, differentiability at $x$ implies continuity at $x$ (`Definition A.12`; `DifferentiableAt.continuousAt` in `Mathlib`, Rudin (1976, Theorem 5.2)), since $f(x + h) - f(x) = ((f(x + h) - f(x))/h) \cdot h \to f^{\prime}(x) \cdot 0 = 0$ as $h \to 0$ (whereas $f(x) = \vert x\vert$ is continuous at ${0}$ with distinct one-sided slopes ${\pm 1}$, hence not differentiable at ${0}$).

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 126-132; manuscript p. 374.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.14

**Depends on:** Definition A.1

**Statement.**
**Definition A.14** The **partial derivative** of $f(x, y)$ with respect to $x$ is

$$
    \frac{\partial}{\partial x} f(x, y)=\lim _ {h \rightarrow 0} \frac{f(x+h, y)-f(x, y)}{h} .
$$

**Note (addendum).** Mathematical completion: Requires $f$ to be defined on $(x - r, x + r) \times \lbrace y\rbrace$ for some $r \gt 0$ with a finite punctured limit in $ℝ$. Existence of all first partial derivatives at $(x, y)$ does not imply continuity (`Definition A.12`) or total Fréchet differentiability $f(𝒛 + 𝒉) - f(𝒛) = \mathrm{D}f(𝒛)𝒉 + o(\Vert 𝒉\Vert)$ (`HasFDerivAt` in `Mathlib`; Magnus and Neudecker (2019, Definition 5.2) and Magnus and Neudecker (2019, Theorem 5.4)): for example, $f(x, y) = x y/(x^{2} + y^{2})$ for $(x, y) \ne (0, 0)$ and $f(0, 0) = 0$ has $\partial _ {x} f(0, 0) = \partial _ {y} f(0, 0) = 0$ yet is discontinuous at $(0, 0)$, whereas continuity of all first partial derivatives on an open neighborhood of $𝒛$ guarantees total Fréchet differentiability at $𝒛$ (Magnus and Neudecker (2019, Theorem 5.7); Rudin (1976, Theorem 9.21)). For $𝒙 \in ℝ^{k}$, stacking partial derivatives into the column gradient $\frac{\partial}{\partial 𝒙} h(𝒙) := (\partial h/\partial x _ {1}, \dots, \partial h/\partial x _ {k})^{\prime}$ (`hansen_2022_econometrics :: Definition (A.20 vector derivative)`) yields the linear and quadratic derivative rules $\frac{\partial}{\partial 𝒙}(𝒂^{\prime}𝒙) = \frac{\partial}{\partial 𝒙}(𝒙^{\prime}𝒂) = 𝒂$ and $\frac{\partial}{\partial 𝒙}(𝒙^{\prime}𝑨𝒙) = (𝑨 + 𝑨^{\prime})𝒙$ for $𝒂 \in ℝ^{k}$ and $𝑨 \in ℝ^{k \times k}$, since $\frac{\partial}{\partial x _ {m}}\sum _ {i,j=1}^{k} a _ {ij}x _ {i}x _ {j} = \sum _ {j=1}^{k}(a _ {mj} + a _ {jm})x _ {j}$ (`hansen_2022_econometrics :: Theorem A.6`; Magnus and Neudecker (2019, Section 9.9) and Magnus and Neudecker (2019, Section 9.10)).

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 134-138; manuscript p. 375.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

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

---

### Theorem A.10

**Depends on:** Definition A.13

**Regime.** deterministic; differentiable real-valued functions u(x) and v(x) with v(x) != 0

**Delivers.** quotient rule formula for the derivative of u(x)/v(x)

**Statement.**
**Theorem A.10** **Derivative Rule of Differentiation**. For real-valued functions $u(x)$ and $v(x)$

$$
    \frac{d}{d x} \frac{u(x)}{v(x)}=\frac{v(x) u^{\prime}(x)-u(x) v^{\prime}(x)}{v(x)^{2}} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.10): Despite the printed title \"Derivative Rule\", this is the **Quotient Rule** (`HasDerivAt.div` in `Mathlib`; Rudin (1976, Theorem 5.3)); it requires $u, v : U \to ℝ$ to be differentiable at $x \in U$ ($U \subseteq ℝ$ open) and $v(x) \ne 0$. *Proof*: Because $v$ is differentiable at $x$, $v$ is continuous at $x$ (`Definition A.13`), so $v(x) \ne 0$ gives ${\delta \gt 0}$ such that $(x - \delta, x + \delta) \subseteq U$ and $\vert v(x + h)\vert \ge \vert v(x)\vert/2 \gt 0$ for all $\vert h\vert \le \delta$. For $0 \lt \vert h\vert \le \delta$, the exact algebraic identity $\frac{u(x+h)/v(x+h) - u(x)/v(x)}{h} = \frac{v(x)\frac{u(x+h)-u(x)}{h} - u(x)\frac{v(x+h)-v(x)}{h}}{v(x+h)v(x)}$ holds; letting $h \to 0$ sends the numerator to $v(x)u^{\prime}(x) - u(x)v^{\prime}(x)$ and the denominator to $v(x)^{2} \ne 0$. Similarly, the companion **Product Rule** $(uv)^{\prime}(x) = u^{\prime}(x)v(x) + u(x)v^{\prime}(x)$ (`HasDerivAt.mul`, used in `Theorem A.18` and `Theorem A.21`) follows by letting $h \to 0$ in $\frac{u(x+h)v(x+h) - u(x)v(x)}{h} = u(x+h)\frac{v(x+h)-v(x)}{h} + v(x)\frac{u(x+h)-u(x)}{h}$.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 146-150; manuscript p. 375.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L134-L141)

---

### Theorem A.11

**Depends on:** Definition A.13

**Regime.** deterministic; differentiable real-valued functions g(x) and f(x) and constants a, b

**Delivers.** linearity identity for differentiation

**Statement.**
**Theorem A.11** **Linearity of Differentiation**

$$
    \frac{d}{d x}(a g(x)+b f(x))=a g^{\prime}(x)+b f^{\prime}(x) .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.11): Assume $f, g : U \to ℝ$ are differentiable at $x \in U$ ($U \subseteq ℝ$ open) and $a, b \in ℝ$ are constants (`HasDerivAt.add` and `HasDerivAt.const_mul` in `Mathlib`; Rudin (1976, Theorem 5.3)). *Proof*: For small $h \ne 0$ with $x + h \in U$, $\frac{(ag(x+h) + bf(x+h)) - (ag(x) + bf(x))}{h} = a\frac{g(x+h) - g(x)}{h} + b\frac{f(x+h) - f(x)}{h}$; given ${\epsilon \gt 0}$, choosing ${\delta \gt 0}$ (`Definition A.13`) so that $0 \lt \vert h\vert \le \delta$ implies $\vert\frac{g(x+h)-g(x)}{h} - g^{\prime}(x)\vert \le \frac{\epsilon}{2(\vert a\vert + 1)}$ and $\vert\frac{f(x+h)-f(x)}{h} - f^{\prime}(x)\vert \le \frac{\epsilon}{2(\vert b\vert + 1)}$ yields $\vert\frac{(ag+bf)(x+h)-(ag+bf)(x)}{h} - (ag^{\prime}(x)+bf^{\prime}(x))\vert \le \frac{\vert a\vert}{\vert a\vert+1}\frac{\epsilon}{2} + \frac{\vert b\vert}{\vert b\vert+1}\frac{\epsilon}{2} \lt \epsilon$ by the triangle inequality.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 152-156; manuscript p. 375.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L143-L148)

---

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

---

### Theorem A.13

**Depends on:** Definition A.10, Definition A.11, Definition A.13

**Regime.** deterministic; elementary real functions on their domains of differentiability

**Delivers.** closed-form derivatives of constants, powers, exponentials, and logarithms

**Statement.**
**Theorem A.13** **Common derivatives**

1. $\frac{d}{d x} c=0$
2. $\frac{d}{d x} x^{a}=a x^{a-1}$
3. $\frac{d}{d x} e^{x}=e^{x}$
4. $\frac{d}{d x} \log (x)=\frac{1}{x}$
5. $\frac{d}{d x} a^{x}=a^{x} \log (x)$.

**Proof.** Not proved in source.

**Note (printed slip).** Item 5 prints $\text{'}\frac{d}{dx} a^{x} = a^{x} \log(x)$'; read $\text{'}\frac{d}{dx} a^{x} = a^{x} \log(a)$'.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.13): Exact domains and non-circular proofs (`deriv_const`, `Real.hasDerivAt_rpow_const`, `Real.hasDerivAt_exp`, `Real.hasDerivAt_log` in `Mathlib`; Rudin (1976, Theorem 8.6)): (1) On $ℝ$, $(c - c)/h = 0 \to 0$. (3) On $ℝ$, item 4 of `Theorem A.7` and `Definition A.10` give $\frac{e^{x+h} - e^{x}}{h} - e^{x} = e^{x}\sum _ {i=2}^{\infty} \frac{h^{i-1}}{i!}$ for $0 \lt \vert h\vert \le 1$, and $i! \ge 2(i - 2)!$ ($i \ge 2$) bounds $\vert\sum _ {i=2}^{\infty} \frac{h^{i-1}}{i!}\vert \le \frac{\vert h\vert}{2}\sum _ {m=0}^{\infty}\frac{\vert h\vert^{m}}{m!} = \frac{\vert h\vert}{2}e^{\vert h\vert} \le \frac{e}{2}\vert h\vert \to 0$. (4) On $(0, \infty)$, for $h \in (-x, \infty) \setminus \lbrace0\rbrace$ set $k(h) := \log(x + h) - \log(x) \ne 0$ (by injectivity in `Definition A.11`), so $e^{k(h)} - 1 = h/x$; for $\vert h\vert \le x/2$, $\vert e^{k(h)} - 1\vert = \vert h\vert/x \le 1/2$, and since $e^{u} - 1 \ge u$ for $u \ge 0$ while $1 - e^{u} \le 1/2 \implies e^{-u} \le 2 \implies \vert u\vert \le e^{-u} - 1 = e^{-u}(1 - e^{u}) \le 2\vert e^{u} - 1\vert$ for $u \lt 0$, we obtain $\vert k(h)\vert \le 2\vert h\vert/x \to 0$ as $h \to 0$, whence $\frac{\log(x+h) - \log(x)}{h} = \frac{1}{x}(\frac{e^{k(h)} - 1}{k(h)})^{-1} \to \frac{1}{x} \cdot 1^{-1} = \frac{1}{x}$ by item 3 at ${0}$ (moreover, $\frac{d}{dx}\log\vert x\vert = \frac{1}{x}$ on $ℝ \setminus \lbrace0\rbrace$ via `Theorem A.9` on $(-\infty, 0){}$). (5) For $a \gt 0$ and $x \in ℝ$, writing $a^{x} = \exp(x \log a)$ and applying `Theorem A.9` and item 3 yields the corrected derivative $a^{x}\log(a)$ (see printed-slip note). (2) For general $a \in ℝ$ and $x \gt 0$, writing $x^{a} = \exp(a \log x)$ and applying `Theorem A.9` with items 3–4 gives $\exp(a \log x)(a/x) = a x^{a-1}$; for $a \in ℤ _ {\ge 1}$ the formula holds on all of $ℝ$ via the binomial expansion of $(x + h)^{a}$, for $a = 0$ on $ℝ \setminus \lbrace0\rbrace$ ($x^{0} = 1$), and for $a \in ℤ _ {\lt 0}$ on $ℝ \setminus \lbrace0\rbrace$ by `Theorem A.10`.

**Note.** Section A.6 Differentiation. Source passage: Appendix_A/Appendix_A.md, lines 164-170; manuscript p. 375.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L218-L227). Also: [`theorem_A_13_part1`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L187-L191), [`theorem_A_13_part5`](../../../lean/Hansen_PSE/AppA/DiffCalculus.lean#L211-L216)

---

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

---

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

---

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

---

### Definition A.15

**Depends on:** Definition A.5, Definition A.8, Definition A.13

**Statement.**
**Definition A.15** The **Taylor series expansion** of $f(x)$ at $a$ is

$$
    \sum _ {k=0}^{\infty} \frac{f^{(k)}(a)}{k!}(x-a)^{k} .
$$

**Note (addendum).** Mathematical completion: Forming the Taylor series at $a$ requires $f$ to be infinitely differentiable ($C^{\infty}$, `ContDiff ℝ ⊤` in `Mathlib`) on an open neighborhood of $a$, which suffices for the formal series to exist; the prose remark after `Definition A.16` that infinite differentiability is \"not a sufficient condition\" refers to *convergence of the Taylor series to* $f(x)$ on a neighborhood of $a$. By `Theorem A.16`, the Taylor series at $a$ converges to $f(x)$ if and only if the remainder $r _ {s}(x) = f(x) - \sum _ {k=0}^{s} \frac{f^{(k)}(a)}{k!}(x - a)^{k} \to 0$ as $s \to \infty$; Cauchy's flat function $f(x) = \exp(-1/x^{2})$ for $x \ne 0$ and $f(0) = 0$ lies in $C^{\infty}(ℝ)$ with $f^{(k)}(0) = 0$ for all $k \ge 0$ (Rudin (1976, Exercise 8.1)), so its Maclaurin series (`Definition A.16`) converges everywhere to ${0}$ yet fails to equal $f(x) \gt 0$ for every $x \ne 0$.

**Note.** Following Definition A.16, the text notes that infinite differentiability of $f(x)$ at $a$ is necessary but not sufficient for a Taylor series expansion to exist. Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 208-212; manuscript p. 376.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.16

**Depends on:** Definition A.15

**Statement.**
**Definition A.16** The **Maclaurin series expansion** of $f(x)$ is the Taylor series at $a=0$, thus

$$
    \sum _ {k=0}^{\infty} \frac{f^{(k)}(0)}{k!} x^{k} .
$$

**Note.** Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 214-218; manuscript p. 376.

---

### Definition (A.7 analytic function)

**Depends on:** Definition A.6

**Statement.**
A function $f(x)$ which equals a convergent power series over an interval is called **analytic** in this interval.

**Note (addendum).** Mathematical completion: In real analysis and `Mathlib` (`AnalyticOn ℝ f I`), a function $f : I \to ℝ$ on an open interval $I \subseteq ℝ$ is called **real analytic** on $I$ if locally around every point $a \in I$ there exist $r _ {a} \gt 0$ and coefficients $(c _ {k}) _ {k \ge 0}$ (necessarily $c _ {k} = f^{(k)}(a)/k!$ by termwise differentiation; Rudin (1976, Theorem 8.1)) such that $f(x) = \sum _ {k=0}^{\infty} c _ {k}(x - a)^{k}$ for all $x \in (a - r _ {a}, a + r _ {a}) \cap I$. A function that is real analytic on an unbounded or large open interval $I$ need not equal a single global power series over all of $I$: for example, $f(x) = (1 + x^{2})^{-1}$ is real analytic on all of $ℝ$, whereas its Maclaurin series $\sum _ {m=0}^{\infty} (-1)^{m} x^{2m}$ has radius of convergence ${1}$ and represents $f$ only on $(-1, 1)$ (unlike `Definition A.10`, whose series represents $\exp(x)$ globally on $ℝ$, and moment generating functions in `Theorem 2.17`, which are real analytic on the interior of their convergence strip).

**Note.** Section A.7 Mean Value Theorem. Source passage: Appendix_A/Appendix_A.md, lines 221-221; manuscript p. 376.

**Note (references).** (1) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.17

**Depends on:** Definition A.1, Definition A.5

**Statement.**
**Definition A.17** The **Riemann integral** of $f(x)$ over the interval $[a, b]$ is

$$
    \int _ {a}^{b} f(x) d x=\lim _ {N \rightarrow \infty} \frac{1}{N} \sum _ {i=1}^{N} f\left(a+\frac{i}{N}(b-a)\right) .
$$

The sum on the right is the sum of the areas of the rectangles of width $(b-a) / N$ approximating $f(x)$.

**Note (printed slip).** The displayed formula prints the prefactor $\text{'}\frac{1}{N}$' before the sum; read $\text{'}\frac{b-a}{N}$', matching the rectangle width $(b-a)/N$ stated in the following sentence.

**Note (addendum).** Mathematical completion: Even after replacing the prefactor ${1}/N$ with $(b - a)/N$ (see printed-slip note), the displayed limit is only the uniform right-endpoint Riemann sum, whose convergence is strictly weaker than Riemann integrability: Dirichlet's indicator $f = \mathbb{1} _ {ℚ}$ on $[0, 1]$ satisfies $f(i/N) = 1$ for all $i, N \ge 1$ so $\lim _ {N \to \infty} N^{-1}\sum _ {i=1}^{N} f(i/N) = 1$, yet $f$ is not Riemann integrable on $[0, 1]$ (its lower and upper Darboux sums are ${0}$ and ${1}$, and its Lebesgue integral is ${0}$; Bass (2024, Example 9.2)). Formally, a bounded function $f : [a, b] \to ℝ$ ($-\infty \lt a \le b \lt \infty$) is Riemann integrable with integral $I \in ℝ$ (Rudin (1976, Definition 6.1); Bass (2024, Section 9.1)) if for every ${\epsilon \gt 0}$ there exists ${\delta \gt 0}$ such that $\vert\sum _ {i=1}^{m} f(t _ {i})(x _ {i} - x _ {i-1}) - I\vert \le \epsilon$ for every tagged partition $a = x _ {0} \lt \cdots \lt x _ {m} = b$ of mesh $\max _ {i}(x _ {i} - x _ {i-1}) \le \delta$ and tags $t _ {i} \in [x _ {i-1}, x _ {i}]$. By Lebesgue's criterion (Bass (2024, Theorem 9.1)), a bounded function $f : [a, b] \to ℝ$ is Riemann integrable if and only if $f$ is continuous Lebesgue-almost everywhere on $[a, b]$, in which case its Riemann integral coincides with its Lebesgue integral (`intervalIntegral` in `Mathlib`) and the uniform right-endpoint sum $(b - a)N^{-1}\sum _ {i=1}^{N} f(a + i(b - a)/N)$ converges to $I$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 225-231; manuscript p. 376.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.18

**Depends on:** Definition A.1, Definition A.5

**Statement.**
**Definition A.18** The **Riemann-Stieltijes** integral of $g(x)$ with respect to $f(x)$ over $[a, b]$ is

$$
    \int _ {a}^{b} g(x) d f(x)=\lim _ {N \rightarrow \infty} \sum _ {j=0}^{N-1} g\left(a+\frac{j}{N}(b-a)\right)\left(f\left(a+\frac{j+1}{N}(b-a)\right)-f\left(a+\frac{j}{N}(b-a)\right)\right) .
$$

The sum on the right is a weighted sum of the area of the rectangles weighted by the change in the function $f$.

**Note (addendum).** Mathematical completion: As in `Definition A.17`, true Riemann–Stieltjes integrability on $[a, b]$ (Rudin (1976, Definition 6.1)) requires convergence of $\sum _ {j=0}^{m-1} g(t _ {j})(f(x _ {j+1}) - f(x _ {j}))$ to a common finite limit across all tagged partitions $a = x _ {0} \lt \cdots \lt x _ {m} = b$ with $t _ {j} \in [x _ {j}, x _ {j+1}]$ as $\max _ {j}(x _ {j+1} - x _ {j}) \to 0$. Existence fails if $g$ and $f$ share a discontinuity point (for $g = f = \mathbb{1} _ {[1/2, 1]}$ on $[0, 1]$, left-endpoint tags $t _ {j} = x _ {j}$ give ${0}$ while right-endpoint tags $t _ {j} = x _ {j+1}$ give ${1}$); a standard sufficient condition is that $g$ is continuous on $[a, b]$ and $f$ has bounded variation on $[a, b]$ ($\sup \sum _ {j} \vert f(x _ {j+1}) - f(x _ {j})\vert \lt \infty$, decomposing $f = f _ {1} - f _ {2}$ as a difference of two non-decreasing functions via Jordan's theorem, Bass (2024, Lemma 14.10) and Davidson (1994, Theorem 2.20); Rudin (1976, Theorem 6.8)). In probability theory (`Definition 2.11`), when $f = F$ is a right-continuous non-decreasing cumulative distribution function (`Theorem 2.2`) that may have jump atoms and $g$ is Borel measurable (such as $g = \mathbb{1} _ {(-\infty, c]}$), $\int _ {-\infty}^{\infty} g(x)\thinspace dF(x)$ is defined as the **Lebesgue–Stieltjes integral** $\int _ {ℝ} g\thinspace d\mu _ {F}$ (`StieltjesFunction.measure` in `Mathlib`; Bass (2024, Section 5.3) and Davidson (1994, Example 4.2)) with respect to the unique Borel probability measure $\mu _ {F}$ satisfying $\mu _ {F}((u, v]) = F(v) - F(u)$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 233-239; manuscript p. 376.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition A.19

**Depends on:** Definition A.17

**Statement.**
**Definition A.19** The function $f(x)$ is **integrable** on $𝒳$ if $\int _ {𝒳}\vert f(x)\vert d x\lt\infty$.

**Note (addendum).** Mathematical completion: In measure theory (`Theorem A.23`–`Theorem A.26`) and `Mathlib` (`MeasureTheory.Integrable`), integrability of $f : 𝒳 \to ℝ$ on a measure space $(𝒳, ℱ, \mu)$ ($f \in ℒ^{1}(\mu)$; Bass (2024, Section 7.2) and Davidson (1994, Section 4.1)) requires *both* $(ℱ, ℬ(ℝ))$-measurability (or $\mu$-a.e. strong measurability `AEStronglyMeasurable`) of $f$ *and* $\int _ {𝒳} \vert f(x)\vert\thinspace d\mu(x) \lt \infty$ (matching `Definition 2.23` for expectations): finiteness of $\int \vert f\vert$ alone does not imply measurability of $f$ (if $V \subset [0, 1]$ is a non-measurable Vitali set, Bass (2024, Section 5.4), $f = \mathbb{1} _ {V} - \mathbb{1} _ {[0,1] \setminus V}$ has $\vert f\vert \equiv 1 \in ℒ^{1}([0, 1])$ yet $f$ is neither Riemann nor Lebesgue integrable), and absolute integrability excludes conditionally convergent improper integrals such as $\lim _ {R \to \infty} \int _ {0}^{R} (\sin x)/x\thinspace dx = \pi/2$ where $\int _ {0}^{\infty} \vert\sin x\vert/x\thinspace dx = \infty$ (compare the Cauchy distribution in `Result (3.13 Cauchy integer moments)`). Moreover, $\vert\int _ {𝒳} f\thinspace d\mu\vert \le \int _ {𝒳} \vert f\vert\thinspace d\mu$ (Bass (2024, Proposition 7.7)), and for $1 \le p \lt \infty$ setting $\Vert f\Vert _ {p} := (\int _ {𝒳} \vert f\vert^{p}\thinspace d\mu)^{1/p}$, integrating Young's inequality (`Theorem A.8`) applied to $\vert f\vert/\Vert f\Vert _ {p}$ and $\vert g\vert/\Vert g\Vert _ {q}$ yields **Hölder's inequality** $\int _ {𝒳} \vert fg\vert\thinspace d\mu \le \Vert f\Vert _ {p}\Vert g\Vert _ {q}$ (${1}/p + 1/q = 1$; Bass (2024, Proposition 15.1), `hansen_2022_econometrics :: Result (Hölder's Inequality B.31)`, with $p = q = 2$ giving Cauchy–Schwarz in `Theorem 2.14` and `hansen_2022_econometrics :: Result (Cauchy-Schwarz Inequality B.32)`), while applying Hölder's inequality to $\vert f + g\vert^{p} \le \vert f\vert\thinspace\vert f + g\vert^{p-1} + \vert g\vert\thinspace\vert f + g\vert^{p-1}$ yields **Minkowski's inequality** $\Vert f + g\Vert _ {p} \le \Vert f\Vert _ {p} + \Vert g\Vert _ {p}$ (Bass (2024, Proposition 15.3); `Theorem 2.15` and `hansen_2022_econometrics :: Result (Minkowski's Inequality B.34)`).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 241-241; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem A.17

**Depends on:** Definition A.17

**Regime.** deterministic; integrable functions g(x) and f(x) on [a, b] and constants c, d

**Delivers.** linearity identity for definite integrals

**Statement.**
**Theorem A.17** **Linearity of Integration**

$$
    \int _ {a}^{b}(c g(x)+d f(x)) d x=c \int _ {a}^{b} g(x) d x+d \int _ {a}^{b} f(x) d x .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.17): Assume $f, g$ are Riemann integrable on $[a, b]$ ($-\infty \lt a \le b \lt \infty$; Rudin (1976, Theorem 6.12)) or Lebesgue integrable ($f, g \in ℒ^{1}(\mu)$ per `Definition A.19`, avoiding $\infty - \infty$; `MeasureTheory.integral_add` and `MeasureTheory.integral_smul` in `Mathlib`, Bass (2024, Theorem 7.4), Bass (2024, Proposition 7.5), and Davidson (1994, Theorem 4.7)), and $c, d \in ℝ$. *Proof*: (1) *Riemann setting*: For every tagged partition $\lbrace(x _ {i-1}, x _ {i}, t _ {i})\rbrace _ {i=1}^{m}$ of $[a, b]$, finite-sum distributivity gives $\sum _ {i=1}^{m}(cg(t _ {i}) + df(t _ {i}))(x _ {i} - x _ {i-1}) = c\sum _ {i=1}^{m} g(t _ {i})(x _ {i} - x _ {i-1}) + d\sum _ {i=1}^{m} f(t _ {i})(x _ {i} - x _ {i-1})$, and letting $\max _ {i}(x _ {i} - x _ {i-1}) \to 0$ yields linearity. (2) *Lebesgue setting*: For nonnegative simple functions $s = \sum _ {i=1}^{m} \alpha _ {i}\mathbb{1} _ {A _ {i}}$ and $t = \sum _ {j=1}^{r} \beta _ {j}\mathbb{1} _ {B _ {j}}$ (with disjoint partitions $\lbrace A _ {i}\rbrace, \lbrace B _ {j}\rbrace$ of $𝒳$), writing $s + t = \sum _ {i,j}(\alpha _ {i} + \beta _ {j})\mathbb{1} _ {A _ {i} \cap B _ {j}}$ and using finite additivity of $\mu$ gives $\int (s + t)\thinspace d\mu = \int s\thinspace d\mu + \int t\thinspace d\mu$, and $\int \gamma s\thinspace d\mu = \gamma \int s\thinspace d\mu$ for ${\gamma \ge 0}$. Approximating nonnegative measurable $u, v \ge 0$ by non-decreasing simple sequences $0 \le s _ {n} \uparrow u$, $0 \le t _ {n} \uparrow v$ and applying `Theorem A.25` gives $\int (u + v)\thinspace d\mu = \int u\thinspace d\mu + \int v\thinspace d\mu$. Finally, for $f, g \in ℒ^{1}(\mu)$, setting $h := f + g \in ℒ^{1}(\mu)$ ($\vert h\vert \le \vert f\vert + \vert g\vert$) gives $h^{+} - h^{-} = f^{+} - f^{-} + g^{+} - g^{-}$, i.e., $h^{+} + f^{-} + g^{-} = h^{-} + f^{+} + g^{+}$; integrating both nonnegative sides and subtracting finite integrals gives $\int (f + g)\thinspace d\mu = \int f\thinspace d\mu + \int g\thinspace d\mu$, while checking $c \ge 0$ and $c \lt 0$ ($(c f)^{+} = (-c)f^{-}, (c f)^{-} = (-c)f^{+}$) gives $\int cf\thinspace d\mu = c\int f\thinspace d\mu$ (underpinning linearity of expectation in `Theorem 2.1` and `Theorem 2.5`).

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 243-247; manuscript p. 377.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L31-L38). Also: [`theorem_A_17_measure`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L40-L45)

---

### Theorem A.18

**Depends on:** Definition A.10, Definition A.11, Definition A.17

**Regime.** deterministic; elementary real functions on their domains

**Delivers.** indefinite antiderivative formulas for power, exponential, reciprocal, and logarithmic functions

**Statement.**
**Theorem A.18** **Common Integrals**

1. $\int x^{a} d x=\frac{1}{a+1} x^{a+1}+C$
2. $\int e^{x} d x=e^{x}+C$
3. $\int \frac{1}{x} d x=\log \vert x\vert+C$
4. $\int \log x=x \log x-x+C$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.18): Each indefinite-integral formula $\int h(x)\thinspace dx = H(x) + C$ asserts that on any *connected* open interval $I$ in the domain of $h$, $H^{\prime}(x) = h(x)$ on $I$ and every antiderivative $\widetilde{H}$ on $I$ equals $H(x) + C$ for some constant $C \in ℝ$ (since $(\widetilde{H} - H)^{\prime} = 0$ on $I$ implies $(\widetilde{H} - H)(x) = (\widetilde{H} - H)(x _ {0})$ by `Theorem A.14`). Exact domain restrictions and verifications via `Theorem A.13`: (1) requires $a \ne -1$ (omitted in the printed statement; at $a = -1$, $a + 1 = 0$ and item 3 applies instead) on $(0, \infty)$ for general real $a \ne -1$ (on all of $ℝ$ for $a \in ℤ _ {\ge 0}$, and on $(-\infty, 0)$ or $(0, \infty)$ separately for integers $a \le -2$), verified by $\frac{d}{dx}(\frac{1}{a+1}x^{a+1} + C) = \frac{a+1}{a+1}x^{a} = x^{a}$; (2) holds on $ℝ$ since $\frac{d}{dx}(e^{x} + C) = e^{x}$; (3) holds separately on $(-\infty, 0)$ and on $(0, \infty)$ (on the disconnected union $ℝ \setminus \lbrace0\rbrace$ the constants $C _ {-}$ and $C _ {+}$ on the two half-lines may differ), verified by $\frac{d}{dx}\log(x) = 1/x$ for $x \gt 0$ and $\frac{d}{dx}\log(-x) = (-1)/(-x) = 1/x$ for $x \lt 0$ via `Theorem A.9`; (4) (reading $\int \log x\thinspace dx$ with differential $d x$) holds on $(0, \infty)$, verified by the product rule (`Theorem A.10`) $\frac{d}{dx}(x\log x - x + C) = 1 \cdot \log x + x(1/x) - 1 = \log x$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 249-254; manuscript p. 377.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L80-L92). Also: [`theorem_A_18_part1`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L47-L57), [`theorem_A_18_part4`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L72-L78)

---

[Previous part](part_01.md) · [Next part](part_03.md)
