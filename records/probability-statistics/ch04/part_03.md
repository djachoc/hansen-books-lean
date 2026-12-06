[Probability and Statistics: records](../README.md) / [`ch04`](../ch04.md) / part 3 of 3

### Definition (4.18 componentwise vector events)

**Depends on:** Definition (4.18 column vector notation)

**Statement.**
Multivariate random vectors are written as

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    \vdots \cr
    X _ {m}
    \end{array}\right) .
$$

Some authors use the notation $\vec{X}$ or $𝐗$ to denote a random vector.

The equality $\lbrace X=x\rbrace$ and inequality $\lbrace X \leq x\rbrace$ hold if and only if they hold for all components. Thus $\lbrace X=x\rbrace$ means $\left\lbrace X _ {1}=x _ {1}, X _ {2}=x _ {2}, \ldots, X _ {m}=x _ {m}\right\rbrace$, and similarly $\lbrace X \leq x\rbrace$ means $\left\lbrace X _ {1} \leq x _ {1}, X _ {2} \leq x _ {2}, \ldots, X _ {m} \leq x _ {m}\right\rbrace$. The probability notation $ℙ[X \leq x]$ means $ℙ\left[X _ {1} \leq x _ {1}, X _ {2} \leq x _ {2}, \ldots, X _ {m} \leq x _ {m}\right]$.

**Note (addendum).** Mathematical completion: Note a key multivariate set-operation subtlety for $m \ge 2$: because componentwise $\le$ on $ℝ^{m}$ is a partial order rather than a total order, $\lbrace X \le x\rbrace = \bigcap _ {i=1}^{m}\lbrace X _ {i} \le x _ {i}\rbrace$ has complement $\lbrace X \le x\rbrace^{c} = \bigcup _ {i=1}^{m}\lbrace X _ {i} \gt x _ {i}\rbrace$, which strictly contains $\bigcap _ {i=1}^{m}\lbrace X _ {i} \gt x _ {i}\rbrace$ (hence $ℙ[\forall i,\thinspace X _ {i} \gt x _ {i}] \ne 1 - F(x)$ for $m \ge 2$).

**Note.** Section 4.18 Vector Notation. Source passage: Ch_04/Ch_04.md, lines 1069-1082; manuscript p. 100.

---

### Definition (4.18 integration over a vector argument)

**Depends on:** Definition (4.18 column vector notation)

**Statement.**
When integrating over $ℝ^{m}$ it is convenient to use the following notation. If $f(x)=f\left(x _ {1}, \ldots, x _ {m}\right)$, write

$$
    \int f(x) d x=\int \cdots \int f\left(x _ {1}, \ldots, x _ {m}\right) d x _ {1} \cdots d x _ {m} .
$$

Thus an integral with respect to a vector argument $d x$ is short-hand for an $m$-fold integral. The notation on the left is more compact and easier to read. We use the notation on the right when we want to be specific about the arguments.

**Note (addendum).** Mathematical completion: In measure theory, $\int _ {ℝ^{m}} f(x)\thinspace dx$ denotes integration with respect to $m$-dimensional Lebesgue product measure $\lambda _ {m} = \lambda _ {1}^{\otimes m}$ (Bass (2024, Definition (n-dimensional Lebesgue measure))); for a Borel-measurable function $f : ℝ^{m} \to ℝ$, equality with the $m$-fold iterated integral $\int _ {-\infty}^{\infty}\cdots\int _ {-\infty}^{\infty} f(x _ {1}, \ldots, x _ {m})\thinspace dx _ {1}\cdots dx _ {m}$ (in any coordinate permutation) holds whenever $f \ge 0$ on $ℝ^{m}$ (by Tonelli's theorem) or $\int _ {ℝ^{m}} \vert f(x)\vert\thinspace dx \lt \infty$ (by Fubini's theorem; `Theorem A.23`, Bass (2024, Theorem 11.3)).

**Note.** Section 4.18 Vector Notation. Source passage: Ch_04/Ch_04.md, lines 1084-1090; manuscript p. 100.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Theorem 4.17

**Depends on:** none

**Regime.** Deterministic finite sequence of real numbers.

**Delivers.** Scalar triangle inequality for a finite sum.

**Statement.**
**Theorem 4.17** For any real numbers $x _ {j}$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (4.4)
$$

**Proof.**
Take the case $m=2$. Observe that

$$
    \begin{aligned}
    & -\left\vert x _ {1}\right\vert \leq x _ {1} \leq\left\vert x _ {1}\right\vert \cr
    & -\left\vert x _ {2}\right\vert \leq x _ {2} \leq\left\vert x _ {2}\right\vert .
    \end{aligned}
$$

Adding, we find

$$
    -\left\vert x _ {1}\right\vert-\left\vert x _ {2}\right\vert \leq x _ {1}+x _ {2} \leq\left\vert x _ {1}\right\vert+\left\vert x _ {2}\right\vert
$$

which is (4.4) for $m=2$. For $m\gt2$, we apply (4.4) $m-1$ times.

**Note (addendum).** Mathematical completion: Holds for every integer $m \ge 1$ (`abs_sum_le_sum_abs` in `Mathlib`; `hansen_2022_econometrics :: Result (Triangle Inequality B.1)` and `hansen_2022_econometrics :: Result (Triangle Inequality B.9)`): $m = 1$ is $\vert x _ {1}\vert \le \vert x _ {1}\vert$, and the inductive step from $k$ to $k + 1$ applies the proved $m = 2$ inequality to $s _ {k} := \sum _ {j=1}^{k} x _ {j}$ and $x _ {k+1}$ via $\vert s _ {k} + x _ {k+1}\vert \le \vert s _ {k}\vert + \vert x _ {k+1}\vert \le \sum _ {j=1}^{k+1} \vert x _ {j}\vert$. Since $(\vert a\vert + \vert b\vert)^{2} - \vert a + b\vert^{2} = 2(\vert ab\vert - ab)$, equality in (4.4) holds if and only if all nonzero coordinates $x _ {j}$ share the same sign, i.e., $x _ {i}x _ {j} \ge 0$ for all $i, j \in \lbrace1, \ldots, m\rbrace$.

**Note.** Section 4.19 Triangle Inequalities. Source passage: Ch_04/Ch_04.md, lines 1094-1098; proof lines 1100-1115; manuscript p. 101.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L28-L32). Also: [`theorem_4_17_fin`](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L34-L38)

---

### Theorem 4.18

**Depends on:** Definition (4.18 Euclidean norm)

**Regime.** Deterministic real vector of finite dimension.

**Delivers.** Upper bound on the Euclidean norm by the sum of absolute components.

**Statement.**
**Theorem 4.18** For any vector $x=\left(x _ {1}, \ldots, x _ {m}\right)^{\prime}$

$$
    \Vert x\Vert \leq \sum _ {i=1}^{m}\left\vert x _ {i}\right\vert . \qquad (4.5)
$$

**Proof.**
Without loss of generality assume $\sum _ {i=1}^{m}\left\vert x _ {i}\right\vert=1$. This implies $\left\vert x _ {i}\right\vert \leq 1$ and thus $x _ {i}^{2} \leq\left\vert x _ {i}\right\vert$. Hence

$$
    \Vert x\Vert^{2}=\sum _ {i=1}^{m} x _ {i}^{2} \leq \sum _ {i=1}^{m}\left\vert x _ {i}\right\vert=1 .
$$

Taking the square root of the two sides completes the proof.

**Note (addendum).** Mathematical completion: Normalizing to $\sum _ {i=1}^{m} \vert x _ {i}\vert = 1$ via $\tilde{x} = x / (\sum _ {i=1}^{m} \vert x _ {i}\vert)$ requires $\sum _ {i=1}^{m} \vert x _ {i}\vert \gt 0$ ($x \ne 0$, using positive homogeneity $\Vert\tilde{x}\Vert = \Vert x\Vert / \sum _ {i=1}^{m} \vert x _ {i}\vert$); when $x = 0 \in ℝ^{m}$, $\Vert0\Vert = 0 \le 0$ holds trivially (cf. `Theorem 2.15` at $t = 1, s = 2$ and `hansen_2022_econometrics :: Result (Norm Equivalence B.20)`). Equivalently without normalization, $(\sum _ {i=1}^{m} \vert x _ {i}\vert)^{2} - \Vert x\Vert^{2} = 2\sum _ {1 \le i \lt j \le m} \vert x _ {i}\vert\thinspace\vert x _ {j}\vert \ge 0$, which shows equality in (4.5) holds if and only if at most one coordinate $x _ {i}$ is nonzero; combining with `Theorem 4.19` applied to $(\vert x _ {1}\vert, \ldots, \vert x _ {m}\vert)^{\prime}$ and $(1, \ldots, 1)^{\prime}$ gives the two-sided $\ell _ {1}\text{-}\ell _ {2}$ norm equivalence $m^{-1/2}\sum _ {i=1}^{m} \vert x _ {i}\vert \le \Vert x\Vert \le \sum _ {i=1}^{m} \vert x _ {i}\vert$ (with lower equality iff $\vert x _ {1}\vert = \cdots = \vert x _ {m}\vert$).

**Note.** Section 4.19 Triangle Inequalities. Source passage: Ch_04/Ch_04.md, lines 1117-1121; proof lines 1123-1129; manuscript p. 101.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L40-L49)

---

### Theorem 4.19

**Depends on:** Definition (4.18 Euclidean norm), Theorem 4.17, Theorem 4.11

**Regime.** Deterministic pair of real vectors of the same finite dimension.

**Delivers.** Upper bound on the absolute inner product by the product of Euclidean norms.

**Statement.**
**Theorem 4.19** **Schwarz Inequality**. For any $m$-vectors $x$ and $y$

$$
    \left\vert x^{\prime} y\right\vert \leq\Vert x\Vert\Vert y\Vert . \qquad (4.6)
$$

**Referenced equations:**

$$
    \vert a b\vert=\sqrt{a^{2}} \sqrt{b^{2}} \leq \frac{a^{2}+b^{2}}{2} . \qquad (4.1)
$$

**Proof.**
Without loss of generality assume $\Vert x\Vert=1$ and $\Vert y\Vert=1$ so our goal is to show that $\left\vert x^{\prime} y\right\vert \leq 1$. By Theorem 4.17 and then applying (4.1) to $\left\vert x _ {i} y _ {i}\right\vert=\left\vert x _ {i}\right\vert\left\vert y _ {i}\right\vert$ we find

$$
    \left\vert x^{\prime} y\right\vert=\left\vert\sum _ {i=1}^{m} x _ {i} y _ {i}\right\vert \leq \sum _ {i=1}^{m}\left\vert x _ {i} y _ {i}\right\vert \leq \frac{1}{2} \sum _ {i=1}^{m} x _ {i}^{2}+\frac{1}{2} \sum _ {i=1}^{m} y _ {i}^{2}=1 .
$$

the final equality since $\Vert x\Vert=1$ and $\Vert y\Vert=1$. This is (4.6).

**Note (addendum).** Mathematical completion: Normalizing $\tilde{x} = x/\Vert x\Vert$ and $\tilde{y} = y/\Vert y\Vert$ to $\Vert\tilde{x}\Vert = \Vert\tilde{y}\Vert = 1$ (`abs_real_inner_le_norm` in `Mathlib`; Bass (2024, Theorem 19.2), Horn and Johnson (2012, Theorem 5.1.4), Magnus and Neudecker (2019, Theorem 11.1), `hansen_2022_econometrics :: Result (Schwarz Inequality B.12)`) requires $x \ne 0$ and $y \ne 0$; if $x = 0$ or $y = 0$, both $\vert x^{\prime}y\vert$ and $\Vert x\Vert\thinspace\Vert y\Vert$ equal ${0}$ so (4.6) holds directly. By Lagrange's identity $\Vert x\Vert^{2}\Vert y\Vert^{2} - (x^{\prime}y)^{2} = \sum _ {1 \le i \lt j \le m} (x _ {i}y _ {j} - x _ {j}y _ {i})^{2} \ge 0$, equality $\vert x^{\prime}y\vert = \Vert x\Vert\thinspace\Vert y\Vert$ holds if and only if $x$ and $y$ are linearly dependent ($x = 0$ or $y = \lambda x$ for some $\lambda \in ℝ$, with signed equality $x^{\prime}y = \Vert x\Vert\thinspace\Vert y\Vert$ iff $x = 0$ or $y = \lambda x$ with ${\lambda \ge 0}$).

**Note.** The proof uses the scalar inequality (4.1) from the proof of Theorem 4.11. Section 4.19 Triangle Inequalities. Source passage: Ch_04/Ch_04.md, lines 1131-1135; proof lines 1137-1143; manuscript p. 101.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L51-L55). Also: [`theorem_4_19_sum`](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L57-L66)

---

### Theorem 4.20

**Depends on:** Definition (4.18 Euclidean norm), Theorem 4.19

**Regime.** Deterministic pair of real vectors of the same finite dimension.

**Delivers.** Triangle inequality for the Euclidean norm.

**Statement.**
**Theorem 4.20** For any $m$-vectors $x$ and $y$

$$
    \Vert x+y\Vert \leq\Vert x\Vert+\Vert y\Vert . \qquad (4.7)
$$

**Referenced equations:**

$$
    \left\vert x^{\prime} y\right\vert \leq\Vert x\Vert\Vert y\Vert . \qquad (4.6)
$$

**Proof.**
We apply (4.6)

$$
    \begin{aligned}
    \Vert x+y\Vert^{2} & =x^{\prime} x+2 x^{\prime} y+y^{\prime} y \cr
    & \leq\Vert x\Vert^{2}+2\Vert x\Vert\Vert y\Vert+\Vert y\Vert^{2} \cr
    & =(\Vert x\Vert+\Vert y\Vert)^{2} .
    \end{aligned}
$$

Taking the square root of the two sides completes the proof.

**Note (addendum).** Mathematical completion: The inequality step (`norm_add_le` in `Mathlib`; Bass (2024, Proposition 19.3), Horn and Johnson (2012, Definition 5.1.1), `hansen_2022_econometrics :: Result (Triangle Inequality B.14)`) uses $x^{\prime}y \le \vert x^{\prime}y\vert \le \Vert x\Vert\thinspace\Vert y\Vert$ from `Theorem 4.19`, and taking square roots preserves order because $\Vert x + y\Vert \ge 0$, $\Vert x\Vert + \Vert y\Vert \ge 0$, and $t \mapsto \sqrt{t}$ is strictly increasing on $[0, \infty)$ (likewise giving the reverse triangle inequality $\vert\Vert x\Vert - \Vert y\Vert\vert \le \Vert x - y\Vert$; Horn and Johnson (2012, Lemma 5.1.2)). Equality $\Vert x + y\Vert = \Vert x\Vert + \Vert y\Vert$ holds if and only if $x^{\prime}y = \Vert x\Vert\thinspace\Vert y\Vert$, i.e., $x = 0$ or $y = \lambda x$ for some ${\lambda \ge 0}$.

**Note.** Section 4.19 Triangle Inequalities. Source passage: Ch_04/Ch_04.md, lines 1145-1149; proof lines 1151-1161; manuscript p. 101.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L68-L72)

---

### Definition 4.16

**Depends on:** Definition (4.18 column vector notation), Definition (4.18 transpose)

**Statement.**
**Definition 4.16** A **multivariate random vector** is a function from the sample space to $ℝ^{m}$, written as $X=\left(X _ {1}, X _ {2}, \ldots, X _ {m}\right)^{\prime}$.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$ with $m \ge 1$, a multivariate random vector is a measurable function $X : (\Omega, ℱ) \to (ℝ^{m}, ℬ(ℝ^{m}))$ (`Measurable` in `Mathlib`; Bass (2024, Definition (random vector and joint law))); since $ℬ(ℝ^{m}) = \bigotimes _ {j=1}^{m}ℬ(ℝ)$, $X$ is $ℬ(ℝ^{m})$-measurable if and only if each coordinate $X _ {j} : \Omega \to ℝ$ ($j = 1, \ldots, m$) is an $ℱ$-measurable random variable (`Definition 2.1`).

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1167-1167; manuscript p. 102.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Definition 4.17

**Depends on:** Definition 4.16, Definition (4.18 componentwise vector events)

**Statement.**
**Definition 4.17** The **joint distribution function** is $F(x)=ℙ[X \leq x]=ℙ\left[X _ {1} \leq x _ {1}, \ldots, X _ {m} \leq x _ {m}\right]$.

**Note (addendum).** Mathematical completion: A function $F : ℝ^{m} \to [0, 1]$ is the joint CDF of a random vector $X \in ℝ^{m}$ (Davidson (1994, Section 8.4), Magnus and Neudecker (2019, Section 12.2)) if and only if it is right-continuous in each coordinate, satisfies $\lim _ {x _ {j} \to -\infty} F(x) = 0$ for every $j \in \lbrace1, \ldots, m\rbrace$ and $\lim _ {\min _ {1 \le j \le m} x _ {j} \to +\infty} F(x) = 1$, and is $m$-increasing: for every half-open box $(a, b] = \prod _ {j=1}^{m}(a _ {j}, b _ {j}]$ with $a \le b$ componentwise, $\Delta _ {(a, b]}F := \sum _ {\varepsilon \in \lbrace0, 1\rbrace^{m}} (-1)^{m - \sum _ {j=1}^{m} \varepsilon _ {j}} F(\varepsilon _ {1}b _ {1} + (1 - \varepsilon _ {1})a _ {1}, \ldots, \varepsilon _ {m}b _ {m} + (1 - \varepsilon _ {m})a _ {m}) = ℙ[a \lt X \le b] \ge 0$.

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1171-1171; manuscript p. 102.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Definition 4.18

**Depends on:** Definition 4.16, Definition (4.18 componentwise vector events)

**Statement.**
**Definition 4.18** For discrete random vectors, the **joint probability mass function** is $\pi(x)=ℙ[X=x]$.

**Note (addendum).** Mathematical completion: A random vector $X \in ℝ^{m}$ is discrete if $ℙ[X \in 𝒮] = 1$ for a countable set $𝒮 \subset ℝ^{m}$, in which case $\pi(x) \ge 0$ for all $x \in ℝ^{m}$, $\lbrace x \in ℝ^{m} : \pi(x) \gt 0\rbrace$ is countable, and $\sum _ {x \in 𝒮} \pi(x) = 1$ (independent of summation order by Tonelli's theorem for counting measure; Bass (2024, Example 11.6)).

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1173-1173; manuscript p. 102.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Definition 4.19

**Depends on:** Definition 4.17

**Statement.**
**Definition 4.19** When $F(x)$ is continuous and differentiable its **joint density** $f(x)$ equals

$$
    f(x)=\frac{\partial^{m}}{\partial x _ {1} \cdots \partial x _ {m}} F(x) .
$$

**Note (addendum).** Mathematical completion: Existence of a joint density $f \in L^{1}(ℝ^{m})$ ($f \ge 0$, $\int _ {ℝ^{m}} f(x)\thinspace dx = 1$) requires absolute continuity $ℙ _ {X} \ll \lambda _ {m}$ (`MeasureTheory.Measure.AbsolutelyContinuous` in `Mathlib`; Bass (2024, Theorem 13.4)), i.e., $F(x) = \int _ {-\infty}^{x _ {1}}\cdots\int _ {-\infty}^{x _ {m}} f(u _ {1}, \ldots, u _ {m})\thinspace du _ {m}\cdots du _ {1}$ for all $x \in ℝ^{m}$ (Magnus and Neudecker (2019, Definition (Eq. 12.3))); the displayed $m$-th order mixed partial derivative holds wherever $F \in C^{m}$ near $x$ (with differentiation order immaterial by Clairaut's theorem; Rudin (1976, Theorem 9.41)) and $\lambda _ {m}$-almost everywhere for general $f \in L^{1}(ℝ^{m})$.

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1175-1179; manuscript p. 102.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

---

### Definition 4.20

**Depends on:** Definition 4.16

**Statement.**
**Definition 4.20** The **expectation** of $X \in ℝ^{m}$ is the vector of expectations of its elements:

$$
    𝔼[X]=\left(\begin{array}{c}
    𝔼\left[X _ {1}\right] \cr
    𝔼\left[X _ {2}\right] \cr
    \vdots \cr
    𝔼\left[X _ {m}\right]
    \end{array}\right) .
$$

**Note (addendum).** Mathematical completion: The expectation vector $𝔼[X] \in ℝ^{m}$ (`MeasureTheory.integral` Bochner integral in `Mathlib`; Magnus and Neudecker (2019, Section 12.4)) exists as a finite real vector if and only if $𝔼\vert X _ {j}\vert \lt \infty$ for every $j \in \lbrace1, \ldots, m\rbrace$, which by `Theorem 4.23` is equivalent to $𝔼\Vert X\Vert \lt \infty$ ($X \in L^{1}(\Omega; ℝ^{m}){}$).

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1181-1190; manuscript p. 102.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Definition 4.21

**Depends on:** Definition 4.20, Definition (4.18 transpose)

**Statement.**
**Definition 4.21** The $m \times m$ **covariance matrix** of $X \in ℝ^{m}$ is

$$
    \mathop{\mathrm{var}}\nolimits[X]=𝔼\left[(X-𝔼[X])(X-𝔼[X])^{\prime}\right] .
$$

and is commonly written as $\mathop{\mathrm{var}}\nolimits[X]=\Sigma$.

**Note (addendum).** Mathematical completion: All $m^{2}$ entries of $\Sigma = \mathop{\mathrm{var}}\nolimits[X]$ exist and are finite if and only if $𝔼[X _ {j}^{2}] \lt \infty$ for all $j = 1, \ldots, m$, equivalently $𝔼[\Vert X\Vert^{2}] = \sum _ {j=1}^{m} 𝔼[X _ {j}^{2}] \lt \infty$ (under which `Theorem 4.11` gives $𝔼\vert(X _ {i} - 𝔼[X _ {i}])(X _ {j} - 𝔼[X _ {j}])\vert \lt \infty$ for every pair $(i, j)$; cf. `hansen_2022_econometrics :: Definition (2.21 covariance matrix)` and Magnus and Neudecker (2019, Definition (Eq. 12.9))). Expanding the outer product by entrywise linearity yields $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[XX^{\prime}] - 𝔼[X]𝔼[X]^{\prime}$ and $\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{var}}\nolimits[X]) = 𝔼[\Vert X - 𝔼[X]\Vert^{2}]$.

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1192-1198; manuscript p. 102.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Definition (4.20 entries of the covariance matrix)

**Depends on:** Definition 4.21, Definition 4.12

**Statement.**
When applied to a random vector, $\mathop{\mathrm{var}}\nolimits[X]$ is a matrix. It has elements

$$
    \Sigma=\left(\begin{array}{cccc}
    \sigma _ {1}^{2} & \sigma _ {12} & \cdots & \sigma _ {1 m} \cr
    \sigma _ {21} & \sigma _ {2}^{2} & \cdots & \sigma _ {2 m} \cr
    \vdots & \vdots & \ddots & \vdots \cr
    \sigma _ {m 1} & \sigma _ {m 2} & \cdots & \sigma _ {m}^{2}
    \end{array}\right)
$$

where $\sigma _ {j}^{2}=\mathop{\mathrm{var}}\nolimits\left[X _ {j}\right]$ and $\sigma _ {i j}=\mathop{\mathrm{cov}}\nolimits\left(X _ {i}, X _ {j}\right)$ for $i, j=1,2, \ldots, m$ and $i \neq j$.

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1200-1211; manuscript p. 102.

---

### Theorem 4.21

**Depends on:** Definition 4.21, Definition 4.12

**Regime.** Any m by m covariance matrix of a random vector. No further condition stated.

**Delivers.** Symmetry and positive semidefiniteness of the covariance matrix.

**Statement.**
**Theorem 4.21** **Properties of the covariance matrix**. Any $m \times m$ covariance matrix $\Sigma$ satisfies:

1. Symmetric: $\Sigma=\Sigma^{\prime}$.
2. Positive semi-definite: For any $m \times 1 a \neq 0, a^{\prime} \Sigma a \geq 0$.

**Proof.**
Symmetry holds because $\mathop{\mathrm{cov}}\nolimits\left(X _ {i}, X _ {j}\right)=\mathop{\mathrm{cov}}\nolimits\left(X _ {j}, X _ {i}\right)$. For positive semi-definiteness,

$$
    \begin{aligned}
    a^{\prime} \Sigma a & =a^{\prime} 𝔼\left[(X-𝔼[X])(X-𝔼[X])^{\prime}\right] a \cr
    & =𝔼\left[a^{\prime}(X-𝔼[X])(X-𝔼[X])^{\prime} a\right] \cr
    & =𝔼\left[\left(a^{\prime}(X-𝔼[X])\right)^{2}\right] \cr
    & =𝔼\left[Z^{2}\right]
    \end{aligned}
$$

where $Z=a^{\prime}(X-𝔼[X])$. Since $Z^{2} \geq 0, 𝔼\left[Z^{2}\right] \geq 0$ and $a^{\prime} \Sigma a \geq 0$.

**Note (addendum).** Mathematical completion (finite second moment, PSD nullspace characterization, and Schur-complement link to linear projection): Assumes $𝔼[\Vert X\Vert^{2}] \lt \infty$ so $\Sigma = \mathop{\mathrm{var}}\nolimits[X] \in ℝ^{m \times m}$ is finite (`Matrix.PosSemidef` in `Mathlib`; Horn and Johnson (2012, Example 7.0.2), Magnus and Neudecker (2019, Theorem 12.1), `Definition (A.11 positive semi-definite matrix)`). Pulling $a^{\prime}$ and $a$ inside the expectation in the second line uses finite-sum linearity $a^{\prime}𝔼[M]a = \sum _ {i=1}^{m}\sum _ {j=1}^{m} a _ {i}a _ {j}𝔼[M _ {ij}] = 𝔼[a^{\prime}Ma]$ for $M = (X - 𝔼[X])(X - 𝔼[X])^{\prime}$, showing $a^{\prime}\Sigma a = \mathop{\mathrm{var}}\nolimits[a^{\prime}X] \ge 0$ (including at $a = 0$). Moreover, by Horn and Johnson (2012, Observation 7.1.6), for $a \in ℝ^{m}$, $\Sigma a = 0 \iff a^{\prime}\Sigma a = 𝔼[(a^{\prime}(X - 𝔼[X]))^{2}] = 0 \iff a^{\prime}X = a^{\prime}𝔼[X]$ $ℙ$-almost surely (`Result (2.16 variance and degeneracy)`); hence $\Sigma$ is singular ($\det\Sigma = 0$) if and only if $X$ lies $ℙ$-almost surely in a proper affine hyperplane $\lbrace x \in ℝ^{m} : a^{\prime}x = c\rbrace$ for some $a \ne 0$, and $\Sigma$ is strictly positive definite ($\Sigma \succ 𝟎$, `Matrix.PosDef` in `Mathlib`) if and only if no non-zero linear combination $a^{\prime}X$ is $ℙ$-almost surely constant. In companion econometric regression (`hansen_2022_econometrics :: Assumption 2.1` and `hansen_2022_econometrics :: Theorem 2.10`), for the intercept-augmented regressor $\tilde{X} := (X^{\prime}, 1)^{\prime} \in ℝ^{m+1}$, $\Sigma = 𝔼[XX^{\prime}] - 𝔼[X]𝔼[X]^{\prime}$ is the Schur complement of $[1] \succ 0$ in $𝔼[\tilde{X}\tilde{X}^{\prime}] = \bigl[\substack{𝔼[XX^{\prime}]\cr 𝔼[X]^{\prime}}\mkern4mu \substack{𝔼[X]\cr 1}\bigr]$, so Horn and Johnson (2012, Theorem 7.7.7) proves $𝔼[\tilde{X}\tilde{X}^{\prime}] \succ 𝟎 \iff \mathop{\mathrm{var}}\nolimits[X] \succ 𝟎$.

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1213-1216; proof lines 1218-1229; manuscript p. 102.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L81-L105)

---

### Theorem 4.22

**Depends on:** Definition 4.20, Definition 4.21

**Regime.** Random m-vector with mean and covariance matrix and a q by m matrix A.

**Delivers.** Mean and covariance matrix of a linear transformation.

**Statement.**
**Theorem 4.22** If $X \in ℝ^{m}$ with $m \times 1$ expectation $\mu$ and $m \times m$ covariance matrix $\Sigma$, and $𝑨$ is $q \times m$, then $𝑨 X$ is a random vector with mean $𝑨 \mu$ and covariance matrix $𝑨 \Sigma 𝑨^{\prime}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 4.22): Assume $𝔼[\Vert X\Vert^{2}] \lt \infty$ (`Definition 4.21`) and $𝑨 \in ℝ^{q \times m}$ is deterministic (Davidson (1994, Theorem 9.18); Magnus and Neudecker (2019, Theorem 12.2)). Because $x \mapsto 𝑨x$ is continuous (hence Borel-measurable) from $ℝ^{m}$ to $ℝ^{q}$, $Y := 𝑨X$ is a random $q$-vector (`Definition 4.16`), and by `Theorem 4.19` each coordinate $Y _ {r} = \sum _ {j=1}^{m} A _ {rj}X _ {j}$ satisfies $Y _ {r}^{2} \le (\sum _ {j=1}^{m} A _ {rj}^{2})\Vert X\Vert^{2}$, giving $𝔼[\Vert Y\Vert^{2}] \le (\sum _ {r=1}^{q}\sum _ {j=1}^{m} A _ {rj}^{2})𝔼[\Vert X\Vert^{2}] \lt \infty$. By finite-sum linearity (`Theorem 2.5`), $(𝔼[𝑨X]) _ {r} = 𝔼[\sum _ {j=1}^{m} A _ {rj}X _ {j}] = \sum _ {j=1}^{m} A _ {rj}\mu _ {j} = (𝑨\mu) _ {r}$ for $r = 1, \ldots, q$, so $𝔼[𝑨X] = 𝑨\mu$ (which holds under $𝔼\Vert X\Vert \lt \infty$ alone). Then $𝑨X - 𝔼[𝑨X] = 𝑨(X - \mu)$; setting $M := (X - \mu)(X - \mu)^{\prime} \in L^{1}(\Omega; ℝ^{m \times m})$, entry $(r, s)$ of $𝑨M𝑨^{\prime}$ is $\sum _ {j=1}^{m}\sum _ {k=1}^{m} A _ {rj}M _ {jk}A _ {sk}$, so entrywise linearity gives $(\mathop{\mathrm{var}}\nolimits[𝑨X]) _ {rs} = \sum _ {j=1}^{m}\sum _ {k=1}^{m} A _ {rj}\Sigma _ {jk}A _ {sk} = (𝑨\Sigma 𝑨^{\prime}) _ {rs}$, i.e., $\mathop{\mathrm{var}}\nolimits[𝑨X] = 𝑨\Sigma 𝑨^{\prime}$ (more generally, for deterministic $b \in ℝ^{q}$, $𝔼[b + 𝑨X] = b + 𝑨\mu$ and $\mathop{\mathrm{var}}\nolimits[b + 𝑨X] = 𝑨\Sigma 𝑨^{\prime}$, with $𝑨\Sigma 𝑨^{\prime} \succ 𝟎$ whenever $\Sigma \succ 𝟎$ and $\mathop{\mathrm{rank}}\nolimits(𝑨) = q \le m$ by Horn and Johnson (2012, Theorem 7.7.2); cf. `hansen_2022_econometrics :: Theorem 2.11` for stochastic $𝑨$).

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1231-1231; manuscript p. 103.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L107-L136). Also: [`theorem_4_22_mean`](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L138-L145)

---

### Theorem 4.23

**Depends on:** Definition (4.18 Euclidean norm), Definition 4.16, Theorem 4.18

**Regime.** Any random vector of finite dimension m.

**Delivers.** Equivalence of integrability of the Euclidean norm and integrability of every component.

**Statement.**
**Theorem 4.23** For $X \in ℝ^{m}, 𝔼\Vert X\Vert\lt\infty$ if and only if $𝔼\left\vert X _ {j}\right\vert\lt\infty$ for $j=1, \ldots, m$.

**Proof.**
: Assume $𝔼\left\vert X _ {j}\right\vert \leq C\lt\infty$ for $j=1, \ldots, m$. Applying the triangle inequality (Theorem 4.18)

$$
    𝔼\Vert X\Vert \leq \sum _ {j=1}^{m} 𝔼\left\vert X _ {j}\right\vert \leq m C\lt\infty .
$$

For the reverse inequality, the Euclidean norm of a vector is larger than the length of any individual component, so for any $j,\left\vert X _ {j}\right\vert \leq\Vert X\Vert$. Thus, if $𝔼\Vert X\Vert\lt\infty$, then $𝔼\left\vert X _ {j}\right\vert\lt\infty$ for $j=1, \ldots, m$.

**Note (addendum).** Mathematical completion: For $m \ge 1$, finiteness of $𝔼\vert X _ {j}\vert$ for each $j \in \lbrace1, \ldots, m\rbrace$ allows setting $C := \max _ {1 \le j \le m}𝔼\vert X _ {j}\vert \lt \infty$, and both directions apply monotonicity of expectation on nonnegative random variables (from $\Vert X\Vert \le \sum _ {j=1}^{m}\vert X _ {j}\vert$ in `Theorem 4.18` and $\vert X _ {j}\vert = \sqrt{X _ {j}^{2}} \le \Vert X\Vert$) together with finite-sum linearity (`Theorem 2.5`), matching Bochner integrability `MeasureTheory.integrable_piLp_iff` in `Mathlib` and `hansen_2022_econometrics :: Assumption 2.1`. More generally, for every $p \in (0, \infty)$, $𝔼[\Vert X\Vert^{p}] \lt \infty$ holds if and only if $𝔼[\vert X _ {j}\vert^{p}] \lt \infty$ for all $j = 1, \ldots, m$, via $\max _ {1 \le j \le m}\vert X _ {j}\vert^{p} \le \Vert X\Vert^{p} \le m^{\max(0, p/2 - 1)}\sum _ {j=1}^{m}\vert X _ {j}\vert^{p}$ (`Theorem 2.14` and `Theorem 2.15`).

**Note.** Section 4.20 Multivariate Random Vectors. Source passage: Ch_04/Ch_04.md, lines 1233-1233; proof lines 1235-1241; manuscript p. 103.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L147-L153)

---

### Definition 4.22

**Depends on:** Definition 4.16

**Statement.**
**Definition 4.22** The **joint distribution** function of $(X, Y) \in ℝ^{m _ {X}} \times ℝ^{m _ {Y}}$ is

$$
    F(x, y)=ℙ[X \leq x, Y \leq y] .
$$

The **joint density** function of $(X, Y) \in ℝ^{m _ {X}} \times ℝ^{m _ {Y}}$ is

$$
    f(x, y)=\frac{\partial^{m _ {x}+m _ {y}}}{\partial x _ {1} \cdots \partial y _ {m _ {y}}} F(x, y) .
$$

The **marginal density** functions of $X$ and $Y$ are

$$
    \begin{aligned}
    f _ {X}(x) & =\int f(x, y) d y \cr
    f _ {Y}(y) & =\int f(x, y) d x .
    \end{aligned}
$$

The **conditional densities** of $Y$ given $X=x$ and $X$ given $Y=y$ are

$$
    \begin{aligned}
    & f _ {Y \mid X}(y \mid x)=\frac{f(x, y)}{f _ {X}(x)} \cr
    & f _ {X \mid Y}(x \mid y)=\frac{f(x, y)}{f _ {Y}(y)} .
    \end{aligned}
$$

The **conditional expectation** of $Y$ given $X=x$ is

$$
    𝔼[Y \mid X=x]=\int y f _ {Y \mid X}(y \mid x) d y .
$$

The random vectors $Y$ and $X$ are **independent** if their joint density factors as

$$
    f(x, y)=f _ {X}(x) f _ {Y}(y) .
$$

The continuous random variables $\left(X _ {1}, \ldots, X _ {m}\right)$ are **mutually independent** if their joint density factors into the products of marginal densities, thus

$$
    f\left(x _ {1}, \ldots, x _ {m}\right)=f _ {1}\left(x _ {1}\right) \cdots f _ {m}\left(x _ {m}\right) .
$$

**Note (printed slip).** The differentiation formula uses lower-case x and y as dimension subscripts, while the setup denotes the dimensions by m_X and m_Y.

**Note (addendum).** Mathematical completion: Complementing the dimension-subscript slip ($m _ {X}, m _ {Y} \ge 1$), the density formulas assume $(X, Y)$ is absolutely continuous with respect to Lebesgue measure $\lambda _ {m _ {X} + m _ {Y}}$ with joint density $f \in L^{1}(ℝ^{m _ {X} + m _ {Y}})$, $f \ge 0$ (cf. `hansen_2022_econometrics :: Definition (2.6 conditional density)`): by Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)), $f _ {X}(x) = \int _ {ℝ^{m _ {Y}}} f(x, y)\thinspace dy$ and $f _ {Y}(y) = \int _ {ℝ^{m _ {X}}} f(x, y)\thinspace dx$ are finite $\lambda _ {m _ {X}}$-a.e. and $\lambda _ {m _ {Y}}$-a.e.; $f _ {Y \mid X}(y \mid x) = f(x, y)/f _ {X}(x)$ is defined on $\lbrace x \in ℝ^{m _ {X}} : 0 \lt f _ {X}(x) \lt \infty\rbrace$ (which carries $ℙ _ {X}$-probability ${1}$), and $f _ {X \mid Y}(x \mid y)$ on $\lbrace y \in ℝ^{m _ {Y}} : 0 \lt f _ {Y}(y) \lt \infty\rbrace$; and the vector integral $𝔼[Y \mid X = x] = \int _ {ℝ^{m _ {Y}}} y f _ {Y \mid X}(y \mid x)\thinspace dy \in ℝ^{m _ {Y}}$ is evaluated componentwise and is finite for $ℙ _ {X}$-a.e. $x$ whenever $𝔼\Vert Y\Vert \lt \infty$ (`Theorem 4.23`). For general (not necessarily continuous) random vectors, $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$ (`ProbabilityTheory.IndepFun` in `Mathlib`; Davidson (1994, Theorem 10.21)) is defined by $F(x, y) = F _ {X}(x)F _ {Y}(y)$ for all $(x, y) \in ℝ^{m _ {X}} \times ℝ^{m _ {Y}}$ (equivalently $\varphi _ {X, Y}(s, t) = \varphi _ {X}(s)\varphi _ {Y}(t)$ for all $(s, t) \in ℝ^{m _ {X}} \times ℝ^{m _ {Y}}$, or $f(x, y) = f _ {X}(x)f _ {Y}(y)$ $\lambda _ {m _ {X} + m _ {Y}}$-a.e. when a joint density exists), and $(X _ {1}, \ldots, X _ {m})$ are mutually independent (`ProbabilityTheory.iIndepFun` in `Mathlib`; Bass (2024, Proposition 21.45)) iff $F(x _ {1}, \ldots, x _ {m}) = \prod _ {j=1}^{m} F _ {j}(x _ {j})$ for all $x \in ℝ^{m}$ (equivalently $\varphi _ {X}(t) = \prod _ {j=1}^{m}\varphi _ {X _ {j}}(t _ {j})$ for all $t \in ℝ^{m}$, or $f(x _ {1}, \ldots, x _ {m}) = \prod _ {j=1}^{m} f _ {j}(x _ {j})$ $\lambda _ {m}$-a.e. when a joint density exists; note for $m \ge 3$ that pairwise independence does *not* imply mutual independence, e.g., independent Rademacher ${\pm 1}$ variables $X _ {1}, X _ {2}$ with $X _ {3} := X _ {1}X _ {2}$).

**Note.** Section 4.21 takes X and Y to be continuous random vectors of dimensions m_X and m_Y. The definition collects their joint law, densities, conditional expectation and independence. Section 4.21 Pairs of Multivariate Vectors. Source passage: Ch_04/Ch_04.md, lines 1247-1293; manuscript p. 103.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 4.24

**Depends on:** Definition 4.19

**Regime.** Continuous random vector with density, one-to-one transformation and differentiable inverse, no moment condition.

**Delivers.** Density of the transformed vector from the absolute Jacobian determinant.

**Statement.**
**Theorem 4.24** Suppose $X$ has PDF $f _ {X}(x), g(x)$ is one-to-one, and $h(y)=g^{-1}(y)$ is differentiable. Then $Y=g(X)$ has density

$$
    f _ {Y}(y)=f _ {X}(h(y)) J(y)
$$

where

$$
    J(y)=\left\vert\mathop{\mathrm{det}}\nolimits\left(\frac{\partial}{\partial y^{\prime}} h(y)\right)\right\vert
$$

is the Jacobian of the transformation.

**Proof.** Not proved in source.

**Note (addendum).** The section introduces a map from m dimensions to q dimensions, while the displayed determinant requires m = q. A one-to-one embedding into a higher-dimensional space can give a transformed law supported on a lower-dimensional set, with no density in the larger space.

**Note (addendum).** Mathematical completion (exact $C^{1}$-diffeomorphism hypotheses and omitted proof): Complementing the dimension requirement $q = m$ (multivariate generalization of `Theorem 2.4`), let $X \in ℝ^{m}$ have Lebesgue density $f _ {X} \in L^{1}(ℝ^{m})$, let $U, V \subseteq ℝ^{m}$ be open subsets such that $ℙ[X \in U] = \int _ {U} f _ {X}(x)\thinspace dx = 1$, and assume $g : U \to V$ is a $C^{1}$-diffeomorphism—equivalently, by the Inverse Function Theorem (Rudin (1976, Theorem 9.24); Magnus and Neudecker (2019, Theorem 7.15) applied to $f(x; y) := g(x) - y$), $g : U \to V$ is bijective, $g \in C^{1}(U)$, and $\det\left(\frac{\partial}{\partial x^{\prime}}g(x)\right) \ne 0$ for all $x \in U$, which guarantees $h := g^{-1} \in C^{1}(V)$ with $\frac{\partial}{\partial y^{\prime}}h(y) = \left(\frac{\partial}{\partial x^{\prime}}g(h(y))\right)^{-1}$ and $J(y) = \left\vert\det\left(\frac{\partial}{\partial y^{\prime}}h(y)\right)\right\vert = \left\vert\det\left(\frac{\partial}{\partial x^{\prime}}g(h(y))\right)\right\vert^{-1} \gt 0$ on $V$. Then $Y = g(X)$ has density $f _ {Y}(y) = f _ {X}(h(y))J(y)\mathbb{1} _ {V}(y)$ on $ℝ^{m}$ (vanishing outside $V$; if $g$ is a $C^{1}$-diffeomorphism only after excising a closed $\lambda _ {m}$-null set $N$, replace $U$ by $U \setminus N$ since $ℙ[X \in N] = 0$). *Self-contained proof*: For every Borel set $B \in ℬ(ℝ^{m})$, $ℙ[X \notin U] = 0$ and bijectivity of $g : U \to V$ give $ℙ[Y \in B] = ℙ[X \in U,\thinspace g(X) \in B] = ℙ[X \in h(B \cap V)] = \int _ {h(B \cap V)} f _ {X}(x)\thinspace dx$; applying the multivariate Lebesgue change-of-variables theorem (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` in `Mathlib`; Rudin (1987, Theorem 7.26), Davidson (1994, Theorem 8.18)) to the $C^{1}$-diffeomorphism $h : V \to U$ on the Borel set $B \cap V$ yields $\int _ {h(B \cap V)} f _ {X}(x)\thinspace dx = \int _ {B \cap V} f _ {X}(h(y))\left\vert\det\left(\frac{\partial}{\partial y^{\prime}}h(y)\right)\right\vert dy = \int _ {B} f _ {X}(h(y))J(y)\mathbb{1} _ {V}(y)\thinspace dy$, establishing $f _ {Y}$ (more generally, if $U = \bigsqcup _ {k} U _ {k} \cup N$ with $\lambda _ {m}(N) = 0$ and $g\vert _ {U _ {k}} : U _ {k} \to V _ {k}$ a $C^{1}$-diffeomorphism with inverse $h _ {k}$, countable additivity yields $f _ {Y}(y) = \sum _ {k} f _ {X}(h _ {k}(y))\left\vert\det\left(\frac{\partial}{\partial y^{\prime}}h _ {k}(y)\right)\right\vert\mathbb{1} _ {V _ {k}}(y){}$).

**Note.** The derivative matrix is written out immediately after the statement in Section 4.22. Section 4.22 Multivariate Transformations. Source passage: Ch_04/Ch_04.md, lines 1299-1311; manuscript p. 104.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219) (3) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X) (4) Rudin, Walter (1987): *Real and Complex Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054234-1](https://openlibrary.org/isbn/0070542341)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L202-L246). Also: [`theorem_4_24`](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L157-L200)

---

### Theorem 4.25

**Depends on:** Theorem 4.24, Theorem 4.2, Definition 4.5

**Regime.** Independent random variables with densities, no moment condition.

**Delivers.** Density of the sum as the convolution of the two densities.

**Statement.**
**Theorem 4.25 Convolution Theorem**. If $X$ and $Y$ are independent random variables with densities $f _ {X}(x)$ and $f _ {Y}(y)$ then the density of $Z=X+Y$ is

$$
    f _ {Z}(z)=\int _ {-\infty}^{\infty} f _ {X}(s) f _ {Y}(z-s) d s=\int _ {-\infty}^{\infty} f _ {X}(z-s) f _ {Y}(s) d s .
$$

**Proof.**
Define the transformation ( $X, Y$ ) to ( $W, Z$ ) where $Z=X+Y$ and $W=X$. The Jacobian is 1. The joint density of $(W, Z)$ is $f _ {X}(w) f _ {Y}(z-w)$. The marginal density of $Z$ is obtained by integrating out $W$, which is the first stated result. The second can be obtained by transformation of variables.

**Note (addendum).** Mathematical completion: Independence gives $ℙ _ {X, Y} = ℙ _ {X} \otimes ℙ _ {Y}$ (`Definition 4.11`), and the product of the laws $f _ {X}(x)\thinspace dx$ and $f _ {Y}(y)\thinspace dy$ has density $f _ {X}(x)f _ {Y}(y)$ (`MeasureTheory.prod_withDensity` in `Mathlib`), so $(X, Y)$ has joint density $f _ {X, Y}(x, y) = f _ {X}(x)f _ {Y}(y)$ on $ℝ^{2}$; the linear bijection $g(x, y) = (x, x + y)$ is a global $C^{\infty}$-diffeomorphism of $ℝ^{2}$ onto $ℝ^{2}$ with inverse $h(w, z) = (w, z - w)$ satisfying $\det(\frac{\partial h}{\partial(w, z)^{\prime}}) = 1 \cdot 1 - 0 \cdot (-1) = 1$, so `Theorem 4.24` yields $f _ {W, Z}(w, z) = f _ {X}(w)f _ {Y}(z - w)$. Because $(s, z) \mapsto f _ {X}(s)f _ {Y}(z - s) \ge 0$ is jointly Borel-measurable, Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3), Bass (2024, Proposition 15.7)) guarantees that $f _ {Z}(z) = \int _ {-\infty}^{\infty} f _ {X}(s)f _ {Y}(z - s)\thinspace ds$ is Borel-measurable with $\int _ {-\infty}^{\infty} f _ {Z}(z)\thinspace dz = 1$, and hence finite for Lebesgue-almost every $z \in ℝ$ (note that for unbounded $L^{1}$ densities $f _ {Z}(z)$ can equal $+\infty$ on a $\lambda _ {1}$-null set—e.g., $f _ {X}(x) = \frac{1}{2\sqrt{x}}\mathbb{1} _ {(0, 1)}(x)$ and $f _ {Y}(y) = \frac{1}{2\sqrt{-y}}\mathbb{1} _ {(-1, 0)}(y)$ give $f _ {Z}(0) = \int _ {0}^{1}\frac{ds}{4s} = +\infty$—where setting $f _ {Z}(z) := 0$ yields a real-valued density everywhere). Finally, the affine change of variables $u = z - s$ ($d s = -d u$, swapping $\pm\infty$) gives $\int _ {-\infty}^{\infty} f _ {X}(s)f _ {Y}(z - s)\thinspace ds = \int _ {-\infty}^{\infty} f _ {X}(z - u)f _ {Y}(u)\thinspace du$.

**Note.** Section 4.23 Convolutions. Source passage: Ch_04/Ch_04.md, lines 1351-1355; proof lines 1357-1357; manuscript p. 104.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L248-L258)

---

### Definition (4.23 convolution)

**Depends on:** Definition 4.5

**Statement.**
The representation $\int _ {-\infty}^{\infty} f _ {X}(s) f _ {Y}(z-s) d s$ is known as the **convolution** of $f _ {X}$ and $f _ {Y}$.

**Note (addendum).** Mathematical completion: In analysis and `Mathlib` (`MeasureTheory.convolution`), Young's convolution inequality (Bass (2024, Proposition 15.7)) guarantees for any $f _ {X}, f _ {Y} \in L^{1}(ℝ)$ that $(f _ {X} \ast f _ {Y})(z) := \int _ {-\infty}^{\infty} f _ {X}(s)f _ {Y}(z - s)\thinspace ds$ converges absolutely for $\lambda _ {1}$-a.e. $z \in ℝ$ with $\Vert f _ {X} \ast f _ {Y}\Vert _ {L^{1}} \le \Vert f _ {X}\Vert _ {L^{1}}\Vert f _ {Y}\Vert _ {L^{1}}$, commutativity, associativity, and Fourier/characteristic-function multiplication $\widehat{f _ {X} \ast f _ {Y}}(t) = \widehat{f _ {X}}(t)\widehat{f _ {Y}}(t)$ (Bass (2024, Proposition 16.4), Bass (2024, Proposition 21.38)); for arbitrary independent random variables $X {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} Y$ (even when neither has a density), the CDF of $Z = X + Y$ is given by the Lebesgue–Stieltjes convolution $F _ {Z}(z) = \int _ {-\infty}^{\infty} F _ {X}(z - y)\thinspace dF _ {Y}(y) = \int _ {-\infty}^{\infty} F _ {Y}(z - x)\thinspace dF _ {X}(x)$ (Davidson (1994, Theorem 11.1)).

**Note.** Section 4.23 Convolutions. Source passage: Ch_04/Ch_04.md, lines 1359-1359; manuscript p. 105.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Definition (4.24 hierarchical distribution)

**Depends on:** Definition 4.5, Definition 4.9

**Statement.**
Often a useful way to build a probability structure for an economic model is to use a hierarchy. Each stage of the hierarchy is a random variable with a distribution whose parameters are treated as random variables. This can result in a compelling economic structure. The resulting probability distribution can in certain cases equal a known distribution, or can lead to a new distribution.

In general a two-layer hierarchical model takes the form

$$
    \begin{aligned}
    & X \mid Y \sim f(x \mid y) \cr
    & Y \sim g(y) .
    \end{aligned}
$$

The joint density of $X$ and $Y$ equals $f(x, y)=f(x \mid y) g(y)$. The marginal density of $X$ is

$$
    f(x)=\int f(x, y) d y=\int f(x \mid y) g(y) d y .
$$

More complicated structures can be built. A three-layer hierarchical model takes the form

$$
    \begin{aligned}
    & X \mid Y, Z \sim f(x \mid y, z) \cr
    & Y \mid Z \sim g(y \mid z) \cr
    & Z \sim h(z) .
    \end{aligned}
$$

The marginal density of $X$ is

$$
    f(x)=\iint f(x \mid y, z) g(y \mid z) h(z) d z d y .
$$

**Note (addendum).** Mathematical completion: Well-posedness of a continuous two-layer hierarchy requires $(x, y) \mapsto f(x \mid y) \ge 0$ to be jointly Borel-measurable with $\int f(x \mid y)\thinspace dx = 1$ for $g$-almost every $y$, and $g(y) \ge 0$ Borel-measurable with $\int g(y)\thinspace dy = 1$; Tonelli's theorem (`Theorem A.23`; Bass (2024, Theorem 11.3)) then ensures $f(x, y) = f(x \mid y)g(y) \ge 0$ integrates to $\int\left(\int f(x \mid y)\thinspace dx\right)g(y)\thinspace dy = 1$ and $f(x) = \int f(x \mid y)g(y)\thinspace dy$ is a valid marginal density (and analogously for three layers via iterated Tonelli). More generally—unifying discrete-discrete, discrete-continuous, and continuous-discrete hierarchies in the examples below (`ProbabilityTheory.Kernel.comp` in `Mathlib`; Kallenberg (2021, Section 3.1))—if $Y \sim \mu$ on $(𝒴, ℬ(𝒴))$ and $\kappa : 𝒴 \times ℬ(𝒳) \to [0, 1]$ is a Markov kernel (measurable in $y$ for each $A \in ℬ(𝒳)$ and a probability measure in $A$ for each $y \in 𝒴$), then $ℙ[(X, Y) \in C] = \int _ {𝒴}\int _ {𝒳} \mathbb{1} _ {C}(x, y)\thinspace\kappa(y, dx)\thinspace\mu(dy)$ defines a unique joint probability law on $ℬ(𝒳) \otimes ℬ(𝒴)$ with marginal $ℙ[X \in A] = \int _ {𝒴} \kappa(y, A)\thinspace\mu(dy)$ (cf. `hansen_2022_econometrics :: Theorem 2.11` for hierarchical random coefficients).

**Note.** Section 4.24 Hierarchical Distributions. Source passage: Ch_04/Ch_04.md, lines 1395-1395, 1399-1428; manuscript p. 105-106.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Kallenberg, Olav (2021): *Foundations of Modern Probability*, Third Edition, Springer. · [DOI 10.1007/978-3-030-61871-1](https://doi.org/10.1007/978-3-030-61871-1)

---

### Theorem 4.26

**Depends on:** none

**Regime.** Joint distribution of Y and X with finite absolute first moment of Y.

**Delivers.** Existence and almost-everywhere uniqueness of the conditional expectation.

**Statement.**
**Theorem 4.26 Existence of the Conditional Expectation**. Let $(Y, X)$ have a joint distribution. If $𝔼\vert Y\vert\lt$ $\infty$ then there exists a function $m(x)$ such that for all sets $A$ for which $ℙ[X \in A]$ is defined,

$$
    𝔼[\mathbb{1}\lbrace X \in A\rbrace Y]=𝔼[\mathbb{1}\lbrace X \in A\rbrace m(X)] . \qquad (4.8)
$$

The function $m(x)$ is almost everywhere unique, in the sense that if $h(X)$ satisfies (4.8), then there is a set $S$ such that $ℙ[S]=1$, and $m(x)=h(x)$ for $x \in S$. The functions $m(x)=𝔼[Y \mid X=x]$ and $m(X)=𝔼[Y \mid X]$ are called the **conditional expectation**.

**Proof.** Not proved in source. The book says: "For a proof see Ash (1972) Theorem 6.3.3."

**Note (addendum).** Mathematical completion (measurability precision and self-contained Radon–Nikodym proof): First, make all domains explicit for Lean 4 / `Mathlib` (`MeasureTheory.condExp` + Doob–Dynkin measurable factorization `MeasureTheory.StronglyMeasurable.exists_eq_measurable_comp`; Bass (2024, Theorem 13.4), Bass (2024, Proposition 21.22), Davidson (1994, Theorem 10.5), Ash (1972, Theorem 6.3.3), Kallenberg (2021, Lemma 1.14), `hansen_2022_econometrics :: Theorem 2.13`): for measurable $X : (\Omega, ℱ, ℙ) \to (ℝ^{m _ {X}}, ℬ(ℝ^{m _ {X}}))$ and $Y : (\Omega, ℱ, ℙ) \to (ℝ, ℬ(ℝ))$ with $𝔼\vert Y\vert \lt \infty$ (necessary because $A = ℝ^{m _ {X}}$ in (4.8) requires $𝔼[Y]$ to exist), equation (4.8) ranges over all Borel sets $A \in ℬ(ℝ^{m _ {X}})$, $m : ℝ^{m _ {X}} \to ℝ$ (and any competing $h : ℝ^{m _ {X}} \to ℝ$) is required to be $ℬ(ℝ^{m _ {X}})$-measurable with $m(X) \in L^{1}(ℙ)$, and in the uniqueness clause $S \in ℬ(ℝ^{m _ {X}})$ is a Borel subset of $ℝ^{m _ {X}}$ satisfying $ℙ[X \in S] = ℙ _ {X}(S) = 1$ (the printed $ℙ[S] = 1$ abbreviates $ℙ _ {X}(S) = 1$, equivalently $ℙ[m(X) = h(X)] = 1$). *Self-contained proof*: Decompose $Y = Y^{+} - Y^{-}$ with $Y^{\pm} := \max(\pm Y, 0) \ge 0$ and $𝔼[Y^{+}] + 𝔼[Y^{-}] = 𝔼\vert Y\vert \lt \infty$. On $(ℝ^{m _ {X}}, ℬ(ℝ^{m _ {X}}))$, define the pushforward probability measure $ℙ _ {X}(A) := ℙ[X \in A]$ and set functions $\nu^{\pm}(A) := 𝔼[\mathbb{1}\lbrace X \in A\rbrace Y^{\pm}] \in [0, 𝔼[Y^{\pm}]]$; for any countable disjoint sequence $\lbrace A _ {n}\rbrace _ {n=1}^{\infty} \subset ℬ(ℝ^{m _ {X}})$, $\sum _ {n=1}^{N} \mathbb{1}\lbrace X \in A _ {n}\rbrace Y^{\pm} \uparrow \mathbb{1}\lbrace X \in \bigsqcup _ {n=1}^{\infty} A _ {n}\rbrace Y^{\pm}$, so the Monotone Convergence Theorem (`Theorem A.25`; Bass (2024, Theorem 7.1)) establishes countable additivity, making $\nu^{+}$ and $\nu^{-}$ finite nonnegative Borel measures. Whenever $ℙ _ {X}(A) = 0$, $\mathbb{1}\lbrace X \in A\rbrace = 0$ $ℙ$-a.s. and hence $\nu^{\pm}(A) = 0$, proving absolute continuity $\nu^{+} \ll ℙ _ {X}$ and $\nu^{-} \ll ℙ _ {X}$ (Bass (2024, Definition 13.1)). By the Radon–Nikodym theorem (Bass (2024, Theorem 13.4); Ash (1972, Theorem 2.2.2)), there exist nonnegative $ℬ(ℝ^{m _ {X}})$-measurable functions $m^{+}, m^{-} \in L^{1}(ℝ^{m _ {X}}, ℬ(ℝ^{m _ {X}}), ℙ _ {X})$ (real-valued everywhere after setting $m^{\pm} := 0$ on the $ℙ _ {X}$-null set $\lbrace m^{+} = \infty\rbrace \cup \lbrace m^{-} = \infty\rbrace$) such that $\nu^{\pm}(A) = \int _ {A} m^{\pm}(x)\thinspace dℙ _ {X}(x) = 𝔼[\mathbb{1}\lbrace X \in A\rbrace m^{\pm}(X)]$ for all $A \in ℬ(ℝ^{m _ {X}})$ (the second equality by Bass (2024, Proposition 21.3)). Then $m(x) := m^{+}(x) - m^{-}(x)$ is $ℬ(ℝ^{m _ {X}})$-measurable with $𝔼\vert m(X)\vert \le 𝔼\vert Y\vert \lt \infty$ and satisfies $𝔼[\mathbb{1}\lbrace X \in A\rbrace Y] = \nu^{+}(A) - \nu^{-}(A) = 𝔼[\mathbb{1}\lbrace X \in A\rbrace m(X)]$ for all $A \in ℬ(ℝ^{m _ {X}})$. If another Borel function $h$ with $𝔼\vert h(X)\vert \lt \infty$ satisfies (4.8), taking $A _ {+} := \lbrace x \in ℝ^{m _ {X}} : m(x) \gt h(x)\rbrace \in ℬ(ℝ^{m _ {X}})$ gives $\int _ {A _ {+}} (m - h)\thinspace dℙ _ {X} = 0$ with $m - h \gt 0$ on $A _ {+}$, forcing $ℙ _ {X}(A _ {+}) = 0$ (Bass (2024, Proposition 8.1)); symmetrically $ℙ _ {X}(\lbrace m \lt h\rbrace) = 0$, so $S := \lbrace x \in ℝ^{m _ {X}} : m(x) = h(x)\rbrace \in ℬ(ℝ^{m _ {X}})$ satisfies $ℙ[X \in S] = ℙ _ {X}(S) = 1$.

**Note.** Section 4.25 Existence and Uniqueness of the Conditional Expectation. Source passage: Ch_04/Ch_04.md, lines 1527-1533; manuscript p. 108.

**Note (references).** (1) Ash, Robert B. (1972): *Real Analysis and Probability*, Academic Press. · [DOI 10.1016/C2013-0-06164-6](https://doi.org/10.1016/C2013-0-06164-6) (2) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (5) Kallenberg, Olav (2021): *Foundations of Modern Probability*, Third Edition, Springer. · [DOI 10.1007/978-3-030-61871-1](https://doi.org/10.1007/978-3-030-61871-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L260-L304)

---

### Definition 4.23

**Depends on:** none

**Statement.**
**Definition 4.23** A parameter $\theta \in ℝ^{k}$ is **identified** on $ℱ$ if for all $F \in ℱ$ there is a unique value of $\theta$.

**Note (addendum).** Mathematical completion: Formally, in a structural statistical model (`hansen_2022_econometrics :: Definition 2.10`, `hansen_2022_econometrics :: Definition (2.32 parametric identification)`, and `hansen_2022_econometrics :: Definition (2.32 nonparametric identification)`) with admissible structure space $𝒮$, parameter functional $\tau : 𝒮 \to \Theta$, and observation map $M : 𝒮 \to ℱ := M(𝒮)$ (where $F = M(s) \in ℱ$ is the probability distribution of the *observable* variables generated by structure $s \in 𝒮$, such as the censored CDF $F^{\ast}$ in `Example (4.26 identification under censoring)`), $\theta = \tau(s)$ is point-identified on $𝒮$ if and only if $M(s _ {1}) = M(s _ {2}) \implies \tau(s _ {1}) = \tau(s _ {2})$ for all $s _ {1}, s _ {2} \in 𝒮$—equivalently, if and only if there exists a well-defined single-valued functional $g : ℱ \to \Theta$ such that $\tau(s) = g(M(s))$ for all $s \in 𝒮$. Although stated here for $\Theta = ℝ^{k}$, the section immediately applies the same definition to extended-real parameters $\Theta = [-\infty, +\infty]$ (`Example (4.26 identification of the mean)`) and infinite-dimensional function spaces $\Theta = L^{1}(ℙ _ {X})$ (`Theorem 4.27`).

**Note.** The preceding paragraph takes F to be a probability law and script F a collection of such laws. Section 4.26 Identification. Source passage: Ch_04/Ch_04.md, lines 1545-1545; manuscript p. 108.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 4.27

**Depends on:** Theorem 4.26, Definition 4.23

**Regime.** Joint distribution of Y and X with finite absolute first moment of Y.

**Delivers.** Almost-everywhere identification of the conditional expectation.

**Statement.**
**Theorem 4.27 Identification of the Conditional Expectation**. Let $(Y, X)$ have a joint distribution. If $𝔼\vert Y\vert\lt\infty$ the conditional expectation $m(X)=𝔼[Y \mid X]$ is identified almost everywhere.

**Proof.**
Next, consider the conditional expectation. Theorem 4.26 demonstrates that $𝔼\vert Y\vert\lt\infty$ is a sufficient condition for identification.

**Note (addendum).** Mathematical completion: On $ℱ = \lbrace F _ {Y, X} \text{ on } ℝ \times ℝ^{m _ {X}} : \int \vert y\vert\thinspace dF _ {Y, X}(y, x) \lt \infty\rbrace$ (`hansen_2022_econometrics :: Theorem 2.14`), the joint CDF $F _ {Y, X}$ uniquely determines the joint Borel probability law $ℙ _ {Y, X}$ on $ℬ(ℝ \times ℝ^{m _ {X}})$, hence uniquely determines the marginal law $ℙ _ {X}$ and every integral $𝔼[\mathbb{1}\lbrace X \in A\rbrace Y] = \int _ {ℝ \times A} y\thinspace dℙ _ {Y, X}(y, x)$ for $A \in ℬ(ℝ^{m _ {X}})$; `Theorem 4.26` therefore uniquely identifies the equivalence class $[m] \in L^{1}(ℝ^{m _ {X}}, ℬ(ℝ^{m _ {X}}), ℙ _ {X})$ of $m(x) = 𝔼[Y \mid X = x]$ modulo $ℙ _ {X}$-null sets (and $m(X)$ modulo $ℙ$-null sets). At any single point $x _ {0}$ with $ℙ[X = x _ {0}] = 0$, however, the pointwise scalar $m(x _ {0}) \in ℝ$ is *not* identified without further restricting $ℱ$—for example, to laws with $x _ {0} \in \mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ admitting a version of $m$ continuous at $x _ {0}$ (if two versions $m _ {1}, m _ {2}$ are continuous at $x _ {0} \in \mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$ and $m _ {1}(x _ {0}) \ne m _ {2}(x _ {0})$, then $\vert m _ {1} - m _ {2}\vert \gt 0$ on an open ball $B(x _ {0}, \delta)$ of positive $ℙ _ {X}$-measure, contradicting $ℙ _ {X}(m _ {1} = m _ {2}) = 1$).

**Note.** The preceding paragraph invokes the existence and uniqueness result. Section 4.26 Identification. Source passage: Ch_04/Ch_04.md, lines 1553-1553; proof lines 1551-1551; manuscript p. 108.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L330-L389). Also: [`theorem_4_27_identified`](../../../lean/Hansen_PSE/Ch04/RandomVectorsAndCE.lean#L416-L433)

---

[Previous part](part_02.md) · End of [`ch04`](../ch04.md)
