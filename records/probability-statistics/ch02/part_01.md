[Probability and Statistics: records](../README.md) / [`ch02`](../ch02.md) / part 1 of 3

### Definition 2.1

**Depends on:** none

**Statement.**
**Definition 2.1** A **random variable** is a real-valued outcome; a function from the sample space $S$ to the real line $ℝ$.

**Note (addendum).** Mathematical completion: On a probability space $(S, ℬ, ℙ)$ (Definition 1.5, Definition 1.6), a function $X : S \to ℝ$ is a random variable only if it is $(ℬ, ℬ(ℝ))$-measurable (`Measurable X` in Mathlib; see Bass (2024, Definition 5.1) and Bass (2024, Proposition 5.11)), meaning $X^{-1}(B) = \lbrace\omega \in S : X(\omega) \in B\rbrace \in ℬ$ for every Borel set $B \in ℬ(ℝ)$ (Definition 1.7), so that pushforward event probabilities $ℙ _ {X}(B) := ℙ[X \in B]$ (`Measure.map X P` in Mathlib) are well-defined (for example, on $S = \lbrace0, 1\rbrace$ with the trivial sigma field $ℬ = \lbrace\varnothing, S\rbrace$, $X(\omega) = \omega$ is not a random variable because $\lbrace X \le 0\rbrace = \lbrace0\rbrace \notin ℬ$). By Bass (2024, Proposition 5.5), $X$ is Borel measurable if and only if $\lbrace X \le x\rbrace = X^{-1}((-\infty, x]) \in ℬ$ for every $x \in ℝ$: necessity is immediate since $(-\infty, x] \in ℬ(ℝ)$, and sufficiency holds because $𝒢 := \lbrace B \subset ℝ : X^{-1}(B) \in ℬ\rbrace$ is a sigma field (since preimages commute with complements and countable unions) containing all rays $(-\infty, x]$, hence all half-open intervals $(a, b] = (-\infty, b] \setminus (-\infty, a]$ and open intervals $(a, b) = \bigcup _ {n=1}^{\infty}(a, b - 1/n]$, whence $ℬ(ℝ) \subset 𝒢$.

**Note.** Section 2.2 Random Variables. Source passage: Ch_02/Ch_02.md, lines 15-15; manuscript p. 22.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

---

### Definition (2.2 random variables and realizations)

**Depends on:** Definition 2.1

**Statement.**
Notationally it is useful to distinguish between random variables and their realizations. In probability theory and statistics the convention is to use upper case $X$ to indicate a random variable and use lower case $x$ to indicate a realization or specific value. This may seem a bit abstract. Think of $X$ as the random object whose value is unknown and $x$ as a specific number or outcome.

**Note.** Section 2.2 Random Variables. Source passage: Ch_02/Ch_02.md, lines 26-26; manuscript p. 22.

---

### Definition 2.2

**Depends on:** none

**Statement.**
**Definition 2.2** The set $𝒳$ is **discrete** if it has a finite or countably infinite number of elements.

**Note (addendum).** Mathematical completion: Here 'discrete' means at most countable (`Set.Countable` in Mathlib, i.e., empty, finite, or countably infinite), rather than topologically discrete in the subspace topology of $ℝ$ (every point isolated). A countable subset of $ℝ$ such as $ℚ$ or $\lbrace1/k : k \in ℕ\rbrace$ satisfies Definition 2.2 even though its points have accumulation points in $ℝ$.

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 35-35; manuscript p. 23.

---

### Definition 2.3

**Depends on:** Definition 2.1, Definition 2.2

**Statement.**
**Definition 2.3** If there is a discrete set $𝒳$ such that $ℙ[X \in 𝒳]=1$ then $X$ is a **discrete random variable**. The smallest set $𝒳$ with this property is the **support** of $X$.

**Note (addendum).** Mathematical completion: Unlike uncountable distributions (where singletons have probability zero so no smallest set of probability ${1}$ exists), a discrete random variable $X$ genuinely admits a unique inclusion-minimal set $𝒳 _ {0}$ satisfying $ℙ[X \in 𝒳 _ {0}] = 1$, namely its set of atoms $𝒳 _ {0} = \lbrace x \in ℝ : ℙ[X = x] \gt 0\rbrace$ (see Bass (2024, Example 3.3) and Davidson (1994, Theorem 7.4)). Indeed, for any probability measure on $(ℝ, ℬ(ℝ))$, $𝒳 _ {0} = \bigcup _ {n=1}^{\infty}\lbrace x \in ℝ : ℙ[X = x] \ge 1/n\rbrace$ is automatically countable since each $\lbrace x : ℙ[X = x] \ge 1/n\rbrace$ has at most $n$ elements by finite additivity; if $𝒳$ is countable with $ℙ[X \in 𝒳] = 1$, countable additivity (Axiom 3 in Definition 1.2) gives $1 = \sum _ {x \in 𝒳}ℙ[X = x] = \sum _ {x \in 𝒳 \cap 𝒳 _ {0}}ℙ[X = x] \le ℙ[X \in 𝒳 _ {0}] \le 1$, while any Borel set $A$ with $ℙ[X \in A] = 1$ must contain $𝒳 _ {0}$ (otherwise $ℙ[X \in A] \le 1 - ℙ[X = x] \lt 1$ for $x \in 𝒳 _ {0} \setminus A$). Note that in topological measure theory (`Measure.support` in Mathlib), the topological support is the closure $\overline{𝒳 _ {0}}$ (the smallest closed set of probability ${1}$), which agrees with $𝒳 _ {0}$ whenever $𝒳 _ {0}$ is closed in $ℝ$ (such as subsets of $ℤ$) but differs when $𝒳 _ {0}$ has external limit points (e.g., $\overline{ℚ} = ℝ$).

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 39-39; manuscript p. 23.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Definition (2.3 support points)

**Depends on:** Definition 2.3

**Statement.**
The support is the set of values which receive positive probability of occurance. We sometimes write the support as $𝒳=\left\lbrace\tau _ {1}, \tau _ {2}, \ldots, \tau _ {n}\right\rbrace, 𝒳=\left\lbrace\tau _ {1}, \tau _ {2}, \ldots\right\rbrace$ or $𝒳=\left\lbrace\tau _ {0}, \tau _ {1}, \tau _ {2}, \ldots\right\rbrace$ when we need an explicit description of the support. We call the values $\tau _ {j}$ the **support points**.

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 41-41; manuscript p. 23.

---

### Definition 2.4

**Depends on:** Definition 2.3, Definition (2.3 support points)

**Statement.**
**Definition 2.4** The **probability mass function** of a random variable is $\pi(x)=ℙ[X=x]$, the probability that $X$ equals the value $x$. When evaluated at the support points $\tau _ {j}$ we write $\pi _ {j}=\pi\left(\tau _ {j}\right)$.

**Note (addendum).** Mathematical completion: Because singletons $\lbrace x\rbrace = \bigcap _ {n=1}^{\infty}(x - 1/n, x]$ are Borel sets, $\lbrace X = x\rbrace \in ℬ$ and $\pi(x) \in [0, 1]$ is well-defined for every random variable $X$ and every $x \in ℝ$ (equaling the CDF jump $F(x) - F(x-)$ by Davidson (1994, Section 8.2), and vanishing identically for continuous $X$). Moreover, $X$ is discrete (Definition 2.3) with distinct support points $\lbrace\tau _ {j}\rbrace _ {j \in J}$ ($J$ finite or countably infinite) if and only if $\pi _ {j} \gt 0$ for all $j \in J$, $\pi(x) = 0$ for $x \notin \lbrace\tau _ {j}\rbrace _ {j \in J}$, and $\sum _ {j \in J} \pi _ {j} = 1$ by Axiom 3 of Definition 1.2 applied to the pairwise disjoint events $\lbrace X = \tau _ {j}\rbrace$ (`PMF` in Mathlib; see Bass (2024, Example 3.3)).

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 45-45; manuscript p. 23.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Result (2.4 transformation of a random variable)

**Depends on:** Definition 2.1

**Regime.** A real-valued random variable and a real-valued transformation of its support.

**Delivers.** The composition is a random variable.

**Statement.**
If $X$ is a random variable and $Y=g(X)$ for some function $g: 𝒳 \rightarrow 𝒴 \subset ℝ$ then $Y$ is also a random variable.

**Proof.**
To see this formally, since $X$ is a mapping from the sample space $S$ to $𝒳$, and $g$ maps $𝒳$ to $𝒴 \subset ℝ$, then $Y$ is also a mapping from $S$ to $ℝ$.

**Note (addendum).** Mathematical completion: Both the statement and the proof omit domain and measurability conditions: (1) If $𝒳$ is a $\text{probability-}{1}$ support set rather than the full image $X(S)$, $g$ must be extended measurable-wise to all of $ℝ$ (e.g., setting $g(x) = 0$ on $ℝ \setminus 𝒳$, which modifies $Y$ only on the $ℙ$-null event $\lbrace X \notin 𝒳\rbrace$). (2) For a general random variable $X : (S, ℬ) \to (ℝ, ℬ(ℝ))$, $g : ℝ \to ℝ$ must be Borel measurable (`Measurable g` in Mathlib, satisfied in particular when $g$ is continuous by Bass (2024, Proposition 5.6) or monotone by Bass (2024, Proposition 5.10)), under which $(g \circ X)^{-1}(B) = X^{-1}(g^{-1}(B)) \in ℬ$ for all $B \in ℬ(ℝ)$ (`Measurable.comp`; see Bass (2024, Proposition 5.11) and Davidson (1994, Equation 3.53)). Without Borel measurability of $g$ the claim is false: for $X(\omega) = \omega$ on $([0, 1], ℬ([0, 1]), \lambda)$ and $g = \mathbb{1} _ {V}$ for a non-measurable Vitali set $V \subset [0, 1]$ (Bass (2024, Theorem 4.16)), $\lbrace g(X) = 1\rbrace = V \notin ℬ([0, 1])$. In the special case of Section 2.4 where $X$ is discrete with countable image $X(S) \subset 𝒳$, every function $g : 𝒳 \to ℝ$ is automatically measurable because $(g \circ X)^{-1}(B) = \bigcup _ {\tau \in 𝒳 : g(\tau) \in B}\lbrace X = \tau\rbrace \in ℬ$ is a countable union of measurable events.

**Note.** The second sentence verifies the claim by composing the two functions. Section 2.4 Transformations. Source passage: Ch_02/Ch_02.md, lines 69-69; proof lines 70-70; manuscript p. 24.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L23-L29). Also: [`result_2_4_transformation_random_variable_discrete`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L31-L38)

---

### Result (2.4 transformed probability mass function)

**Depends on:** Definition 2.4, Result (2.4 transformation of a random variable)

**Regime.** Discrete X with known support points and probability masses, transformed by a function g.

**Delivers.** Probability mass at each transformed support point.

**Statement.**
We are interested in describing the probability mass function for $Y$. Write the support of $X$ as $𝒳=\left\lbrace\tau _ {1}, \tau _ {2}, \ldots\right\rbrace$ and its probability mass function as $\pi _ {X}\left(\tau _ {j}\right)$.

If we apply the transformation to each of $X$ 's support points we obtain $\mu _ {j}=g\left(\tau _ {j}\right)$. If the $\mu _ {j}$ are unique (there are no redundancies) then $Y$ has support $𝒴=\left\lbrace\mu _ {1}, \mu _ {2}, \ldots\right\rbrace$ with probability mass function $\pi _ {Y}\left(\mu _ {j}\right)=\pi _ {X}\left(\tau _ {j}\right)$. The impact of the transformation $X \rightarrow Y$ is to move the support points from $\tau _ {j}$ to $\mu _ {j}$, and the probabilities are maintained.

In general

$$
    \pi _ {Y}\left(\mu _ {i}\right)=\sum _ {j: g\left(\tau _ {j}\right)=g\left(\tau _ {i}\right)} \pi _ {X}\left(\tau _ {j}\right)
$$

The sum looks complicated, but it simply states that the probabilites are summed over all indices for which there is equality among the transformed values.

**Proof.**
If the $\mu _ {j}$ are not unique then some probabilities are combined. Essentially the transformation reduces the number of support points.

As an example suppose that the support of $X$ is $\lbrace-1, 0, 1\rbrace$ and $Y=X^{2}$. Then the support for $Y$ is ${\lbrace0, 1\rbrace}$. Since both $-1$ and ${1}$ are mapped to 1, the probability mass function for $Y$ inherits the sum of these two probabilities. That is, the probability mass function for $Y$ is

$$
    \begin{aligned}
    & \pi _ {Y}(0)=\pi _ {X}(0) \cr
    & \pi _ {Y}(1)=\pi _ {X}(-1)+\pi _ {X}(1) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (valid proof of the transformed PMF formula): The printed proof illustrates only a three-point example; to prove the general formula (`PMF.map` in Mathlib; see Bass (2024, Example 3.3)), let $\lbrace\tau _ {j}\rbrace _ {j \in J}$ enumerate the distinct support points of $X$ ($\tau _ {j} \ne \tau _ {k}$ for $j \ne k$ and $ℙ[X \in 𝒳] = \sum _ {j \in J}\pi _ {X}(\tau _ {j}) = 1$). Then $g(𝒳) = \lbrace g(\tau _ {j}) : j \in J\rbrace$ is countable and $\lbrace X \in 𝒳\rbrace \subset \lbrace Y \in g(𝒳)\rbrace$ gives $ℙ[Y \in g(𝒳)] = 1$ by part 4 of Theorem 1.2. For any $y \in ℝ$, decompose $\lbrace Y = y\rbrace = (\lbrace Y = y\rbrace \cap \lbrace X \in 𝒳\rbrace) \sqcup (\lbrace Y = y\rbrace \cap \lbrace X \notin 𝒳\rbrace)$. The second event has probability ${0}$ since $ℙ[X \notin 𝒳] = 0$, while $\lbrace Y = y\rbrace \cap \lbrace X \in 𝒳\rbrace = \bigsqcup _ {j \in J : g(\tau _ {j}) = y}\lbrace X = \tau _ {j}\rbrace$ is a countable disjoint union. By countable additivity (Axiom 3 in Definition 1.2), $\pi _ {Y}(y) = ℙ[Y = y] = \sum _ {j \in J : g(\tau _ {j}) = y}\pi _ {X}(\tau _ {j})$, which equals ${0}$ for $y \notin g(𝒳)$ and specializes at $y = \mu _ {i} = g(\tau _ {i})$ to the displayed formula. Note that when listing the support $𝒴 = g(𝒳)$ of $Y$, duplicate values $\mu _ {i} = \mu _ {k}$ must be deduplicated so each support point of $Y$ is indexed once.

**Note.** Immediately before the general formula, the text explains how coincident images combine their masses and works out the squaring example. Section 2.4 Transformations. Source passage: Ch_02/Ch_02.md, lines 72-74, 86-92; proof lines 76-76, 77-84; manuscript p. 24-25.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L40-L48). Also: [`result_2_4_transformed_probability_mass_toMeasure`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L50-L56)

---

### Definition (2.5 expectation terminology)

**Depends on:** Definition 2.1

**Statement.**
The **expectation** of a random variable $X$, denoted as $𝔼[X]$, is a useful measure of the central tendency of the distribution. It is the average value with probability-weighted averaging. The expectation is also called the **expected value**, **average**, or **mean** of the distribution. We prefer the labels "expectation" or "expected value" as they are the least ambiguous. It is typical to write the expectation of $X$ as $𝔼[X], 𝔼(X)$, or $𝔼 X$. Some authors use the notation $E[X]$ or $\mathrm{E}[X]$.

When applied to transformations we may use simplified notation when it leads to less clutter. For example, we may write $𝔼\vert X\vert$ rather than $𝔼[\vert X\vert]$, and $𝔼\vert X\vert^{r}$ rather than $𝔼\left[\vert X\vert^{r}\right]$.

**Note.** Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 96-96, 149-149; manuscript p. 25-26.

---

### Definition 2.5

**Depends on:** Definition 2.4, Definition A.2

**Statement.**
**Definition 2.5** For a discrete random variable $X$ with support $\left\lbrace\tau _ {j}\right\rbrace$, the **expectation** of $X$ is

$$
    𝔼[X]=\sum _ {j=1}^{\infty} \tau _ {j} \pi _ {j}
$$

if the series is convergent. (For the definition of convergence see Appendix A.1.)

**Note (addendum).** Mathematical completion: Because the support $𝒳$ is an unordered set rather than an ordered sequence, 'if the series is convergent' must mean *absolutely* convergent, $\sum _ {j=1}^{\infty}\vert\tau _ {j}\vert\pi _ {j} \lt \infty$ (with the upper limit read as $n$ when $𝒳 = \lbrace\tau _ {1}, \ldots, \tau _ {n}\rbrace$ is finite), matching Definition 2.23, `MeasureTheory.Integrable` in Mathlib, Bass (2024, Proposition 21.3), and companion `hansen_2022_econometrics :: Definition (2.2 expectation)`. If $\sum _ {j=1}^{\infty}\tau _ {j}\pi _ {j}$ converged only conditionally—for instance, if $X$ takes the distinct values $\tau _ {k} = (-1)^{k}k$ with probabilities $\pi _ {k} = 6/(\pi^{2}k^{2})$ for $k \ge 1$, where $\sum _ {k=1}^{\infty}\tau _ {k}\pi _ {k} = (6/\pi^{2})\sum _ {k=1}^{\infty}(-1)^{k}/k = -(6/\pi^{2})\log 2$ while $\sum _ {k=1}^{\infty}\vert\tau _ {k}\vert\pi _ {k} = \infty$—then by Riemann's rearrangement theorem permuting the enumeration of $𝒳$ would make $\sum _ {j=1}^{\infty}\tau _ {\sigma(j)}\pi _ {\sigma(j)}$ converge to any prescribed real number or diverge, so $𝔼[X]$ would not be a well-defined property of the distribution.

**Note.** The pointer is to the definition of sequence convergence in Appendix A.1, applied here to the partial sums. Appendix A.2 gives the explicit series definition. Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 98-104; manuscript p. 25.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition 2.6

**Depends on:** Definition 2.4

**Statement.**
**Definition 2.6** For a discrete random variable $X$ with support $\left\lbrace\tau _ {j}\right\rbrace$, the **expectation** of $g(X)$ is

$$
    𝔼[g(X)]=\sum _ {j=1}^{\infty} g\left(\tau _ {j}\right) \pi _ {j}
$$

if the series is convergent.

**Note (addendum).** Mathematical completion: As in Definition 2.5, 'if the series is convergent' requires *absolute* convergence $\sum _ {j=1}^{\infty}\vert g(\tau _ {j})\vert\pi _ {j} \lt \infty$ (reducing to a finite sum if $𝒳$ is finite). Moreover, since $Y = g(X)$ is itself a discrete random variable whose expectation $𝔼[Y] = \sum _ {y \in 𝒴} y\thinspace\pi _ {Y}(y)$ is already defined by Definition 2.5, Definition 2.6 states the discrete Law of the Unconscious Statistician (LOTUS; `MeasureTheory.integral_map` in Mathlib, Bass (2024, Proposition 21.3), and Davidson (1994, Theorem 9.6)), whose consistency follows from Tonelli's theorem on counting measure (for the absolute sums) and Fubini's theorem (Theorem A.23, for the signed sums) together with `Result (2.4 transformed probability mass function)`: $\sum _ {y \in 𝒴}\vert y\vert\pi _ {Y}(y) = \sum _ {y \in 𝒴}\vert y\vert\sum _ {j : g(\tau _ {j}) = y}\pi _ {j} = \sum _ {j=1}^{\infty}\vert g(\tau _ {j})\vert\pi _ {j} \lt \infty$, allowing fibers $J _ {y} = \lbrace j : g(\tau _ {j}) = y\rbrace$ to be grouped without changing the sum: $\sum _ {y \in 𝒴} y\thinspace\pi _ {Y}(y) = \sum _ {y \in 𝒴}\sum _ {j \in J _ {y}} g(\tau _ {j})\pi _ {j} = \sum _ {j=1}^{\infty} g(\tau _ {j})\pi _ {j}$.

**Note.** Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 141-147; manuscript p. 26.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Theorem 2.1

**Depends on:** Definition 2.5, Definition 2.6

**Regime.** Discrete X with convergent expectation and constants a and b.

**Delivers.** Linearity of expectation under an affine transformation.

**Statement.**
**Theorem 2.1 Linearity of Expectation**. For any constants $a$ and $b$,

$$
    𝔼[a+b X]=a+b 𝔼[X] .
$$

**Proof.**
Using the definition of expectation

$$
    \begin{aligned}
    𝔼[a+b X] & =\sum _ {j=1}^{\infty}\left(a+b \tau _ {j}\right) \pi _ {j} \cr
    & =a \sum _ {j=1}^{\infty} \pi _ {j}+b \sum _ {j=1}^{\infty} \tau _ {j} \pi _ {j} \cr
    & =a+b 𝔼[X]
    \end{aligned}
$$

since $\sum _ {j=1}^{\infty} \pi _ {j}=1$ and $\sum _ {j=1}^{\infty} \pi _ {j} \tau _ {j}=𝔼[X]$.

**Note (addendum).** Mathematical completion: Assumes $X$ is discrete with finite expectation $𝔼\vert X\vert = \sum _ {j}\vert\tau _ {j}\vert\pi _ {j} \lt \infty$ (except when $b = 0$, where $a + 0\cdot X = a$ has expectation $a$ directly without requiring $𝔼\vert X\vert \lt \infty$, provided $0\cdot 𝔼[X]$ is read as ${0}$). Under $\sum _ {j}\vert\tau _ {j}\vert\pi _ {j} \lt \infty$ and $\sum _ {j}\pi _ {j} = 1$ (with finite sums when $𝒳$ is finite), the triangle inequality gives $\sum _ {j}\vert a + b\tau _ {j}\vert\pi _ {j} \le \vert a\vert\sum _ {j}\pi _ {j} + \vert b\vert\sum _ {j}\vert\tau _ {j}\vert\pi _ {j} = \vert a\vert + \vert b\vert 𝔼\vert X\vert \lt \infty$, justifying both absolute convergence of $𝔼[a + b X]$ in Definition 2.6 and termwise splitting of the series (`MeasureTheory.integral_add` and `MeasureTheory.integral_const_mul` in Mathlib; see Bass (2024, Theorem 7.4) and Bass (2024, Proposition 7.5)).

**Note.** Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 153-157; proof lines 159-169; manuscript p. 26.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L60-L67). Also: [`theorem_2_1_pmf`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L69-L73)

---

### Definition 2.7

**Depends on:** Definition 2.1

**Statement.**
**Definition 2.7** The **distribution function** is $F(x)=ℙ[X \leq x]$, the probability of the event $\lbrace X \leq x\rbrace$.

**Note (addendum).** Mathematical completion: When $X : (S, ℬ) \to (ℝ, ℬ(ℝ))$ is Borel measurable (Definition 2.1), $\lbrace X \le x\rbrace = X^{-1}((-\infty, x]) \in ℬ$ for all $x \in ℝ$, so $F : ℝ \to [0, 1]$ is well-defined (`ProbabilityTheory.cdf` in Mathlib; see companion `hansen_2022_econometrics :: Definition (2.2 probability distribution)`). Moreover, because the collection of rays $\lbrace(-\infty, x] : x \in ℝ\rbrace$ is a $\pi$-system (closed under finite intersections, since $(-\infty, x _ {1}] \cap (-\infty, x _ {2}] = (-\infty, \min(x _ {1}, x _ {2})]$) generating $ℬ(ℝ)$, Dynkin's $\pi\text{-}\lambda$ theorem and Carathéodory uniqueness (Billingsley (1999, Example 1.1), Bass (2024, Proposition 4.9), and Bass (2024, Theorem 4.17)) imply that $F$ (even restricted to a dense subset such as $ℚ$, by right-continuity in Davidson (1994, Theorem 8.4)) uniquely determines the pushforward probability law $ℙ _ {X}(B) = ℙ[X \in B]$ on all Borel sets $B \in ℬ(ℝ)$.

**Note.** Section 2.7 Distribution Function. Source passage: Ch_02/Ch_02.md, lines 206-206; manuscript p. 28.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (2.7 CDF notation)

**Depends on:** Definition 2.7

**Statement.**
$F(x)$ is also known as the **cumulative distribution function (CDF)**. A common shorthand is to write " $X \sim F$ " to mean "the random variable $X$ has distribution function $F$ " or "the random variable $X$ is distributed as $F$ ". We use the symbol $\text{"}\sim$" to means that the variable on the left has the distribution indicated on the right.

It is standard notation to use upper case letters to denote a distribution function. The most common choice is $F$ though any symbol can be used. When there is need to be clear about the random variable we add a subscript, writing the distribution function as $F _ {X}(x)$. The subscript $X$ indicates that $F _ {X}$ is the distribution of $X$. The argument " $x$ " does not signify anything. We could equivalently write the distribution as $F _ {X}(t)$ or $F _ {X}(s)$. When there is only one random variable under discussion we simplify the notation and write the distribution function as $F(x)$.

**Note.** Section 2.7 Distribution Function. Source passage: Ch_02/Ch_02.md, lines 208-210; manuscript p. 28.

---

### Result (2.7 discrete distribution function)

**Depends on:** Definition 2.4, Definition 2.7

**Regime.** Discrete X with ordered support points and probability masses.

**Delivers.** A step CDF with jumps equal to the point masses.

**Statement.**
For a discrete random variable with support points $\tau _ {j}$, the CDF at the support points equals the cumulative sum of the probabilities less than $j$.

$$
    F\left(\tau _ {j}\right)=\sum _ {k=1}^{j} \pi\left(\tau _ {k}\right) .
$$

The CDF is constant between the support points. Therefore the CDF of a discrete random variable is a step function with jumps at each support point of magnitude $\pi\left(\tau _ {j}\right)$.

**Proof.** Not proved in source.

**Note (printed slip).** The sentence says that the CDF at a support point equals the cumulative sum of the probabilities “less than j”. The display sums k = 1, …, j, so the mass at the j-th support point is included: read “up to and including j”.

**Note (addendum).** Mathematical completion (omitted proof of discrete CDF formula and support-ordering hypothesis): For a general discrete random variable $X$ with countable support $𝒳$ ($ℙ[X \in 𝒳] = 1$), decomposing $\lbrace X \le x\rbrace = (\bigsqcup _ {\tau \in 𝒳 : \tau \le x}\lbrace X = \tau\rbrace) \sqcup (\lbrace X \le x\rbrace \cap \lbrace X \notin 𝒳\rbrace)$ and applying Axiom 3 of Definition 1.2 (since $ℙ[X \notin 𝒳] = 0$) gives $F(x) = \sum _ {\tau \in 𝒳 : \tau \le x}\pi(\tau)$ for all $x \in ℝ$ (see Bass (2024, Example 4.4) and Davidson (1994, Theorem 8.3)); moreover, for $x _ {n} \uparrow x$ ($x _ {n} \lt x$), $\lbrace x _ {n} \lt X \le x\rbrace \downarrow \lbrace X = x\rbrace$ yields the jump formula $F(x) - F(x-) = ℙ[X = x] = \pi(x)$ by continuity of probability from above. However, the displayed formula $F(\tau _ {j}) = \sum _ {k=1}^{j}\pi(\tau _ {k})$ and constancy between support points require the additional hypothesis that $𝒳$ can be indexed in strictly increasing order $\tau _ {1} \lt \tau _ {2} \lt \cdots$ (finite or order-isomorphic to $ℕ$, i.e. $\lbrace\tau \in 𝒳 : \tau \le \tau _ {j}\rbrace$ is finite for every $j$; accumulation at a finite limit such as $\tau _ {j} = 1 - 1/j$ is allowed; counterexample without such an ordering: if $𝒳 = ℚ$, $F$ is strictly increasing on $ℝ$ and constant on no non-degenerate interval, while $𝒳 = ℤ$ has no least element $\tau _ {1}$). Under $\tau _ {1} \lt \tau _ {2} \lt \cdots$ (no condition on $\lim _ {j \to \infty}\tau _ {j}$ is needed), $\lbrace\tau \in 𝒳 : \tau \le \tau _ {j}\rbrace = \lbrace\tau _ {1}, \ldots, \tau _ {j}\rbrace$ gives $F(\tau _ {j}) = \sum _ {k=1}^{j}\pi(\tau _ {k})$, $\lbrace\tau \in 𝒳 : \tau \le x\rbrace = \varnothing$ gives $F(x) = 0$ for $x \lt \tau _ {1}$, and $\lbrace\tau \in 𝒳 : \tau \le x\rbrace = \lbrace\tau _ {1}, \ldots, \tau _ {j}\rbrace$ for $\tau _ {j} \le x \lt \tau _ {j+1}$ proves $F(x) = F(\tau _ {j})$ is constant on $[\tau _ {j}, \tau _ {j+1})$.

**Note.** Section 2.7 Distribution Function. Source passage: Ch_02/Ch_02.md, lines 212-218; manuscript p. 28.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L95-L121). Also: [`result_2_7_discrete_distribution_function_step`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L141-L169), [`result_2_7_discrete_distribution_function_below`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L123-L139)

---

### Theorem 2.2

**Depends on:** Definition 2.7, Definition 1.2

**Regime.** F is a distribution function for any random variable. No moment condition.

**Delivers.** Monotonicity, tail limits and right-continuity of a distribution function.

**Statement.**
**Theorem 2.2 Properties of a CDF**. If $F(x)$ is a distribution function then

1. $F(x)$ is non-decreasing.
2. $\lim _ {x \rightarrow-\infty} F(x)=0$.
3. $\lim _ {x \rightarrow \infty} F(x)=1$.
4. $F(x)$ is right-continuous, meaning $\underset{x \downarrow x _ {0}}{\lim } F(x)=F\left(x _ {0}\right)$.

**Proof.**
Properties 1 and 2 are consequences of Axiom 1 (probabilities are non-negative). Property 3 is Axiom 2. Property 4 states that at points where $F(x)$ has a step, $F(x)$ is discontinuous to the left but continuous to the right. This property is due to the definition of the distribution function as $ℙ[X \leq x]$. If the definition were $ℙ[X\lt x]$ then $F(x)$ would be left-continuous.

**Note (addendum).** Mathematical completion (valid proof of parts 1–4, left-limit jump formula, and Lebesgue–Stieltjes converse): The printed remarks do not prove parts 1–4: part 1 uses monotonicity (which requires both Axioms 1 and 3), and parts 2–4 fail under Axioms 1–2 and finite additivity alone (e.g., a finitely additive diffuse charge on $ℕ$ gives $F(x) = 0$ for all $x \in ℝ$, violating $\lim _ {x\to\infty}F(x) = 1$) and critically require countable additivity (Axiom 3 in Definition 1.2; see Bass (2024, Proposition 21.1), Davidson (1994, Theorem 8.1), Davidson (1994, Theorem 8.2), and companion `hansen_2022_econometrics :: Definition (2.2 probability distribution)`). First establish continuity of probability from Axiom 3: if $B _ {1} \subset B _ {2} \subset \cdots$ in $ℬ$ with $B = \bigcup _ {n=1}^{\infty}B _ {n}$, setting $D _ {1} = B _ {1}$ and $D _ {n} = B _ {n} \setminus B _ {n-1}$ ($n \ge 2$) gives pairwise disjoint events with $\bigcup _ {k=1}^{n}D _ {k} = B _ {n}$ and $\bigcup _ {k=1}^{\infty}D _ {k} = B$, so $ℙ[B] = \sum _ {k=1}^{\infty}ℙ[D _ {k}] = \lim _ {n\to\infty}ℙ[B _ {n}]$; taking complements via part 1 of Theorem 1.2 for $A _ {1} \supset A _ {2} \supset \cdots$ with $A = \bigcap _ {n=1}^{\infty}A _ {n}$ gives $ℙ[A] = \lim _ {n\to\infty}ℙ[A _ {n}]$. Now (`ProbabilityTheory.cdf` in Mathlib): (1) If $x _ {1} \le x _ {2}$, $\lbrace X \le x _ {1}\rbrace \subset \lbrace X \le x _ {2}\rbrace$, so $F(x _ {1}) \le F(x _ {2})$ by part 4 of Theorem 1.2. (2) Since $X : S \to ℝ$ is real-valued ($\vert X(\omega)\vert \lt \infty$ for every $\omega \in S$), $A _ {n} := \lbrace X \le -n\rbrace \downarrow \varnothing$, so $\lim _ {n\to\infty}F(-n) = ℙ[\varnothing] = 0$ (part 2 of Theorem 1.2), and monotonicity of $F$ gives $\lim _ {x\to-\infty}F(x) = 0$. (3) Similarly, $B _ {n} := \lbrace X \le n\rbrace \uparrow S$, so $\lim _ {n\to\infty}F(n) = ℙ[S] = 1$ (Axiom 2), and monotonicity gives $\lim _ {x\to\infty}F(x) = 1$. (4) Fix $x _ {0} \in ℝ$; then $C _ {n} := \lbrace X \le x _ {0} + 1/n\rbrace \downarrow \bigcap _ {n=1}^{\infty}C _ {n} = \lbrace X \le x _ {0}\rbrace$, so $\lim _ {n\to\infty}F(x _ {0} + 1/n) = F(x _ {0})$, and monotonicity yields right-continuity $\lim _ {x\downarrow x _ {0}}F(x) = F(x _ {0})$. By contrast, approaching from below via $\lbrace X \le x _ {0} - 1/n\rbrace \uparrow \bigcup _ {n=1}^{\infty}\lbrace X \le x _ {0} - 1/n\rbrace = \lbrace X \lt x _ {0}\rbrace$ yields the left limit $F(x _ {0}-) := \lim _ {x\uparrow x _ {0}}F(x) = ℙ[X \lt x _ {0}]$ and jump identity $ℙ[X = x _ {0}] = ℙ[\lbrace X \le x _ {0}\rbrace \setminus \lbrace X \lt x _ {0}\rbrace] = F(x _ {0}) - F(x _ {0}-)$. Conversely (Lebesgue–Stieltjes correspondence), every function $F : ℝ \to ℝ$ satisfying parts 1–4 is the CDF of a unique Borel probability measure $\mu _ {F}$ on $(ℝ, ℬ(ℝ))$ with $\mu _ {F}((a, b]) = F(b) - F(a)$ (`StieltjesFunction.measure` in Mathlib; Bass (2024, Proposition 4.8), Bass (2024, Theorem 4.17), and Davidson (1994, Theorem 8.5)), realized explicitly on $((0, 1), ℬ((0, 1)), \lambda)$ (or on $[0, 1]$ after redefining $X$ at the two null endpoints) by the Skorokhod quantile random variable $X(u) := \inf\lbrace x \in ℝ : F(x) \ge u\rbrace$, which is finite for every $u \in (0, 1)$ (Bass (2024, Proposition 21.2)).

**Note.** The paragraph after the fourth property identifies the probability axioms used and discusses the direction of continuity. Section 2.7 Distribution Function. Source passage: Ch_02/Ch_02.md, lines 226-231; proof lines 237-237; manuscript p. 28-29.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L195-L203). Also: [`theorem_2_2_part1`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L171-L175), [`theorem_2_2_part4`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L189-L193)

---

### Definition 2.8

**Depends on:** Definition 2.7

**Statement.**
**Definition 2.8** If $X \sim F(x)$ and $F(x)$ is continuous then $X$ is a **continuous** random variable.

**Note (addendum).** Mathematical completion: By right-continuity of $F$ (part 4 of Theorem 2.2) and the jump identity $ℙ[X = x] = F(x) - F(x-)$ (Davidson (1994, Section 8.2)), continuity of $F$ on $ℝ$ is equivalent to $ℙ[X = x] = 0$ for every $x \in ℝ$ (an atomless or diffuse law, `MeasureTheory.NullSingletonClass` in Mathlib, formerly `NoAtoms`). Crucially, however, continuity of $F$ in Definition 2.8 is *strictly weaker* than *absolute continuity* of $F$ (equivalently $ℙ _ {X} \ll \lambda$ with respect to Lebesgue measure $\lambda$ in Bass (2024, Definition 13.1), which by the Radon–Nikodym theorem in Bass (2024, Theorem 13.4) and the Lebesgue second fundamental theorem of calculus in Bass (2024, Theorem 14.16) is the necessary and sufficient condition for $X$ to possess a probability density function $f \ge 0$ satisfying $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$). Counterexample (Cantor staircase; Bass (2024, Example 4.11) and Bass (2024, Proposition 14.7)): let $X = \sum _ {k=1}^{\infty}2B _ {k}3^{-k}$ with $B _ {k}$ i.i.d. $\mathrm{Bernoulli}(1/2)$; its CDF $F$ (the Cantor–Lebesgue singular function) is continuous and non-decreasing on $ℝ$ with $F(0) = 0$ and $F(1) = 1$, so $X$ is continuous under Definition 2.8, yet $X$ is supported on the middle-thirds Cantor set $C$ of Lebesgue measure $\lambda(C) = 0$ and $F'(x) = 0$ for all $x \in ℝ \setminus C$ (Lebesgue-a.e.), giving $\int _ {-\infty}^{\infty}F'(u)\thinspace du = 0 \lt 1 = F(1) - F(0)$, so $X$ is purely singular ($ℙ _ {X} \perp \lambda$ in Bass (2024, Theorem 13.5)) and admits no density function. Sections 2.10–2.14 implicitly restrict 'continuous random variable' to *absolutely continuous* random variables; compare `hansen_2022_econometrics :: Definition (2.2 probability distribution)` and `hansen_2022_econometrics :: Definition (2.2 probability density function)`.

**Note.** Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 243-243; manuscript p. 29.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (2.8 interval probability)

**Depends on:** Definition 2.7

**Regime.** A random variable with CDF F and a half-open interval (a, b]. No moment condition.

**Delivers.** Probability of the interval as a difference of CDF values.

**Statement.**
One way to think about the distribution function is in terms of differences. Take an interval $(a, b]$. The probability that $X \in(a, b]$ is $ℙ[a\lt X \leq b]=F(b)-F(a)$, the difference in the distribution function. Thus the difference between two points of the distribution function is the probability that $X$ lies in the interval.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $ℙ[a \lt X \le b] = F(b) - F(a)$ and endpoint conventions): Requires $a \le b$ (for $a = b$, $(a, a] = \varnothing$ and $F(a) - F(a) = 0$; for $a \gt b$, $(a, b] = \varnothing$ has probability ${0}$ whereas $F(b) - F(a) \le 0$), and holds for *every* random variable $X$ (discrete, continuous, or mixed; see Bass (2024, Proposition 4.8) and `hansen_2022_econometrics :: Definition (2.2 probability distribution)`), not only continuous ones. Proof: For $a \le b$, $\lbrace X \le a\rbrace \subset \lbrace X \le b\rbrace$ and $\lbrace X \le b\rbrace = \lbrace X \le a\rbrace \sqcup \lbrace a \lt X \le b\rbrace$ is a disjoint union in $ℬ$. By Axiom 3 of Definition 1.2 (applied to $\lbrace X \le a\rbrace$, $\lbrace a \lt X \le b\rbrace$, and ${\varnothing, \varnothing, \ldots}$), $F(b) = ℙ[X \le b] = ℙ[X \le a] + ℙ[a \lt X \le b] = F(a) + ℙ[a \lt X \le b]$; subtracting the finite number $F(a) \in [0, 1]$ gives $ℙ[a \lt X \le b] = F(b) - F(a)$. More generally, using $F(x-) = ℙ[X \lt x]$ from Theorem 2.2, the other three interval endpoint conventions satisfy $ℙ[a \le X \le b] = F(b) - F(a-)$, $ℙ[a \lt X \lt b] = F(b-) - F(a)$, and $ℙ[a \le X \lt b] = F(b-) - F(a-)$.

**Note.** Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 273-273; manuscript p. 30.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L207-L213). Also: [`result_2_8_interval_probability_real`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L215-L221)

---

### Result (2.8 point probabilities for continuous variables)

**Depends on:** Definition 2.8, Result (2.8 interval probability)

**Regime.** Continuous CDF F. No moment condition.

**Delivers.** Zero probability at a specified point and equal strict and weak tail probabilities.

**Statement.**
One property of continuous random variables is that the probability that they equal any specific value is 0 .

An implication is that for continuous random variables we have the equalities

$$
    \begin{aligned}
    & ℙ[X\lt x]=ℙ[X \leq x]=F(x) \cr
    & ℙ[X \geq x]=ℙ[X\gt x]=1-F(x) .
    \end{aligned}
$$

**Proof.**
To see this take any number $x$. We can find the probability that $X$ equals $x$ by taking the limit of the sequence of probabilities that $X$ is in the interval $[x, x+\epsilon]$ as $\epsilon$ decreases to zero. This is

$$
    ℙ[X=x]=\lim _ {\epsilon \rightarrow 0} ℙ[x \leq X \leq x+\epsilon]=\lim _ {\epsilon \rightarrow 0} F(x+\epsilon)-F(x)=0
$$

when $F(x)$ is continuous.

**Note (addendum).** Mathematical completion (valid proof of $ℙ[X = x] = 0$ and tail equalities): The printed proof writes $ℙ[x \le X \le x + \epsilon] = F(x + \epsilon) - F(x)$, which is circular: by `Result (2.8 interval probability)`, $F(x + \epsilon) - F(x)$ equals $ℙ[x \lt X \le x + \epsilon]$ (strict on the left), so $ℙ[x \le X \le x + \epsilon] = ℙ[X = x] + F(x + \epsilon) - F(x)$ equals $F(x + \epsilon) - F(x)$ only if $ℙ[X = x] = 0$ is already assumed; moreover, $\lim _ {\epsilon \downarrow 0}(F(x + \epsilon) - F(x)) = 0$ holds for *every* CDF by right-continuity (part 4 of Theorem 2.2; Davidson (1994, Theorem 8.2)), even when $ℙ[X = x] \gt 0$ (e.g., for $X \equiv 0$ at $x = 0$). To prove $ℙ[X = x] = 0$ validly, one must shrink from the *left* using the left limit $F(x-)$ (Davidson (1994, Section 8.2)): for $n \ge 1$, the half-open intervals $A _ {n} := \lbrace x - 1/n \lt X \le x\rbrace$ satisfy $A _ {1} \supset A _ {2} \supset \cdots$ with $\bigcap _ {n=1}^{\infty}A _ {n} = \lbrace X = x\rbrace$ and $ℙ[A _ {n}] = F(x) - F(x - 1/n)$ by `Result (2.8 interval probability)`. Continuity of probability from above (Theorem 2.2) and continuity of $F$ at $x$ (as $X$ is continuous) yield $ℙ[X = x] = \lim _ {n\to\infty}ℙ[A _ {n}] = \lim _ {n\to\infty}(F(x) - F(x - 1/n)) = 0$. For the omitted second claim, $\lbrace X \le x\rbrace = \lbrace X \lt x\rbrace \sqcup \lbrace X = x\rbrace$ gives $F(x) = ℙ[X \le x] = ℙ[X \lt x] + ℙ[X = x] = ℙ[X \lt x]$, and taking complements (part 1 of Theorem 1.2) gives $ℙ[X \ge x] = 1 - ℙ[X \lt x] = 1 - F(x) = 1 - ℙ[X \le x] = ℙ[X \gt x]$.

**Note.** The following sentences take the limit of the probabilities of shrinking intervals through the continuity condition on folio 31. Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 276-276, 286-293; proof lines 277-283; manuscript p. 30-31.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L223-L234). Also: [`result_2_8_point_probabilities_continuous_tails`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L236-L261)

---

### Definition (2.9 quantiles and percentiles)

**Depends on:** Definition 2.7, Definition 2.8

**Statement.**
For a continuous distribution $F(x)$ the **quantiles** $q(\alpha)$ are defined as the solutions to the function

$$
    \alpha=F(q(\alpha)) .
$$

Effectively they are the inverse of $F(x)$, thus

$$
    q(\alpha)=F^{-1}(\alpha) .
$$

The quantile function $q(\alpha)$ is a function from $[0,1]$ to the range of $X$.

Expressed as percentages, $100 \times q(\alpha)$ are called the **percentiles** of the distribution. For example, the $95^{t h}$ percentile equals the 0.95 quantile.

Some quantiles have special names. The **median** of the distribution is the 0.5 quantile. The **quartiles** are the 0.25, 0.50, and 0.75 quantiles. The later are called the quartiles as they divide the population into four equal groups. The **quintiles** are the 0.2, 0.4, 0.6, and 0.8 quantiles. The **deciles** are the 0.1, 0.2, ..., 0.9 quantiles.

**Note (printed slip).** The text says that 100 × q(α) are called the percentiles. Read: q(α) is the (100α)th percentile. The factor 100 applies to the probability α, not to the quantile, as the next sentence shows (the 95th percentile equals the 0.95 quantile).

**Note (addendum).** Mathematical completion: Even when $F$ is continuous, the equation $\alpha = F(x)$ defines a unique inverse $q(\alpha) = F^{-1}(\alpha)$ on $(0, 1)$ only if $F$ is *strictly increasing* on $\lbrace x \in ℝ : 0 \lt F(x) \lt 1\rbrace$ (flat plateaus where $F(x) = \alpha$ produce a closed quantile interval $[q _ {L}(\alpha), q _ {U}(\alpha)]$, `Definition (11.13 quantile interval)`), and at the boundary levels ${\alpha \in \lbrace0, 1\rbrace}$, $F(x) = \alpha$ need not have any finite solution in $ℝ$ when $X$ has unbounded support (e.g., for $X \sim \mathrm{N}(0, 1)$, $0 \lt F(x) \lt 1$ for all $x \in ℝ$, so $q : (0, 1) \to ℝ$). For an *arbitrary* CDF $F$ (continuous, discrete, or with flat segments; Definition 11.2) and $\alpha \in (0, 1)$, the canonical lower quantile function is the generalized inverse $q(\alpha) = F^{-1}(\alpha) := \inf\lbrace x \in ℝ : F(x) \ge \alpha\rbrace \in ℝ$ (nonempty and bounded below by parts 2–3 of Theorem 2.2; see Bass (2024, Proposition 21.2), Davidson (1994, Theorem 8.5), and van der Vaart (1998, Lemma 21.1)). By monotonicity and right-continuity of $F$ (parts 1 and 4 of Theorem 2.2), this infimum is attained ($F(q(\alpha)) \ge \alpha$, because for $x _ {n} \downarrow q(\alpha)$ with $F(x _ {n}) \ge \alpha$, right-continuity gives $F(q(\alpha)) = \lim _ {n\to\infty}F(x _ {n}) \ge \alpha$) and satisfies the Galois connection $F^{-1}(\alpha) \le x \iff \alpha \le F(x)$ for all $\alpha \in (0, 1)$ and $x \in ℝ$. Consequently, $q : (0, 1) \to ℝ$ is non-decreasing and left-continuous, satisfies monotone equivariance (`Result (11.13 quantile equivariance)`), and if $U \sim U[0, 1]$ then $ℙ[F^{-1}(U) \le x] = ℙ[U \le F(x)] = F(x)$ for all $x \in ℝ$, so the Skorokhod quantile representation $F^{-1}(U) \sim F$ (Bass (2024, Proposition 21.2)) holds for every distribution $F$ without requiring continuity or invertibility; compare companion `hansen_2022_econometrics :: Definition (2.2 quantiles and percentiles)`, `hansen_2022_econometrics :: Definition (2.2 median)`, `hansen_2022_econometrics :: Definition (24.4 quantile and quantile operator)`, `hansen_2022_econometrics :: Result (24.4 monotone equivariance of conditional quantiles)`, and `hansen_2022_econometrics :: Theorem 24.2`.

**Note.** Section 2.9 Quantiles. Source passage: Ch_02/Ch_02.md, lines 297-313; manuscript p. 31.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition 2.9

**Depends on:** Definition 2.7

**Statement.**
**Definition 2.9** When $F(x)$ is differentiable, its **density** is $f(x)=\frac{d}{d x} F(x)$.

**Note (addendum).** Mathematical completion: Piecewise distributions such as $U[0, 1]$ (`Example (2.10 uniform density)`) and $\mathrm{Exponential}(1)$ (`Example (2.10 exponential density)`) fail two-sided differentiability at boundary corners, and—more fundamentally—pointwise or almost-everywhere differentiability of a continuous CDF does *not* suffice to define a probability density: for the Cantor singular CDF $F$ in Definition 2.8 (Bass (2024, Example 4.11) and Bass (2024, Proposition 14.7)), $F'(x) = 0$ Lebesgue-a.e., yet $\int _ {-\infty}^{\infty}F'(u)\thinspace du = 0 \ne 1$. In measure theory (`MeasureTheory.Measure.rnDeriv` and `MeasureTheory.Measure.withDensity` in Mathlib; see Bass (2024, Definition 13.1), Bass (2024, Proposition 13.2), Bass (2024, Theorem 13.4), and companion `hansen_2022_econometrics :: Definition (2.2 probability density function)`), $X \sim F$ admits a probability density function (is *absolutely continuous* with respect to Lebesgue measure $\lambda$, $ℙ _ {X} \ll \lambda$) if and only if there exists a Borel-measurable function $f : ℝ \to [0, \infty)$ such that $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$ for all $x \in ℝ$ (equivalently, $F$ is locally absolutely continuous on $ℝ$ by Bass (2024, Theorem 14.16) and Theorem A.20). Under this integral definition, $f$ is unique up to Lebesgue-null sets ($\int _ {-\infty}^{x}(f _ {1} - f _ {2})\thinspace du = 0$ for all $x \implies f _ {1} = f _ {2}$ $\lambda$-a.e. by Bass (2024, Corollary 8.3)), and by Lebesgue's differentiation theorem (Bass (2024, Theorem 14.5) and Theorem A.19) $F$ is differentiable with $F'(x) = f(x)$ at Lebesgue-almost every $x \in ℝ$ and at every continuity point $x$ of $f$.

**Note.** The next paragraph names this derivative the probability density function (PDF) and introduces the notation for the density of X. Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 325-325; manuscript p. 31.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (2.10 density notation)

**Depends on:** Definition 2.9

**Statement.**
A density function is also called the **probability density function (PDF)**. It is standard notation to use lower case letters to denote a density function; the most common choice is $f$. As for distribution functions when we want to be clear about the random variable we write the density function as $f _ {X}(x)$ where the subscript indicates that this is the density function of $X$. A common shorthand is to write $\text{“}X \sim f$” to mean “the random variable $X$ has density function $f$”.

**Note.** Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 327-327; manuscript p. 31.

---

### Theorem 2.3

**Depends on:** Definition 2.9

**Regime.** A function on the real line. No moment condition.

**Delivers.** Characterization of probability densities by nonnegativity and unit integral.

**Statement.**
**Theorem 2.3 Properties of a PDF**. A function $f(x)$ is a density function if and only if

1. $f(x) \geq 0$ for all $x$.
2. $\int _ {-\infty}^{\infty} f(x) d x=1$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of PDF characterization and measurability/a.e. conditions): Implicitly, $f : ℝ \to ℝ$ must be Borel measurable (or Lebesgue measurable), and under the integral definition $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$ (Definition 2.9; `hansen_2022_econometrics :: Definition (2.2 probability density function)`), condition 1 is required up to Lebesgue-null sets ($f \ge 0$ $\lambda$-a.e., though modifying a $\lambda$-a.e. nonnegative density on a null set always yields a globally nonnegative representative satisfying condition 1 everywhere). Proof of ($\Rightarrow$): Suppose $f$ is a Borel density of $X \sim F$, so $ℙ[X \in B] = \int _ {B}f(u)\thinspace du$ for all $B \in ℬ(ℝ)$ (and if $F$ is everywhere differentiable with $f = F'$, $F(x+h) - F(x) \ge 0$ for $h \gt 0$ directly gives $f(x) = \lim _ {h\downarrow 0}(F(x+h)-F(x))/h \ge 0$ everywhere; in general, if $N = \lbrace f \lt 0\rbrace = \bigcup _ {n=1}^{\infty}\lbrace f \le -1/n\rbrace$ had $\lambda(N) \gt 0$, some bounded Borel $A \subset \lbrace f \le -1/n\rbrace$ would have $\lambda(A) \in (0, \infty)$ and $0 \le ℙ[X \in A] = \int _ {A}f\thinspace d\lambda \le -\lambda(A)/n \lt 0$, a contradiction, so $f \ge 0$ $\lambda$-a.e.; compare Bass (2024, Proposition 8.2)). Next, since $f \ge 0$ $\lambda$-a.e., the monotone convergence theorem (Theorem A.25; Bass (2024, Theorem 7.1)) applied to $f(u)\mathbb{1} _ {(-n, n]}(u) \uparrow f(u)$ and parts 2–3 of Theorem 2.2 yield $\int _ {-\infty}^{\infty}f(u)\thinspace du = \lim _ {n\to\infty}\int _ {-n}^{n}f(u)\thinspace du = \lim _ {n\to\infty}(F(n) - F(-n)) = 1 - 0 = 1$. Proof of ($\Leftarrow$): Conversely, let $f : ℝ \to [0, \infty)$ be Borel measurable with $\int _ {-\infty}^{\infty}f(u)\thinspace du = 1$, and define $\mu(B) := \int _ {B}f(u)\thinspace du$ for $B \in ℬ(ℝ)$ (`MeasureTheory.Measure.withDensity` in Mathlib). Then $\mu(B) \ge 0$, $\mu(ℝ) = 1$, and for pairwise disjoint Borel sets $B _ {1}, B _ {2}, \ldots$, applying Bass (2024, Theorem 7.1) and Bass (2024, Theorem 7.4) to $\sum _ {j=1}^{N}\mathbb{1} _ {B _ {j}}(u)f(u) \uparrow \sum _ {j=1}^{\infty}\mathbb{1} _ {B _ {j}}(u)f(u) = \mathbb{1} _ {\bigcup _ {j=1}^{\infty}B _ {j}}(u)f(u)$ gives $\mu(\bigcup _ {j=1}^{\infty}B _ {j}) = \sum _ {j=1}^{\infty}\mu(B _ {j})$, so $\mu$ is a Borel probability measure on $ℝ$; taking $(S, ℬ, ℙ) = (ℝ, ℬ(ℝ), \mu)$ and $X(\omega) = \omega$ produces a random variable with CDF $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$ and density $f$.

**Note.** Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 332-335; manuscript p. 32.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L289-L295). Also: [`theorem_2_3_real`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L273-L287), [`theorem_2_3`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L265-L271)

---

### Result (2.10 interval probability from a density)

**Depends on:** Definition 2.7, Definition 2.9

**Regime.** A continuous random variable with density f. No moment condition.

**Delivers.** Probability of an interval as the integral of the density over it.

**Statement.**

$$
    ℙ[a \leq X \leq b]=\int _ {a}^{b} f(x) d x.
$$

This states that the probability that $X$ is in the interval $[a, b]$ is the integral of the density over $[a, b]$. This shows that the area underneath the density function are probabilities.

**Proof.**
A density is a non-negative function which is integrable and integrates to one. By the fundamental theorem of calculus we have the relationship

**Note (addendum).** Mathematical completion: Requires $a \le b$ and *absolute continuity* of $F$, i.e., $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$ for $f \in L^{1}(ℝ)$, $f \ge 0$ (as noted in Definition 2.9, differentiability of $F$ a.e. without absolute continuity fails the fundamental theorem of calculus; see Bass (2024, Theorem 14.16), Theorem A.20, and `hansen_2022_econometrics :: Definition (2.2 probability density function)`). For any Lebesgue density $f \in L^{1}(ℝ)$ (without assuming continuity of $f$, which the classical Riemann fundamental theorem of calculus would require), dominated convergence (Theorem A.26; Bass (2024, Theorem 7.9)) on $f(u)\mathbb{1} _ {(-\infty, x _ {n}]}(u)$ dominated by $f$ implies $F$ is continuous on $ℝ$, so $ℙ[X = a] = ℙ[X = b] = 0$ by `Result (2.8 point probabilities for continuous variables)`; combining with `Result (2.8 interval probability)` and domain additivity of the Lebesgue integral (Bass (2024, Theorem 7.4)) gives $ℙ[a \le X \le b] = ℙ[a \lt X \le b] = F(b) - F(a) = \int _ {-\infty}^{b}f(x)\thinspace dx - \int _ {-\infty}^{a}f(x)\thinspace dx = \int _ {a}^{b}f(x)\thinspace dx$ (and likewise for $(a, b)$ and $[a, b){}$).

**Note.** The sentence immediately before the display invokes the fundamental theorem of calculus. Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 339-343; proof lines 337-337; manuscript p. 32.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L297-L304)

---

### Definition 2.10

**Depends on:** Definition 2.9

**Statement.**
**Definition 2.10** The **support** $𝒳$ of a continuous random variable is the smallest set containing $\lbrace x : f(x)\gt0\rbrace$.

**Note (addendum).** Mathematical completion: Literally, the smallest set containing $\lbrace x : f(x) \gt 0\rbrace$ is $\lbrace x : f(x) \gt 0\rbrace$ itself, which depends on the choice of Lebesgue-a.e. representative of $f$ (e.g., altering $f$ of $U[0, 1]$ at ${0}$, ${1}$, or on $ℚ$ changes $\lbrace x : f(x) \gt 0\rbrace$ without changing the law of $X$). In measure theory (`Measure.support` in Mathlib; see Davidson (1994, Theorem 8.1)), the intrinsic *topological support* of $ℙ _ {X}$ is the smallest *closed* set $C \subset ℝ$ with $ℙ[X \in C] = 1$, equivalently the set of points of increase of $F$: $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X}) = \lbrace x \in ℝ : \forall \epsilon \gt 0,\mkern5mu F(x + \epsilon) - F(x - \epsilon) \gt 0\rbrace$, which depends only on the distribution of $X$ and equals the closure $\overline{\lbrace x : f(x) \gt 0\rbrace}$ whenever $f$ is continuous on its open positivity domain (in subsequent examples Hansen uses both the closed topological support, such as $[0, 1]$ for $U[0, 1]$, and the open positivity set $\lbrace x : f(x) \gt 0\rbrace$, such as $(0, \infty)$ for $-\log U$).

**Note.** Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 388-388; manuscript p. 34.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Definition (2.11 Jacobian)

**Depends on:** Definition 2.9

**Statement.**
We have found that when $g(x)$ is strictly monotonic that the density for $Y$ is

$$
    f _ {Y}(y)=f _ {X}\left(g^{-1}(y)\right) J(y)
$$

where

$$
    J(y)=\left\vert\frac{d}{d y} h(y)\right\vert=\left\vert\frac{d}{d y} g^{-1}(y)\right\vert
$$

is called the **Jacobian** of the transformation. It should be familiar from calculus.

**Note (addendum).** Mathematical completion: Well-posedness of $J(y) = \vert\frac{d}{dy}g^{-1}(y)\vert$ requires $g^{-1}$ to be differentiable at $y$ (typically on an open interval $𝒴$); when $g$ is differentiable at $x = g^{-1}(y)$ with non-vanishing derivative $g'(x) \ne 0$, the inverse function theorem gives $J(y) = 1/\vert g'(g^{-1}(y))\vert$ (whereas at isolated critical points with $g'(x) = 0$, such as $g(x) = x^{3}$ at $x = 0$, $J(g(x)) = +\infty$ is undefined at that single Lebesgue-null point; see Davidson (1994, Theorem 8.12)).

**Note.** The inverse transformation is denoted by h. Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 438-450; manuscript p. 35.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Theorem 2.4

**Depends on:** Definition 2.7, Definition 2.9, Definition 2.10, Definition (2.11 Jacobian)

**Regime.** X has a continuous density on its support, g is strictly monotone, and its inverse is continuously differentiable on the transformed support. No moment condition.

**Delivers.** Density of a monotone transformation using the absolute derivative of its inverse.

**Statement.**
**Theorem 2.4** If $X \sim f _ {X}, f _ {X}(x)$ is continuous on $𝒳, g(x)$ is strictly monotone, and $g^{-1}(y)$ is continuously differentiable on $𝒴$, then for $y \in 𝒴$

$$
    f _ {Y}(y)=f _ {X}\left(g^{-1}(y)\right) J(y)
$$

where $J(y)=\left\vert\frac{d}{d y} g^{-1}(y)\right\vert$.

**Proof.**
The probability distribution of $Y$ is $F _ {Y}(y)=ℙ[Y \leq y]=ℙ[g(X) \leq y]$. Let $B(y)$ be the set of $x \in ℝ$ such that $g(x) \leq y$. The events $\lbrace g(X) \leq y\rbrace$ and $\lbrace X \in B(y)\rbrace$ are identical. So the distribution function for $Y$ is

$$
    F _ {Y}(y)=ℙ[X \in B(y)] .
$$

This shows that the distribution of $Y$ is determined by the probability function of $X$.

When $g(x)$ is strictly monotonically increasing then $g(x)$ has an inverse function

$$
    h(y)=g^{-1}(y)
$$

which implies $X=h(Y)$ and $B(y)=(-\infty, h(y)]$. The distribution function of $Y$ is

$$
    F _ {Y}(y)=ℙ[X \leq h(y)]=F _ {X}(h(y)) .
$$

The density function is its derivative. By the chain rule we find

$$
    f _ {Y}(y)=\frac{d}{d y} F _ {X}(h(y))=f _ {X}(h(y)) \frac{d}{d y} h(y)=f _ {X}(h(y))\left\vert\frac{d}{d y} h(y)\right\vert .
$$

The last equality holds since $h(y)$ has a positive derivative.

Now suppose that $g(x)$ is monotonically decreasing with inverse function $h(y)$. Then $B(y)=[h(y), \infty)$ so

$$
    F _ {Y}(y)=ℙ[X \geq h(y)]=1-F _ {X}(h(y)) .
$$

The density function is the derivative

$$
    f _ {Y}(y)=-\frac{d}{d y} F _ {X}(h(y))=-f _ {X}(h(y)) \frac{d}{d y} h(y)=f _ {X}(h(y))\left\vert\frac{d}{d y} h(y)\right\vert .
$$

The last equality holds since $h(y)$ has a negative derivative.

**Note (addendum).** Mathematical completion: To make two-sided differentiability and global normalization completely rigorous (compare Davidson (1994, Theorem 8.12)): (1) Assume $𝒳 = (a, b) \subset ℝ$ ($-\infty \le a \lt b \le \infty$) is an *open* interval with $ℙ[X \in 𝒳] = 1$ (dropping any closed endpoints of Lebesgue measure zero), $g : 𝒳 \to 𝒴 := g(𝒳)$ is a strictly monotone bijection onto the open interval $𝒴$ whose inverse $h = g^{-1} : 𝒴 \to 𝒳$ is continuously differentiable on $𝒴$, and set $f _ {Y}(y) = 0$ outside $𝒴$. (2) In the proof, restricting events to $\lbrace X \in 𝒳\rbrace$ (since $ℙ[X \notin 𝒳] = 0$) gives $F _ {Y}(y) = F _ {X}(h(y))$ for $y \in 𝒴$ when $g$ is strictly increasing and $F _ {Y}(y) = ℙ[X \ge h(y)] = 1 - F _ {X}(h(y))$ when $g$ is strictly decreasing (using $ℙ[X = h(y)] = 0$ from `Result (2.8 point probabilities for continuous variables)` since $F _ {X}$ is continuous); continuity of $f _ {X}$ on the open interval $𝒳$ ensures via Theorem A.19 that $F _ {X}$ is classically differentiable at $h(y) \in 𝒳$ with $F' _ {X}(h(y)) = f _ {X}(h(y))$, justifying the chain rule (Theorem A.9). (3) More generally, in Lebesgue measure theory (`MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul` in Mathlib), continuity of $f _ {X}$ is unnecessary: for *any* Borel density $f _ {X} \in L^{1}(ℝ)$ vanishing outside $𝒳$ and strictly monotone $g$ with locally absolutely continuous inverse $h : 𝒴 \to 𝒳$ (in particular $h \in C^{1}(𝒴){}$), changing variables $x = h(u)$ directly yields $F _ {Y}(y) = \int _ {-\infty}^{y}f _ {X}(h(u))\vert h'(u)\vert\mathbb{1} _ {𝒴}(u)\thinspace du$ for all $y \in ℝ$, so $f _ {Y}(y) = f _ {X}(h(y))\vert h'(y)\vert\mathbb{1} _ {𝒴}(y)$ is a valid PDF.

**Note.** Before the theorem, Hansen writes the CDF as the probability of the inverse image of an interval, then differentiates separately for increasing and decreasing transformations. The following paragraph combines the cases and names the Jacobian. Section 2.11 Transformations of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 454-460; proof lines 396-436; manuscript p. 35.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L308-L376)

---

### Result (2.12 density of a squared variable)

**Depends on:** Definition 2.7, Definition 2.9

**Regime.** X has a density on the real line and Y is its square. The CDF is given for nonnegative y. No moment condition.

**Delivers.** Density of the square of a continuous random variable.

**Statement.**
If $Y=g(X)$ where $g(x)$ is not monotonic, we can (in some cases) derive the distribution of $Y$ by direct manipulations. We illustrate by focusing on the case where $g(x)=x^{2}$, $𝒳=ℝ$, and $X$ has density $f _ {X}(x)$.

$Y$ has support $𝒴 \subset[0, \infty)$. For $y \geq 0$,

$$
    \begin{aligned}
    f _ {Y}(y) & =\frac{f _ {X}(\sqrt{y})}{2 \sqrt{y}}+\frac{f _ {X}(-\sqrt{y})}{2 \sqrt{y}} \cr
    & =\frac{f _ {X}(\sqrt{y})+f _ {X}(-\sqrt{y})}{2 \sqrt{y}} .
    \end{aligned}
$$

**Proof.**

$$
    \begin{aligned}
    F _ {Y}(y) & =ℙ[Y \leq y] \cr
    & =ℙ\left[X^{2} \leq y\right] \cr
    & =ℙ[\vert X\vert \leq \sqrt{y}] \cr
    & =ℙ[-\sqrt{y} \leq X \leq \sqrt{y}] \cr
    & =ℙ[X \leq \sqrt{y}]-ℙ[X\lt-\sqrt{y}] \cr
    & =F _ {X}(\sqrt{y})-F _ {X}(-\sqrt{y}) .
    \end{aligned}
$$

We find the density by taking the derivative and applying the chain rule.

**Note (addendum).** Mathematical completion (domain at $y = 0$, $L^{1}$ justification, and general $\text{piecewise-}C^{1}$ Jacobian formula): (1) The displayed density formula divides by $2\sqrt{y}$, so it holds strictly for $y \gt 0$ (not $y = 0$ as printed in 'For $y \ge 0$'), with $f _ {Y}(y) = 0$ for $y \le 0$; since ${\lbrace0\rbrace}$ has Lebesgue measure zero and $ℙ[Y = 0] = ℙ[X = 0] = 0$, setting $f _ {Y}(0) = 0$ (or arbitrary) yields a valid PDF on $ℝ$. (2) In the proof, $ℙ[X \lt -\sqrt{y}] = F _ {X}(-\sqrt{y})$ uses continuity of $F _ {X}$ (`Result (2.8 point probabilities for continuous variables)`), and pointwise chain-rule differentiation at $y \gt 0$ holds whenever $f _ {X}$ is continuous at $\pm\sqrt{y}$ (or $\lambda$-a.e. for general $f _ {X} \in L^{1}(ℝ)$, since substituting $x = \sqrt{u}$ on $(0, \sqrt{y})$ and $x = -\sqrt{u}$ on $(-\sqrt{y}, 0)$ directly gives $F _ {Y}(y) = \int _ {-\sqrt{y}}^{\sqrt{y}}f _ {X}(x)\thinspace dx = \int _ {0}^{y}\frac{f _ {X}(\sqrt{u}) + f _ {X}(-\sqrt{u})}{2\sqrt{u}}\thinspace du$ for all $y \ge 0$). (3) *General piecewise-*$C^{1}$ *change-of-variables formula*: if $ℝ \setminus N$ ($\lambda(N) = 0$, so $ℙ[X \in N] = 0$) partitions into at most countably many pairwise disjoint open intervals $\lbrace I _ {k}\rbrace _ {k \in K}$ on each of which $g\vert _ {I _ {k}} : I _ {k} \to J _ {k} := g(I _ {k})$ is strictly monotone with $C^{1}$ inverse $h _ {k} : J _ {k} \to I _ {k}$, then for every Borel set $B \in ℬ(ℝ)$, countable additivity, Theorem 2.4 (Davidson (1994, Theorem 8.12)) on each branch, and the monotone convergence theorem applied to the partial sums of non-negative functions (Theorem A.25; Bass (2024, Theorem 7.1)) give $ℙ[g(X) \in B] = \sum _ {k \in K}\int _ {g^{-1}(B) \cap I _ {k}}f _ {X}(x)\thinspace dx = \sum _ {k \in K}\int _ {B \cap J _ {k}}f _ {X}(h _ {k}(y))\vert h' _ {k}(y)\vert\thinspace dy = \int _ {B}\left(\sum _ {k \in K}f _ {X}(h _ {k}(y))\vert h' _ {k}(y)\vert\mathbb{1} _ {J _ {k}}(y)\right)dy$, proving $f _ {Y}(y) = \sum _ {k : y \in J _ {k}}f _ {X}(h _ {k}(y))\vert h' _ {k}(y)\vert$ $\lambda$-a.e.

**Note.** Hansen expresses the CDF of the square as an interval probability and applies the chain rule in the next display. Section 2.12 Non-Monotonic Transformations. Source passage: Ch_02/Ch_02.md, lines 530-532, 547-552; proof lines 534-545; manuscript p. 36.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L378-L473)

---

### Definition 2.11

**Depends on:** Definition 2.9

**Statement.**
**Definition 2.11** If $X$ is continuously distributed with density $f(x)$ its **expectation** is defined as

$$
    𝔼[X]=\int _ {-\infty}^{\infty} x f(x) d x
$$

when the integral is convergent.

**Note (addendum).** Mathematical completion: 'When the integral is convergent' means *Lebesgue integrability*—that is, absolute convergence $𝔼\vert X\vert = \int _ {-\infty}^{\infty}\vert x\vert f(x)\thinspace dx \lt \infty$ (`MeasureTheory.Integrable` in Mathlib; Definition A.19, Definition 2.23, and companion `hansen_2022_econometrics :: Definition (2.2 expectation)`)—and *not* existence of the symmetric Cauchy principal value $\lim _ {T\to\infty}\int _ {-T}^{T}xf(x)\thinspace dx$ (for Cauchy in `Example (2.14 undefined Cauchy expectation)` and Davidson (1994, Example 9.5), the symmetric principal value is ${0}$ by oddness even though $\int _ {-\infty}^{\infty}\vert x\vert f(x)\thinspace dx = \infty$ and $𝔼[X]$ is undefined). More generally, for *any* nonnegative random variable $X \ge 0$ and $r \gt 0$, writing $X^{r} = \int _ {0}^{\infty}r t^{r-1}\mathbb{1} _ {\lbrace X \gt t\rbrace}\thinspace dt$ and applying Tonelli's theorem on $S \times (0, \infty)$ yields the Fubini tail-integral identity $𝔼[X^{r}] = \int _ {0}^{\infty}r t^{r-1}ℙ[X \gt t]\thinspace dt = \int _ {0}^{\infty}r t^{r-1}(1 - F(t))\thinspace dt \in [0, \infty]$ (Bass (2024, Proposition 21.4) and Davidson (1994, Theorem 9.14)); for signed $X$ with $𝔼\vert X\vert \lt \infty$, decomposing $X = X^{+} - X^{-}$ and noting $ℙ[X^{-} \gt u] = F((-u)-) = F(-u)$ Lebesgue-a.e. gives $𝔼[X] = \int _ {0}^{\infty}(1 - F(t))\thinspace dt - \int _ {-\infty}^{0}F(t)\thinspace dt$ (companion `hansen_2022_econometrics :: Result (Expectation Equality B.26)`).

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 569-575; manuscript p. 37.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition 2.12

**Depends on:** Definition 2.9, Definition 2.11

**Statement.**
**Definition 2.12** If $X$ has density $f(x)$ then the expected value of $g(X)$ is

$$
    𝔼[g(X)]=\int _ {-\infty}^{\infty} g(x) f(x) d x.
$$

**Note (addendum).** Mathematical completion: Requires $g : ℝ \to ℝ$ to be Borel measurable and *absolutely integrable* against $f$, $𝔼\vert g(X)\vert = \int _ {-\infty}^{\infty}\vert g(x)\vert f(x)\thinspace dx \lt \infty$ (omitted in the printed statement; symmetric principal-value cancellation $\lim _ {T\to\infty}\int _ {-T}^{T}g(x)f(x)\thinspace dx$ when $𝔼\vert g(X)\vert = \infty$ does not define $𝔼[g(X)]$, as in Davidson (1994, Example 9.5)). Moreover, since $Y = g(X)$ may be discrete, continuous, or mixed even when $X$ has a density (e.g., $g(x) = \min(x, c)$ in Section 2.22), Definition 2.12 is the continuous Law of the Unconscious Statistician (`MeasureTheory.integral_map` in Mathlib; Bass (2024, Proposition 21.3), Davidson (1994, Theorem 9.6), and companion `hansen_2022_econometrics :: Definition (2.2 expectation)`), whose consistency with the intrinsic expectation of $Y = g(X)$ (Definition 2.23) follows by the standard measure-theoretic machine: for $g = \mathbb{1} _ {B}$ ($B \in ℬ(ℝ){}$), $𝔼[\mathbb{1} _ {B}(X)] = ℙ[X \in B] = \int _ {ℝ}\mathbb{1} _ {B}(x)f(x)\thinspace dx$; linearity (Bass (2024, Theorem 7.4)) extends this to nonnegative simple functions, the monotone convergence theorem (Theorem A.25; Bass (2024, Theorem 7.1)) extends it to all Borel $g \ge 0$, and decomposing $g = g^{+} - g^{-}$ yields the general integrable case.

**Note.** Section 2.13 Expectation of Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 603-607; manuscript p. 38.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

[Next part](part_02.md)
