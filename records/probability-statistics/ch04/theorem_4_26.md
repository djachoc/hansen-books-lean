[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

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
