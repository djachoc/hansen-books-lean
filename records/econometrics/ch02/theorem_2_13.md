[Econometrics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.13

**Depends on:** none

**Regime.** Arbitrary joint distribution with E&#124;Y&#124; finite.

**Delivers.** Existence of conditional expectation and uniqueness up to sets of probability zero.

**Statement.**
**Theorem 2.13 Existence of the Conditional Expectation**
If $𝔼\vert Y\vert\lt\infty$ then there exists a function $m(x)$ such that for all sets $𝒳$ for which $ℙ[X \in 𝒳]$ is defined,

$$
    𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y]=𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace m(X)] . \qquad (2.57)
$$

The function $m(X)$ is almost everywhere unique, in the sense that if $h(x)$ satisfies (2.57), then there is a set $S$ such that $ℙ[S]=1$ and $m(x)=h(x)$ for $x \in S$. The function $m(x)$ is called the **conditional expectation** and is written $m(x)=𝔼[Y \mid X=x]$.

See, for example, Ash (1972), Theorem 6.3.3.

**Proof.** Not proved in source. The book says: "See, for example, Ash (1972), Theorem 6.3.3."

**Note (addendum).** Mathematical completion (exact Borel measurability domains and self-contained Radon–Nikodym proof): First, make all domains explicit for Lean 4 / `Mathlib` (`MeasureTheory.condExp` + Doob–Dynkin factorization; Ash (1972, Theorem 6.3.3), Bass (2024, Theorem 13.4), Davidson (1994, Theorem 10.5), `hansen_2022_probabilitystatistics :: Theorem 4.26`): on $(\Omega, ℱ, ℙ)$ with $Y : (\Omega, ℱ) \to (ℝ, ℬ(ℝ))$ satisfying $𝔼\vert Y\vert \lt \infty$ (necessary, since taking $𝒳 = ℝ^{k}$ in (2.57) requires $𝔼[Y]$ to exist, failing for $Y \sim \mathrm{Cauchy}(0, 1){}$) and $X : (\Omega, ℱ) \to (ℝ^{k}, ℬ(ℝ^{k}))$, the family of sets $𝒳$ in (2.57) is the Borel $\sigma$-algebra $ℬ(ℝ^{k})$, $m : ℝ^{k} \to ℝ$ (and any competing $h : ℝ^{k} \to ℝ$) is required to be $ℬ(ℝ^{k})$-measurable with $m(X) \in L^{1}(ℙ)$, and in the uniqueness statement $S \in ℬ(ℝ^{k})$ is a Borel subset of $ℝ^{k}$ satisfying $ℙ[X \in S] = ℙ _ {X}(S) = 1$ (abbreviated as $ℙ[S] = 1$ in the text; also note a minor typo in "The function $m(X)$ is almost everywhere unique": read $m(x)$ on $ℝ^{k}$ modulo $ℙ _ {X}$-null sets, or $m(X)$ on $\Omega$ modulo $ℙ$-null sets). *Self-contained proof*: Decompose $Y = Y^{+} - Y^{-}$ with $Y^{\pm} := \max(\pm Y, 0) \ge 0$ and $𝔼[Y^{+}] + 𝔼[Y^{-}] = 𝔼\vert Y\vert \lt \infty$. On $(ℝ^{k}, ℬ(ℝ^{k}))$, define the pushforward probability measure $ℙ _ {X}(𝒳) := ℙ[X \in 𝒳]$ and set functions $\nu^{\pm}(𝒳) := 𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y^{\pm}] \in [0, 𝔼[Y^{\pm}]]$. For any countable disjoint sequence $\lbrace 𝒳 _ {n}\rbrace _ {n=1}^{\infty} \subset ℬ(ℝ^{k})$, $\sum _ {n=1}^{N} \mathbb{1}\lbrace X \in 𝒳 _ {n}\rbrace Y^{\pm} \uparrow \mathbb{1}\lbrace X \in \bigsqcup _ {n=1}^{\infty} 𝒳 _ {n}\rbrace Y^{\pm}$, so the Monotone Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.25`) establishes countable additivity, making $\nu^{+}$ and $\nu^{-}$ finite nonnegative Borel measures on $(ℝ^{k}, ℬ(ℝ^{k}))$. Whenever $ℙ _ {X}(𝒳) = 0$, $\mathbb{1}\lbrace X \in 𝒳\rbrace = 0$ $ℙ$-a.s. and hence $\mathbb{1}\lbrace X \in 𝒳\rbrace Y^{\pm} = 0$ $ℙ$-a.s., giving $\nu^{\pm}(𝒳) = 0$; thus $\nu^{+} \ll ℙ _ {X}$ and $\nu^{-} \ll ℙ _ {X}$. By the Radon–Nikodym theorem (Bass (2024, Theorem 13.4); Ash (1972, Theorem 2.2.2)), there exist nonnegative $ℬ(ℝ^{k})$-measurable functions $m^{+}, m^{-} \in L^{1}(ℝ^{k}, ℬ(ℝ^{k}), ℙ _ {X})$ (real-valued everywhere after setting $m^{\pm} := 0$ on the $ℙ _ {X}$-null set $\lbrace m^{+} = \infty\rbrace \cup \lbrace m^{-} = \infty\rbrace$) such that $\nu^{\pm}(𝒳) = \int _ {𝒳} m^{\pm}(x)\thinspace dℙ _ {X}(x) = 𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace m^{\pm}(X)]$ for all $𝒳 \in ℬ(ℝ^{k})$. Setting $m(x) := m^{+}(x) - m^{-}(x)$ yields a $ℬ(ℝ^{k})$-measurable function with $𝔼\vert m(X)\vert \le 𝔼[m^{+}(X)] + 𝔼[m^{-}(X)] = 𝔼\vert Y\vert \lt \infty$ satisfying $𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace Y] = \nu^{+}(𝒳) - \nu^{-}(𝒳) = 𝔼[\mathbb{1}\lbrace X \in 𝒳\rbrace m(X)]$ for all $𝒳 \in ℬ(ℝ^{k})$. For uniqueness, if $h : ℝ^{k} \to ℝ$ is $ℬ(ℝ^{k})$-measurable with $𝔼\vert h(X)\vert \lt \infty$ and satisfies (2.57), then on $𝒳 _ {+} := \lbrace x \in ℝ^{k} : m(x) \gt h(x)\rbrace \in ℬ(ℝ^{k})$ we have $\int _ {𝒳 _ {+}} (m(x) - h(x))\thinspace dℙ _ {X}(x) = 𝔼[\mathbb{1}\lbrace X \in 𝒳 _ {+}\rbrace(m(X) - h(X))] = 0$ with $m - h \gt 0$ on $𝒳 _ {+}$, forcing $ℙ _ {X}(𝒳 _ {+}) = 0$ (since $𝒳 _ {+} = \bigcup _ {n=1}^{\infty}\lbrace m - h \ge 1/n\rbrace$ and $n^{-1}ℙ _ {X}(\lbrace m - h \ge 1/n\rbrace) \le 0$); symmetrically $ℙ _ {X}(\lbrace m \lt h\rbrace) = 0$, so $S := \lbrace x \in ℝ^{k} : m(x) = h(x)\rbrace \in ℬ(ℝ^{k})$ satisfies $ℙ[X \in S] = ℙ _ {X}(S) = 1$.

**Note.** Section 2.31 Existence and Uniqueness of the Conditional Expectation. Source passage: Ch_02/Ch_02.md, lines 1837-1846; manuscript p. 54.

**Note (references).** (1) Ash, Robert B. (1972): *Real Analysis and Probability*, Academic Press. · [DOI 10.1016/C2013-0-06164-6](https://doi.org/10.1016/C2013-0-06164-6) (2) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LinearProjectionAndCIA.lean#L2589-L2632)
