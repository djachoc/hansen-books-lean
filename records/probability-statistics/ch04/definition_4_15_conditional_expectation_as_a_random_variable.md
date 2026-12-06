[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.15 conditional expectation as a random variable)

**Depends on:** Definition 4.14

**Statement.**
The function $m(x)=𝔼[Y \mid X=x]$ is not random. Rather, it is a feature of the joint distribution. Sometimes, however, it is useful to treat the conditional expectation as a random variable. To do so, we evaluate the function $m(x)$ at the random variable $X$. This is $m(X)=𝔼[Y \mid X]$. This is a random variable, a transformation of $X$.

**Note (addendum).** Mathematical completion: In measure-theoretic probability (`MeasureTheory.condExp` in `Mathlib`; Bass (2024, Definition (conditional expectation)), Bass (2024, Proposition 21.22), Davidson (1994, Theorem 10.5)), for any $Y \in L^{1}(\Omega, ℱ, ℙ)$ ($𝔼\vert Y\vert \lt \infty$) and measurable random vector $X : (\Omega, ℱ) \to (ℝ^{m _ {X}}, ℬ(ℝ^{m _ {X}}))$, the conditional expectation $𝔼[Y \mid X] := 𝔼[Y \mid \sigma(X)]$ is defined directly (without assuming discrete PMFs or continuous densities) as the $ℙ$-almost surely unique $\sigma(X)$-measurable integrable random variable satisfying $𝔼[\mathbb{1} _ {E}𝔼[Y \mid X]] = 𝔼[\mathbb{1} _ {E}Y]$ for all $E \in \sigma(X)$. By the Doob–Dynkin measurable factorization theorem (`MeasureTheory.StronglyMeasurable.exists_eq_measurable_comp` in `Mathlib`; Kallenberg (2021, Lemma 1.14)), $\sigma(X)$-measurability of $𝔼[Y \mid X]$ is equivalent to $𝔼[Y \mid X] = m(X)$ for a Borel-measurable conditional expectation function $m : ℝ^{m _ {X}} \to ℝ$ that is unique $ℙ _ {X}$-almost everywhere (`Theorem 4.26`; `hansen_2022_econometrics :: Definition (2.5 conditional expectation function)` and `hansen_2022_econometrics :: Theorem 2.13`), and the CEF error $e := Y - m(X)$ satisfies $𝔼[e \mid X] = 0$ $ℙ$-a.s. (`hansen_2022_econometrics :: Definition (2.8 CEF error)` and `hansen_2022_econometrics :: Theorem 2.4`).

**Note.** Section 4.15 Law of Iterated Expectations. Source passage: Ch_04/Ch_04.md, lines 840-840; manuscript p. 96.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Kallenberg, Olav (2021): *Foundations of Modern Probability*, Third Edition, Springer. · [DOI 10.1007/978-3-030-61871-1](https://doi.org/10.1007/978-3-030-61871-1)
