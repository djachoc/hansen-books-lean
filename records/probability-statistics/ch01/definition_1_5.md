[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Definition 1.5

**Depends on:** Definition 1.2, Definition 1.6

**Statement.**
**Definition 1.5** A **probability function** $ℙ$ is a function from a sigma field $ℬ$ to the real line which satisfies the Axioms of Probability.

**Note (addendum).** Mathematical completion: In measure-theoretic probability (`MeasureTheory.MeasureSpace` and `MeasureTheory.IsProbabilityMeasure` in `Mathlib`; Kolmogorov (1933); Bass (2024, Definition 3.1); Davidson (1994, Definition 7.1)), a **probability space** is an ordered triple $(S, ℬ, ℙ)$ where $S \ne \varnothing$ is the sample space, $ℬ \subseteq 𝒫(S)$ is a sigma field on $S$ (Definition 1.6), and $ℙ : ℬ \to [0, 1]$ satisfies axioms 1–3 of Definition 1.2 for all $A, A _ {j} \in ℬ$. Closure of $ℬ$ under complements and countable unions guarantees $S = \varnothing^{c} \in ℬ$ and $\bigcup _ {j=1}^{\infty} A _ {j} \in ℬ$ whenever $A _ {1}, A _ {2}, \dots \in ℬ$, so axioms 2 and 3 of Definition 1.2 are well-typed even when $ℬ \subsetneq 𝒫(S)$ excludes non-measurable sets (Vitali (1905); Bass (2024, Theorem 4.16)). Moreover, by Carathéodory's extension theorem (Bass (2024, Theorem 4.17)) and Dynkin's $\pi\text{-}\lambda$ uniqueness theorem (Davidson (1994, Theorem 1.27); Davidson (1994, Theorem 3.13)), a countably additive pre-probability on an algebra generating $ℬ$ extends uniquely to $ℬ$, and any two probability measures on $(S, ℬ)$ agreeing on an intersection-closed generator ($\pi$-system) $𝒞$ with $\sigma(𝒞) = ℬ$ coincide on all of $ℬ$ (for instance, $𝒞 = \lbrace(-\infty, y] : y \in ℝ\rbrace$ on $(ℝ, ℬ(ℝ))$, so a cumulative distribution function uniquely determines the Borel probability law; cf. `hansen_2022_econometrics :: Definition (2.2 probability distribution)`).

**Note.** Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 585-585; manuscript p. 16.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Kolmogoroff, Andrei N. (1933): *Grundbegriffe der Wahrscheinlichkeitsrechnung*, Springer. · [DOI 10.1007/978-3-642-49888-6](https://doi.org/10.1007/978-3-642-49888-6) (5) Vitali, Giuseppe (1905): *Sul problema della misura dei gruppi di punti di una retta*, Tipografia Gamberini e Parmeggiani, Bologna. · No DOI, ISBN or JSTOR identifier found.
