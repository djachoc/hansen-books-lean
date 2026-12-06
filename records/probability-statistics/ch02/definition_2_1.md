[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.1

**Depends on:** none

**Statement.**
**Definition 2.1** A **random variable** is a real-valued outcome; a function from the sample space $S$ to the real line $ℝ$.

**Note (addendum).** Mathematical completion: On a probability space $(S, ℬ, ℙ)$ (Definition 1.5, Definition 1.6), a function $X : S \to ℝ$ is a random variable only if it is $(ℬ, ℬ(ℝ))$-measurable (`Measurable X` in Mathlib; see Bass (2024, Definition 5.1) and Bass (2024, Proposition 5.11)), meaning $X^{-1}(B) = \lbrace\omega \in S : X(\omega) \in B\rbrace \in ℬ$ for every Borel set $B \in ℬ(ℝ)$ (Definition 1.7), so that pushforward event probabilities $ℙ _ {X}(B) := ℙ[X \in B]$ (`Measure.map X P` in Mathlib) are well-defined (for example, on $S = \lbrace0, 1\rbrace$ with the trivial sigma field $ℬ = \lbrace\varnothing, S\rbrace$, $X(\omega) = \omega$ is not a random variable because $\lbrace X \le 0\rbrace = \lbrace0\rbrace \notin ℬ$). By Bass (2024, Proposition 5.5), $X$ is Borel measurable if and only if $\lbrace X \le x\rbrace = X^{-1}((-\infty, x]) \in ℬ$ for every $x \in ℝ$: necessity is immediate since $(-\infty, x] \in ℬ(ℝ)$, and sufficiency holds because $𝒢 := \lbrace B \subset ℝ : X^{-1}(B) \in ℬ\rbrace$ is a sigma field (since preimages commute with complements and countable unions) containing all rays $(-\infty, x]$, hence all half-open intervals $(a, b] = (-\infty, b] \setminus (-\infty, a]$ and open intervals $(a, b) = \bigcup _ {n=1}^{\infty}(a, b - 1/n]$, whence $ℬ(ℝ) \subset 𝒢$.

**Note.** Section 2.2 Random Variables. Source passage: Ch_02/Ch_02.md, lines 15-15; manuscript p. 22.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.
