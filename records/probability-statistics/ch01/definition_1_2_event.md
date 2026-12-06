[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Definition (1.2 event)

**Depends on:** Definition (1.2 sample space)

**Statement.**
An **event** $A$ is a subset of outcomes in $S$. An example event from the roll of a die is $A=\lbrace1,2\rbrace$.

**Note (addendum).** Mathematical completion: Treating every subset $A \subseteq S$ (every member of the power set $𝒫(S){}$) as an event suffices whenever $S$ is finite or countably infinite, where any nonnegative weights summing to ${1}$ define a purely atomic probability measure $ℙ[A] = \sum _ {\omega \in A} ℙ[\lbrace\omega\rbrace]$ on all of $𝒫(S)$ (Bass (2024, Example 3.3); conversely, on any probability space at most countably many singletons can have positive probability by Davidson (1994, Theorem 7.4)). On uncountable sample spaces, however, $𝒫(S)$ is too large to carry natural geometrically invariant laws: on $S = [0, 1]$, under the Axiom of Choice no countably additive translation-invariant (uniform) probability measure exists on all of $𝒫([0, 1])$ because of non-measurable Vitali sets (Vitali (1905); Bass (2024, Theorem 4.16); Davidson (1994, Theorem 3.17)), so measure-theoretic probability restricts events to a sigma field $ℬ \subseteq 𝒫(S)$ (Definition 1.5 and Definition 1.6).

**Note.** Section 1.2 Outcomes and Events. Source passage: Ch_01/Ch_01.md, lines 25-25; manuscript p. 1.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Vitali, Giuseppe (1905): *Sul problema della misura dei gruppi di punti di una retta*, Tipografia Gamberini e Parmeggiani, Bologna. · No DOI, ISBN or JSTOR identifier found.
