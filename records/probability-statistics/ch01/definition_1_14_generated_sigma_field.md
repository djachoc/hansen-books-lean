[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Definition (1.14 generated sigma field)

**Depends on:** Definition 1.6

**Statement.**
A sigma-field can be **generated** from a finite collection of events by taking all unions, intersections, and complements.

**Note (addendum).** The book describes generation for a finite collection only, and the closing paragraph of Section 1.14 says that with an infinite number of events “it may not be possible to generate a sigma field through set operations”. This should not be read as saying that a generated sigma field may fail to exist: every collection of subsets of $S$, finite or infinite, generates a sigma field, namely the smallest sigma field containing it (the intersection of all sigma fields that contain the collection). Definition 1.7 is an instance, with the infinitely many open intervals as the generating collection.

**Note (addendum).** Mathematical completion: Complementing the addendum that *every* collection $𝒢 \subseteq 𝒫(S)$ (finite or infinite) generates a unique smallest sigma field $\sigma(𝒢) := \bigcap\lbrace ℱ \subseteq 𝒫(S) : ℱ \text{ is a sigma field on } S \text{ and } 𝒢 \subseteq ℱ\rbrace$ (`MeasurableSpace.generateFrom` in `Mathlib`; Bass (2024, Lemma 2.7)), when $𝒢 = \lbrace E _ {1}, \dots, E _ {m}\rbrace \subseteq 𝒫(S)$ is finite, finitary unions, intersections, and complements do suffice to construct $\sigma(𝒢)$ explicitly (Bass (2024, Example 2.6); Davidson (1994, Theorem 1.20)): for each $\varepsilon = (\varepsilon _ {1}, \dots, \varepsilon _ {m}) \in \lbrace0, 1\rbrace^{m}$, define the intersection atom $C _ {\varepsilon} := \bigcap _ {k=1}^{m} E _ {k}^{\varepsilon _ {k}}$ where $E _ {k}^{1} := E _ {k}$ and $E _ {k}^{0} := S \setminus E _ {k}$. Distinct $\varepsilon \ne \varepsilon^{\prime}$ disagree at some coordinate $k$, so $C _ {\varepsilon} \cap C _ {\varepsilon^{\prime}} = \varnothing$, and every $\omega \in S$ belongs to $C _ {(\mathbb{1} _ {E _ {1}}(\omega), \dots, \mathbb{1} _ {E _ {m}}(\omega))}$; thus the $r \le 2^{m}$ nonempty atoms partition $S$, each $E _ {k} = \bigcup _ {\varepsilon : \varepsilon _ {k}=1} C _ {\varepsilon}$, and $\sigma(𝒢)$ consists of all $2^{r} \le 2^{2^{m}}$ unions of subcollections of these nonempty atoms (with the empty union equal to $\varnothing$), where every countable union automatically reduces to a finite union (whereas any infinite sigma field has uncountable cardinality $\ge 2^{\aleph _ {0}}$ by Davidson (1994, Theorem 1.20)).

**Note.** Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 603-603; manuscript p. 17.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
