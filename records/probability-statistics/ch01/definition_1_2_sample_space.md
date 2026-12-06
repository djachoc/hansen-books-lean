[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Definition (1.2 sample space)

**Depends on:** Definition (1.2 outcome)

**Statement.**
The **sample space** $S$ is the set of all possible outcomes. In a coin flip the sample space is $S=\lbrace H, T\rbrace$. If two coins are flipped the sample space is $S=\lbrace H H, H T, T H, T T\rbrace$.

**Note (addendum).** Mathematical completion: In Kolmogorov's axiomatization (Kolmogorov (1933); Davidson (1994, Definition 7.1); `MeasureTheory.MeasureSpace` and `MeasureTheory.IsProbabilityMeasure` in `Mathlib`), the sample space $S$ must be nonempty ($S \ne \varnothing$). Indeed, if $S = \varnothing$, then axiom 2 of Definition 1.2 would assign $ℙ[\varnothing] = ℙ[S] = 1$, whereas applying axiom 3 of Definition 1.2 to the pairwise disjoint sequence $A _ {j} = \varnothing$ ($j \ge 1$, with $\bigcup _ {j=1}^{\infty} A _ {j} = \varnothing$) forces $ℙ[\varnothing] = \sum _ {j=1}^{\infty} ℙ[\varnothing]$, so $ℙ[\varnothing] = 0 \ne 1$, a contradiction.

**Note.** Section 1.2 Outcomes and Events. Source passage: Ch_01/Ch_01.md, lines 23-23; manuscript p. 1.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Kolmogoroff, Andrei N. (1933): *Grundbegriffe der Wahrscheinlichkeitsrechnung*, Springer. · [DOI 10.1007/978-3-642-49888-6](https://doi.org/10.1007/978-3-642-49888-6)
