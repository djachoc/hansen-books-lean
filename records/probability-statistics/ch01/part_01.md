[Probability and Statistics: records](../README.md) / [`ch01`](../ch01.md) / part 1 of 2

### Definition (1.1 uncertainty variability and randomness)

**Depends on:** none

**Statement.**
Probability is used to model uncertainty, variability, and randomness. When we say that something is uncertain we mean that the outcome is unknown. For example, how many students will there be in next year's Ph.D. entering class at your university? By variability we mean that the outcome is not the same across all occurrences. For example, the number of Ph.D. students fluctuate from year to year. By randomness we mean that the variability has some sort of pattern. For example, the number of Ph.D. students may fluctuate between 20 and 30, with 25 more likely than either 20 or 30. Probability gives us a mathematical language to describe uncertainty, variability, and randomness.

**Note.** Section 1.1 Introduction. Source passage: Ch_01/Ch_01.md, lines 9-9; manuscript p. 1.

---

### Definition (1.2 outcome)

**Depends on:** none

**Statement.**
An **outcome** is a specific result. For example, in a coin flip an outcome is either H or T. If two coins are flipped in sequence may write an outcome as HT for a head and then a tails. A roll of a six-sided die has the six outcomes \{1,2,3,4,5,6\}.

**Note.** Section 1.2 Outcomes and Events. Source passage: Ch_01/Ch_01.md, lines 21-21; manuscript p. 1.

---

### Definition (1.2 sample space)

**Depends on:** Definition (1.2 outcome)

**Statement.**
The **sample space** $S$ is the set of all possible outcomes. In a coin flip the sample space is $S=\lbrace H, T\rbrace$. If two coins are flipped the sample space is $S=\lbrace H H, H T, T H, T T\rbrace$.

**Note (addendum).** Mathematical completion: In Kolmogorov's axiomatization (Kolmogorov (1933); Davidson (1994, Definition 7.1); `MeasureTheory.MeasureSpace` and `MeasureTheory.IsProbabilityMeasure` in `Mathlib`), the sample space $S$ must be nonempty ($S \ne \varnothing$). Indeed, if $S = \varnothing$, then axiom 2 of Definition 1.2 would assign $ℙ[\varnothing] = ℙ[S] = 1$, whereas applying axiom 3 of Definition 1.2 to the pairwise disjoint sequence $A _ {j} = \varnothing$ ($j \ge 1$, with $\bigcup _ {j=1}^{\infty} A _ {j} = \varnothing$) forces $ℙ[\varnothing] = \sum _ {j=1}^{\infty} ℙ[\varnothing]$, so $ℙ[\varnothing] = 0 \ne 1$, a contradiction.

**Note.** Section 1.2 Outcomes and Events. Source passage: Ch_01/Ch_01.md, lines 23-23; manuscript p. 1.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Kolmogoroff, Andrei N. (1933): *Grundbegriffe der Wahrscheinlichkeitsrechnung*, Springer. · [DOI 10.1007/978-3-642-49888-6](https://doi.org/10.1007/978-3-642-49888-6)

---

### Definition (1.2 event)

**Depends on:** Definition (1.2 sample space)

**Statement.**
An **event** $A$ is a subset of outcomes in $S$. An example event from the roll of a die is $A=\lbrace1,2\rbrace$.

**Note (addendum).** Mathematical completion: Treating every subset $A \subseteq S$ (every member of the power set $𝒫(S){}$) as an event suffices whenever $S$ is finite or countably infinite, where any nonnegative weights summing to ${1}$ define a purely atomic probability measure $ℙ[A] = \sum _ {\omega \in A} ℙ[\lbrace\omega\rbrace]$ on all of $𝒫(S)$ (Bass (2024, Example 3.3); conversely, on any probability space at most countably many singletons can have positive probability by Davidson (1994, Theorem 7.4)). On uncountable sample spaces, however, $𝒫(S)$ is too large to carry natural geometrically invariant laws: on $S = [0, 1]$, under the Axiom of Choice no countably additive translation-invariant (uniform) probability measure exists on all of $𝒫([0, 1])$ because of non-measurable Vitali sets (Vitali (1905); Bass (2024, Theorem 4.16); Davidson (1994, Theorem 3.17)), so measure-theoretic probability restricts events to a sigma field $ℬ \subseteq 𝒫(S)$ (Definition 1.5 and Definition 1.6).

**Note.** Section 1.2 Outcomes and Events. Source passage: Ch_01/Ch_01.md, lines 25-25; manuscript p. 1.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Vitali, Giuseppe (1905): *Sul problema della misura dei gruppi di punti di una retta*, Tipografia Gamberini e Parmeggiani, Bologna. · No DOI, ISBN or JSTOR identifier found.

---

### Definition 1.1

**Depends on:** Definition (1.2 sample space), Definition (1.2 event)

**Statement.**
**Definition 1.1** For events $A$ and $B$

1. $A$ is a **subset** of $B$, written $A \subset B$, if every element of $A$ is an element of $B$.
2. The event with no outcomes $\varnothing=\lbrace \rbrace$ is called the **null** or **empty set**.
3. The **union** $A \cup B$ is the collection of all outcomes that are in either $A$ **or** $B$ (or both).
4. The **intersection** $A \cap B$ is the collection of elements that are in both $A$ **and** $B$.
5. The **complement** $A^{c}$ of $A$ are all outcomes in $S$ which are not in $A$.
6. The events $A$ and $B$ are **disjoint** if they have no outcomes in common: $A \cap B=\varnothing$.
7. The events $A _ {1}, A _ {2}, \ldots$ are a **partition** of $S$ if they are mutually disjoint and their union is $S$.

**Note (addendum).** Mathematical completion: Four set-theoretic conventions matter for Lean 4 (`Set` in `Mathlib`) formalization (cf. Davidson (1994, Theorem 1.1)): (1) in part 1, $A \subset B$ denotes weak (non-strict) inclusion ($A \subseteq B$, allowing $A = B$), as required in part 4 of Theorem 1.2 and Exercise 1.8; (2) in part 5, the complement $A^{c} = S \setminus A = \lbrace\omega \in S : \omega \notin A\rbrace$ is relative to the ambient sample space $S$, satisfying $(A^{c})^{c} = A$ and De Morgan's laws $(\bigcup _ {i \in I} A _ {i})^{c} = \bigcap _ {i \in I} A _ {i}^{c}$ and $(\bigcap _ {i \in I} A _ {i})^{c} = \bigcup _ {i \in I} A _ {i}^{c}$ (Davidson (1994, Theorem 1.1)); (3) in part 7, \"mutually disjoint\" means pairwise disjoint (`Set.PairwiseDisjoint`: $A _ {i} \cap A _ {j} = \varnothing$ for all $i \ne j$, strictly stronger for $\vert I\vert \ge 3$ than $\bigcap _ {i \in I} A _ {i} = \varnothing$, as $A _ {1} = \lbrace1, 2\rbrace$, $A _ {2} = \lbrace2, 3\rbrace$, $A _ {3} = \lbrace1, 3\rbrace$ have $A _ {1} \cap A _ {2} \cap A _ {3} = \varnothing$ yet no pair is disjoint); and (4) throughout Chapter 1 a partition $\lbrace A _ {i}\rbrace _ {i \in I}$ of $S$ may be indexed either by a finite set $I = \lbrace1, \dots, K\rbrace$ or by $I = ℕ$ with $\bigcup _ {i \in I} A _ {i} = S$.

**Note.** Section 1.2 Outcomes and Events. Source passage: Ch_01/Ch_01.md, lines 36-44; manuscript p. 2.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Theorem 1.1

**Depends on:** Definition 1.1

**Regime.** Deterministic set algebra for an event and a partition of its sample space.

**Delivers.** Disjoint decomposition of an event by the cells of a partition.

**Statement.**
**Theorem 1.1 Partitioning Theorem**. If $\left\lbrace B _ {1}, B _ {2}, \cdots\right\rbrace$ is a partition of $S$, then for any event $A$,

$$
    A=\bigcup _ {i=1}^{\infty}\left(A \cap B _ {i}\right) .
$$

The sets $\left(A \cap B _ {i}\right)$ are mutually disjoint.

**Proof.**
Take an outcome $\omega$ in $A$. Since $\left\lbrace B _ {1}, B _ {2}, \cdots\right\rbrace$ is a partition of $S$ it follows that $\omega \in B _ {i}$ for some $i$. Thus $\omega \in A _ {i} \subset \bigcup _ {i=1}^{\infty} A _ {i}$. This shows that every element in $A$ is an element of $\bigcup _ {i=1}^{\infty} A _ {i}$.

Now take an outcome $\omega$ in $\bigcup _ {i=1}^{\infty} A _ {i}$. Thus $\omega \in A _ {i}=\left(A \cap B _ {i}\right)$ for some $i$. This implies $\omega \in A$. This shows that every element in $\bigcup _ {i=1}^{\infty} A _ {i}$ is an element of $A$.

Set $A _ {i}=\left(A \cap B _ {i}\right)$. For $i \neq j, A _ {i} \cap A _ {j}=\left(A \cap B _ {i}\right) \cap\left(A \cap B _ {j}\right)=A \cap\left(B _ {i} \cap B _ {j}\right)=\varnothing$ since $B _ {i}$ are mutually disjoint. Thus $A _ {i}$ are mutually disjoint.

**Note (addendum).** Mathematical completion: In the first paragraph of the printed proof, read $A _ {i} := A \cap B _ {i}$ (defined explicitly in the second and third paragraphs) and note that $\omega \in A$ implies $\omega \in S = \bigcup _ {i \in I} B _ {i}$ because $A \subseteq S$. Set-theoretically (`Set.inter_iUnion` and `Set.PairwiseDisjoint` in `Mathlib`; Davidson (1994, Theorem 1.1)), distributivity of intersection over arbitrary unions gives $A = A \cap S = A \cap (\bigcup _ {i \in I} B _ {i}) = \bigcup _ {i \in I} (A \cap B _ {i})$ and associativity/commutativity give $(A \cap B _ {i}) \cap (A \cap B _ {j}) = A \cap (B _ {i} \cap B _ {j}) = A \cap \varnothing = \varnothing$ for all $i \ne j$, valid for any finite, countably infinite, or uncountable index set $I$. When $(S, ℬ)$ is a measurable space (Definition 1.6) with $A \in ℬ$ and $\lbrace B _ {i}\rbrace _ {i \in I} \subseteq ℬ$ is a finite or countable measurable partition of $S$, De Morgan's law ensures each cell $A \cap B _ {i} = (A^{c} \cup B _ {i}^{c})^{c}$ belongs to $ℬ$, licensing axiom 3 of Definition 1.2.

**Note.** Section 1.2 Outcomes and Events. Source passage: Ch_01/Ch_01.md, lines 48-54; proof lines 614-618; manuscript p. 2.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L28-L37)

---

### Definition 1.2

**Depends on:** Definition 1.1

**Statement.**
**Definition 1.2** A function $ℙ$ which assigns a numerical value to $\text{events}{ }^{1}$ is called a **probability function** if it satisfies the following **Axioms of Probability**:

1. $ℙ[A] \geq 0$.
2. $ℙ[S]=1$.
3. If $A _ {1}, A _ {2}, \ldots$ are disjoint then $ℙ\left[\bigcup _ {j=1}^{\infty} A _ {j}\right]=\sum _ {j=1}^{\infty} ℙ\left[A _ {j}\right]$.

**Note (addendum).** Mathematical completion: Rigorously (`MeasureTheory.Measure` and `MeasureTheory.IsProbabilityMeasure` in `Mathlib`; Kolmogorov (1933); Bass (2024, Definition 3.1); Davidson (1994, Definition 7.1)), $ℙ : ℬ \to [0, 1]$ is defined on a sigma field $ℬ \subseteq 𝒫(S)$ over $S \ne \varnothing$ (Definition 1.5 and Definition 1.6), and in axiom 3 \"disjoint\" means pairwise disjoint ($A _ {i} \cap A _ {j} = \varnothing$ for $i \ne j$); because $ℙ[A _ {j}] \ge 0$ and $ℙ[S] = 1 \lt \infty$, the series $\sum _ {j=1}^{\infty} ℙ[A _ {j}]$ converges absolutely and unconditionally in $[0, 1]$ under every bijection of $ℕ$. Finite additivity $ℙ[\bigcup _ {j=1}^{m} A _ {j}] = \sum _ {j=1}^{m} ℙ[A _ {j}]$ follows from axiom 3 by setting $A _ {j} = \varnothing$ for $j \gt m$ once $ℙ[\varnothing] = 0$ is proved directly from axiom 3, whereas **finite additivity is strictly weaker than countable $\sigma$-additivity**: on $S = ℕ$, let $𝒜 := \lbrace A \subseteq ℕ : A \text{ finite or } ℕ \setminus A \text{ finite}\rbrace$ be the finite–cofinite algebra (Bass (2024, Definition 2.1)) and set $\mu(A) := 0$ if $A$ is finite and $\mu(A) := 1$ if $ℕ \setminus A$ is finite (which extends along any nonprincipal ultrafilter on $ℕ$ to a ${\lbrace0, 1\rbrace}$-valued finitely additive probability charge on all of $𝒫(ℕ){}$); for disjoint $A, B \in 𝒜$, at most one is cofinite since $B \subseteq ℕ \setminus A$, so $\mu(A \cup B) = \mu(A) + \mu(B)$ and $\mu(ℕ) = 1$, yet the pairwise disjoint singletons $A _ {j} = \lbrace j\rbrace$ violate countable additivity because $1 = \mu(\bigcup _ {j=1}^{\infty} \lbrace j\rbrace) \ne \sum _ {j=1}^{\infty} \mu(\lbrace j\rbrace) = 0$. What separates the two is monotone continuity (Bass (2024, Proposition 3.5); Davidson (1994, Theorem 3.4); Davidson (1994, Theorem 3.5)): a finitely additive set function $ℙ : ℬ \to [0, 1]$ with $ℙ[S] = 1$ is countably additive if and only if it is continuous from above at $\varnothing$ ($E _ {n} \downarrow \varnothing$ in $ℬ \implies \lim _ {n \to \infty} ℙ[E _ {n}] = 0$, equivalently continuous from below). *Proof*: ($\Rightarrow$) if $E _ {1} \supseteq E _ {2} \supseteq \cdots$ with $\bigcap _ {n=1}^{\infty} E _ {n} = \varnothing$, then $E _ {1} = \bigsqcup _ {k=1}^{\infty} (E _ {k} \setminus E _ {k+1})$ and $E _ {n} = \bigsqcup _ {k=n}^{\infty} (E _ {k} \setminus E _ {k+1})$, so $\sum _ {k=1}^{\infty} ℙ[E _ {k} \setminus E _ {k+1}] = ℙ[E _ {1}] \le 1 \lt \infty$ implies the tail $ℙ[E _ {n}] = \sum _ {k=n}^{\infty} ℙ[E _ {k} \setminus E _ {k+1}] \to 0$ as $n \to \infty$; ($\Leftarrow$) conversely, for pairwise disjoint $(A _ {j}) _ {j=1}^{\infty}$ in $ℬ$, the remainders $R _ {n} := \bigcup _ {j=n+1}^{\infty} A _ {j} \in ℬ$ satisfy $R _ {n} \downarrow \varnothing$ and $\bigcup _ {j=1}^{\infty} A _ {j} = (\bigsqcup _ {j=1}^{n} A _ {j}) \sqcup R _ {n}$, so finite additivity gives $ℙ[\bigcup _ {j=1}^{\infty} A _ {j}] - \sum _ {j=1}^{n} ℙ[A _ {j}] = ℙ[R _ {n}] \to 0$, yielding $ℙ[\bigcup _ {j=1}^{\infty} A _ {j}] = \sum _ {j=1}^{\infty} ℙ[A _ {j}]$.

**Note.** Manuscript footnote 1 reads “For events in a sigma field. See Section 1.14.” Section 1.3 Probability Function. Source passage: Ch_01/Ch_01.md, lines 60-64; manuscript p. 3.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Kolmogoroff, Andrei N. (1933): *Grundbegriffe der Wahrscheinlichkeitsrechnung*, Springer. · [DOI 10.1007/978-3-642-49888-6](https://doi.org/10.1007/978-3-642-49888-6)

---

### Definition (1.3 relative frequency interpretation)

**Depends on:** Definition 1.2

**Statement.**
While the definition states that a probability function must satisfy certain rules it does not describe the *meaning* of probability. The reason is because there are multiple interpretations. One view is that probabilities are the relative frequency of outcomes as in a controlled experiment. The probability that the stock market will increase is the frequency of increases. The probability that an unemployment duration will exceed one month is the frequency of unemployment durations exceeding one month. The probability that a basketball player will make a free throw shot is the frequency with which the player makes free throw shots. The probability that a recession will occur is relative frequency of recessions. In some examples this is conceptually straightforward as the experiment repeats or has multiple occurances. In other cases an situation occurs exactly once and will never be repeated. As I write this paragraph questions of uncertainty of general interest include "Will global warming exceed 2 degrees?" and "When will the COVID-19 epidemic end?" In these cases it is difficult to interpret a probability as a relative frequency as the outcome can only occur once. The interpretation can be salvaged by viewing "relative frequency" abstractly by imagining many alternative universes which start from the same initial conditions but evolve randomly. While this solution works (technically) it is not completely satisfactory.

**Note.** Section 1.3 Probability Function. Source passage: Ch_01/Ch_01.md, lines 82-82; manuscript p. 3.

---

### Definition (1.3 subjective probability)

**Depends on:** Definition 1.2

**Statement.**
Another view is that probability is subjective. This view is that probabilities can be interpreted as degrees of belief. If I say "The probability of rain tomorrow is 80\%" I mean that this is my personal subjective assessment of the likelihood based on the information available to me. This may seem too broad as it allows for arbitrary beliefs, but the subjective interpretation requires subjective probability to follow the axioms and rules of probability. A major disadvantage associated with this approach is that it is not necessarily appropriate for scientific discourse.

**Note.** Section 1.3 Probability Function. Source passage: Ch_01/Ch_01.md, lines 84-84; manuscript p. 4.

---

### Theorem 1.2

**Depends on:** Definition 1.1, Definition 1.2, Theorem 1.1

**Regime.** Events in a common probability space. Part 4 assumes set inclusion. No moment condition.

**Delivers.** Complement and union identities, monotonicity, and upper and lower probability bounds.

**Statement.**
**Theorem 1.2** For events $A$ and $B$,

1. $ℙ\left[A^{c}\right]=1-ℙ[A]$.
2. $ℙ[\varnothing]=0$.
3. $ℙ[A] \leq 1$.
4. **Monotone Probability Inequality**: If $A \subset B$, then $ℙ[A] \leq ℙ[B]$.
5. **Inclusion-Exclusion Principle**: $ℙ[A \cup B]=ℙ[A]+ℙ[B]-ℙ[A \cap B]$.
6. **Boole’s Inequality**: $ℙ[A \cup B] \leq ℙ[A]+ℙ[B]$.
7. **Bonferroni’s Inequality**: $ℙ[A \cap B] \geq ℙ[A]+ℙ[B]-1$.

**Proof.**
**Proof of Theorem 1.2.1** $A$ and $A^{c}$ are disjoint and $A \cup A^{c}=S$. The second and third Axioms imply

$$
    1=ℙ[S]=ℙ[A]+ℙ\left[A^{c}\right] . \qquad (1.1)
$$

Rearranging we find $ℙ\left[A^{c}\right]=1-ℙ[A]$ as claimed. $\blacksquare$

**Proof of Theorem 1.2.2** $\varnothing=S^{c}$. By Theorem 1.2.1 and the second Axiom, $ℙ[\varnothing]=1-ℙ[S]=0$ as claimed. $\blacksquare$

**Proof of Theorem 1.2.3** Axiom 1 implies $ℙ\left[A^{c}\right] \geq 0$. This and equation (1.1) imply

$$
    ℙ[A]=1-ℙ\left[A^{c}\right] \leq 1
$$

as claimed. $\blacksquare$

**Proof of Theorem 1.2.4** The assumption $A \subset B$ implies $A \cap B=A$. By the partitioning theorem (Theorem 1.1) $B=(B \cap A) \cup\left(B \cap A^{c}\right)=A \cup\left(B \cap A^{c}\right)$ where $A$ and $B \cap A^{c}$ are disjoint. The third Axiom implies

$$
    ℙ[B]=ℙ[A]+ℙ\left[B \cap A^{c}\right] \geq ℙ[A]
$$

where the inequality is $ℙ\left[B \cap A^{c}\right] \geq 0$ which holds by the first Axiom. Thus, $ℙ[B] \geq ℙ[A]$ as claimed. $\blacksquare$

**Proof of Theorem 1.2.5** $\lbrace A \cup B\rbrace=A \cup\left\lbrace B \cap A^{c}\right\rbrace$ where $A$ and $\left\lbrace B \cap A^{c}\right\rbrace$ are disjoint. Also $B=\lbrace B \cap A\rbrace \cup\left\lbrace B \cap A^{c}\right\rbrace$ where $\lbrace B \cap A\rbrace$ and $\left\lbrace B \cap A^{c}\right\rbrace$ are disjoint. These two relationships and the third Axiom imply

$$
    \begin{aligned}
    ℙ[A \cup B] & =ℙ[A]+ℙ\left[B \cap A^{c}\right] \cr
    ℙ[B] & =ℙ[B \cap A]+ℙ\left[B \cap A^{c}\right] .
    \end{aligned}
$$

Subtracting,

$$
    ℙ[A \cup B]-ℙ[B]=ℙ[A]-ℙ[B \cap A] .
$$

By rearrangement we obtain the result. $\blacksquare$

**Proof of Theorem 1.2.6** From the Inclusion-Exclusion Principle and $ℙ[A \cap B] \geq 0$ (the first Axiom)

$$
    ℙ[A \cup B]=ℙ[A]+ℙ[B]-ℙ[A \cap B] \leq ℙ[A]+ℙ[B]
$$

as claimed. $\blacksquare$

**Proof of Theorem 1.2.7** Rearranging the Inclusion-Exclusion Principle and using $ℙ[A \cup B] \leq 1$ (Theorem 1.2.3)

$$
    ℙ[A \cap B]=ℙ[A]+ℙ[B]-ℙ[A \cup B] \geq ℙ[A]+ℙ[B]-1
$$

which is the stated result.

**Note (addendum).** Mathematical completion: Assume $A, B \in ℬ$ in a probability space $(S, ℬ, ℙ)$ (Definition 1.5 and Definition 1.6; `prob_compl_eq_one_sub`, `measure_empty`, `prob_le_one`, `measure_mono`, `measure_union`, and `measure_union_le` in `Mathlib`; Bass (2024, Proposition 3.5); Davidson (1994, Theorem 3.3); Davidson (1994, Theorem 7.2); cf. companion `hansen_2022_econometrics :: Result (Monotone Probability Inequality B.22)`, `hansen_2022_econometrics :: Result (Inclusion-Exclusion Principle B.23)`, `hansen_2022_econometrics :: Result (Boole's Inequality (Union Bound) B.24)`, and `hansen_2022_econometrics :: Result (Bonferroni's Inequality B.25)`). Four points make the derivations formalization-complete and extend them to $m$ and countably many events: (1) *Non-circular order of parts 1 and 2*: Because axiom 3 of Definition 1.2 is stated for infinite sequences, applying it to the two-set union $S = A \cup A^{c}$ in part 1 before proving part 2 ($ℙ[\varnothing] = 0$) would be circular. Instead, prove part 2 first directly from axiom 3 with $A _ {j} = \varnothing$ for all $j \ge 1$: since $\varnothing \cap \varnothing = \varnothing$, $\bigcup _ {j=1}^{\infty} \varnothing = \varnothing$, and $ℙ[\varnothing] \in ℝ$ is finite, $ℙ[\varnothing] = \sum _ {j=1}^{\infty} ℙ[\varnothing]$ forces $ℙ[\varnothing] = 0$; padding any pairwise disjoint $E _ {1}, \dots, E _ {m} \in ℬ$ with $E _ {j} = \varnothing$ ($j \gt m$) then yields finite additivity $ℙ[\bigcup _ {j=1}^{m} E _ {j}] = \sum _ {j=1}^{m} ℙ[E _ {j}]$, justifying parts 1, 4, and 5 without circularity. (2) *Finiteness when subtracting*: Subtracting $ℙ[A]$ in part 1 and $ℙ[B \cap A^{c}]$ in part 5 relies on $0 \le ℙ[E] \le 1 \lt \infty$ (unlike general $[0, \infty]$-valued measures where $\mu(B \cap A^{c}) = \infty$ yields $\infty - \infty$; cf. Bass (2024, Example 3.6)). (3) $m$*-event Poincaré inclusion–exclusion and Bonferroni inequalities*: For $A _ {1}, \dots, A _ {m} \in ℬ$ ($m \ge 1$), induction on $m$ from part 5 via $(\bigcup _ {j=1}^{m-1} A _ {j}) \cap A _ {m} = \bigcup _ {j=1}^{m-1} (A _ {j} \cap A _ {m})$ yields $ℙ[\bigcup _ {j=1}^{m} A _ {j}] = \sum _ {r=1}^{m} (-1)^{r-1}\sum _ {1 \le i _ {1} \lt \cdots \lt i _ {r} \le m} ℙ[\bigcap _ {s=1}^{r} A _ {i _ {s}}]$ (specifically, for $m \ge 2$, $ℙ[(\bigcup _ {j=1}^{m-1} A _ {j}) \cup A _ {m}] = ℙ[\bigcup _ {j=1}^{m-1} A _ {j}] + ℙ[A _ {m}] - ℙ[\bigcup _ {j=1}^{m-1}(A _ {j} \cap A _ {m})]$ collects $\text{size-}r$ intersections not containing $m$ with those containing $m$); likewise, finite Boole subadditivity $ℙ[\bigcup _ {j=1}^{m} E _ {j}] \le \sum _ {j=1}^{m} ℙ[E _ {j}]$ applied to $E _ {j} = A _ {j}^{c}$ via De Morgan's law gives the $m$-event Bonferroni lower bound $ℙ[\bigcap _ {j=1}^{m} A _ {j}] = 1 - ℙ[\bigcup _ {j=1}^{m} A _ {j}^{c}] \ge 1 - \sum _ {j=1}^{m} (1 - ℙ[A _ {j}]) = \sum _ {j=1}^{m} ℙ[A _ {j}] - (m - 1)$. (4) *Countable Boole subadditivity, monotone continuity, and first Borel–Cantelli lemma*: For any $A _ {1}, A _ {2}, \dots \in ℬ$, disjointifying via $D _ {1} := A _ {1}$ and $D _ {j} := A _ {j} \cap (\bigcup _ {k=1}^{j-1} A _ {k})^{c} \subseteq A _ {j}$ ($j \ge 2$) yields pairwise disjoint $D _ {j} \in ℬ$ with $\bigcup _ {j=1}^{n} D _ {j} = \bigcup _ {j=1}^{n} A _ {j}$ and $\bigcup _ {j=1}^{\infty} D _ {j} = \bigcup _ {j=1}^{\infty} A _ {j}$, so axiom 3 and part 4 give countable subadditivity $ℙ[\bigcup _ {j=1}^{\infty} A _ {j}] = \sum _ {j=1}^{\infty} ℙ[D _ {j}] \le \sum _ {j=1}^{\infty} ℙ[A _ {j}]$ (Bass (2024, Proposition 3.5)); if $A _ {1} \subseteq A _ {2} \subseteq \cdots$ then $ℙ[\bigcup _ {j=1}^{\infty} A _ {j}] = \lim _ {n \to \infty} \sum _ {j=1}^{n} ℙ[D _ {j}] = \lim _ {n \to \infty} ℙ[A _ {n}]$ (continuity from below, Davidson (1994, Theorem 3.4)), and taking complements gives $ℙ[\bigcap _ {j=1}^{\infty} A _ {j}] = \lim _ {n \to \infty} ℙ[A _ {n}]$ whenever $A _ {1} \supseteq A _ {2} \supseteq \cdots$ (continuity from above, since $ℙ[A _ {1}] \le 1 \lt \infty$). Combining continuity from above on $T _ {n} := \bigcup _ {k=n}^{\infty} A _ {k} \downarrow \limsup _ {n} A _ {n} := \bigcap _ {n=1}^{\infty}\bigcup _ {k=n}^{\infty} A _ {k}$ with countable subadditivity yields the first Borel–Cantelli lemma (Bass (2024, Lemma 21.9); cf. Theorem 7.12): if $\sum _ {k=1}^{\infty} ℙ[A _ {k}] \lt \infty$, then $0 \le ℙ[\bigcap _ {n=1}^{\infty}\bigcup _ {k=n}^{\infty} A _ {k}] = \lim _ {n \to \infty} ℙ[\bigcup _ {k=n}^{\infty} A _ {k}] \le \lim _ {n \to \infty} \sum _ {k=n}^{\infty} ℙ[A _ {k}] = 0$.

**Note.** Section 1.15 proves the seven numbered parts in order. The argument for part 5 continues onto folio 18. Section 1.4 Properties of the Probability Function. Source passage: Ch_01/Ch_01.md, lines 96-104; proof lines 620-677; manuscript p. 4.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L93-L112). Also: [`theorem_1_2_part1`](../../../lean/Hansen_PSE/Ch01.lean#L41-L46), [`theorem_1_2_part7`](../../../lean/Hansen_PSE/Ch01.lean#L83-L91)

---

### Definition (1.4 trivial event)

**Depends on:** Definition 1.2

**Statement.**
A further comment related to Part 2 is that any event which occurs with probability zero or one is called **trivial**. Such events are essentially non-random.

**Note (addendum).** Mathematical completion: An event $A \in ℬ$ with $ℙ[A] = 0$ is called a **null** (probability-zero) event and an event with $ℙ[A] = 1$ (equivalently $ℙ[A^{c}] = 0$ by part 1 of Theorem 1.2) is called **almost sure** (see `Definition (7.13 almost sure event)`). Note that $ℙ[A] = 0$ is strictly weaker than $A = \varnothing$: under the continuous uniform Lebesgue law on $[0, 1]$ (Davidson (1994, Example 7.3)), every singleton $\lbrace x\rbrace$ is nonempty yet satisfies $ℙ[\lbrace x\rbrace] = 0$ (Davidson (1994, Theorem 3.15)). By countable Boole subadditivity and De Morgan's law (Davidson (1994, Theorem 3.6)), probability-zero events are closed under countable unions ($ℙ[A _ {j}] = 0 \text{ for all } j \ge 1 \implies ℙ[\bigcup _ {j=1}^{\infty} A _ {j}] = 0$) and probability-one events are closed under countable intersections ($ℙ[E _ {j}] = 1 \text{ for all } j \ge 1 \implies ℙ[\bigcap _ {j=1}^{\infty} E _ {j}] = 1$), and an event $A \in ℬ$ is trivial ($ℙ[A] \in \lbrace0, 1\rbrace$) if and only if it is independent of itself under Definition 1.4 ($ℙ[A] = ℙ[A \cap A] = ℙ[A]^{2}$).

**Note.** Section 1.4 Properties of the Probability Function. Source passage: Ch_01/Ch_01.md, lines 120-120; manuscript p. 5.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Definition (1.5 fair coins and dice)

**Depends on:** Definition 1.2

**Statement.**
We describe a coin as **fair** if the event of a heads is as equally likely as the event of a tails. We describe a die as **fair** if the event of each face is equally likely.

**Note.** Section 1.5 Equally-Likely Outcomes. Source passage: Ch_01/Ch_01.md, lines 126-126; manuscript p. 5.

---

### Theorem 1.3

**Depends on:** Definition (1.2 sample space), Definition 1.2

**Regime.** Finite experiment with N equally likely outcomes. No moment condition.

**Delivers.** Probability 1/N for each outcome.

**Statement.**
**Theorem 1.3 Principle of Equally-Likely Outcomes**: If an experiment has $N$ outcomes $a _ {1}, \ldots, a _ {N}$ which are symmetric in the sense that each outcome is equally likely, then $ℙ\left[a _ {i}\right]=\frac{1}{N}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 1.3): Assume the sample space $S = \lbrace a _ {1}, \dots, a _ {N}\rbrace$ is finite and nonempty ($1 \le N \lt \infty$) with $N$ distinct outcomes ($a _ {i} \ne a _ {j}$ for $i \ne j$), each singleton $\lbrace a _ {i}\rbrace$ belongs to $ℬ$ (with $ℙ[a _ {i}]$ abbreviating $ℙ[\lbrace a _ {i}\rbrace]$), and $ℙ[\lbrace a _ {1}\rbrace] = \cdots = ℙ[\lbrace a _ {N}\rbrace] =: p$ (cf. Bass (2024, Example 3.3)). Because $a _ {1}, \dots, a _ {N}$ are distinct, the singletons $\lbrace a _ {1}\rbrace, \dots, \lbrace a _ {N}\rbrace$ are pairwise disjoint ($\lbrace a _ {i}\rbrace \cap \lbrace a _ {j}\rbrace = \varnothing$ for $i \ne j$) and partition $S = \bigcup _ {i=1}^{N} \lbrace a _ {i}\rbrace$. By axiom 2 of Definition 1.2 and finite additivity (from axiom 3 of Definition 1.2 and part 2 of Theorem 1.2, setting $A _ {j} = \varnothing$ for $j \gt N$), $1 = ℙ[S] = \sum _ {i=1}^{N} ℙ[\lbrace a _ {i}\rbrace] = Np$; dividing by $N \ge 1$ yields $ℙ[\lbrace a _ {i}\rbrace] = p = 1/N$ for every $i \in \lbrace1, \dots, N\rbrace$. Decomposing any subset $A \subseteq S$ into $\vert A\vert$ pairwise disjoint singletons gives the finite uniform probability measure $ℙ[A] = \vert A\vert/N = \vert A\vert/\vert S\vert$ on $𝒫(S)$ (`Finset.card` ratio in `Mathlib`). By contrast, no countably additive equally-likely law exists on a countably infinite sample space $S = \lbrace a _ {1}, a _ {2}, \dots\rbrace$ since $\sum _ {i=1}^{\infty} p = 0$ if $p = 0$ and $+\infty$ if $p \gt 0$ (never ${1}$), whereas on uncountable bounded intervals such as $[0, 1]$ symmetry is modeled via Lebesgue measure (Davidson (1994, Example 7.3)), where every singleton has $ℙ[\lbrace x\rbrace] = 0$.

**Note.** The sentence immediately before the theorem attributes the conclusion to the axioms. Section 1.5 Equally-Likely Outcomes. Source passage: Ch_01/Ch_01.md, lines 129-129; manuscript p. 5.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L116-L139)

---

### Definition 1.3

**Depends on:** Definition 1.1, Definition 1.2

**Statement.**
**Definition 1.3** If $ℙ[B]\gt0$ the **conditional probability** of $A$ given $B$ is

$$
    ℙ[A \mid B]=\frac{ℙ[A \cap B]}{ℙ[B]} .
$$

**Note (addendum).** Mathematical completion: Requires $A, B \in ℬ$ (so $A \cap B \in ℬ$) and strictly positive conditioning probability $ℙ[B] \gt 0$ (`ProbabilityTheory.cond` in `Mathlib`; note that in `Mathlib`, division by zero assigns a totalized junk value when $ℙ[B] = 0$, whereas mathematically elementary conditional probability $ℙ[A \mid B]$ is undefined when $ℙ[B] = 0$, and conditioning on probability-zero level sets $\lbrace X = x\rbrace$ of continuous random variables requires conditional densities or Radon–Nikodym conditional expectations in `Definition 4.9` and `Definition (4.15 conditional expectation as a random variable)`). Whenever $B \in ℬ$ satisfies $ℙ[B] \gt 0$, the set function $A \mapsto ℙ _ {B}[A] := ℙ[A \mid B] = ℙ[A \cap B]/ℙ[B]$ is itself a Kolmogorov probability measure on $(S, ℬ)$ satisfying Definition 1.2 (Davidson (1994, Definition 7.1)): (1) $ℙ _ {B}[A] \ge 0$ since $ℙ[A \cap B] \ge 0$ and $ℙ[B] \gt 0$; (2) $ℙ _ {B}[S] = ℙ[B]/ℙ[B] = 1$ (and $ℙ _ {B}[B] = 1$, $ℙ _ {B}[B^{c}] = 0$); and (3) for pairwise disjoint $A _ {1}, A _ {2}, \dots \in ℬ$, the intersections $(A _ {j} \cap B) _ {j=1}^{\infty}$ are pairwise disjoint in $ℬ$ with $(\bigcup _ {j=1}^{\infty} A _ {j}) \cap B = \bigcup _ {j=1}^{\infty} (A _ {j} \cap B)$ (Theorem 1.1), so $ℙ _ {B}[\bigcup _ {j=1}^{\infty} A _ {j}] = ℙ[B]^{-1}\sum _ {j=1}^{\infty} ℙ[A _ {j} \cap B] = \sum _ {j=1}^{\infty} ℙ _ {B}[A _ {j}]$. Consequently all properties in Theorem 1.2 hold conditionally given $B$ (including $ℙ[A^{c} \mid B] = 1 - ℙ[A \mid B]$), and iterating $ℙ[E \cap F] = ℙ[E \mid F]ℙ[F]$ by induction on $m \ge 2$ yields the **general multiplication (chain) rule**: for any $A _ {1}, \dots, A _ {m} \in ℬ$ with $ℙ[\bigcap _ {j=1}^{m-1} A _ {j}] \gt 0$ (which by part 4 of Theorem 1.2 implies $ℙ[\bigcap _ {j=1}^{k-1} A _ {j}] \ge ℙ[\bigcap _ {j=1}^{m-1} A _ {j}] \gt 0$ for every $2 \le k \le m$), $ℙ[\bigcap _ {k=1}^{m} A _ {k}] = ℙ[A _ {1}]\prod _ {k=2}^{m} ℙ[A _ {k} \mid \bigcap _ {j=1}^{k-1} A _ {j}]$.

**Note.** Section 1.7 Conditional Probability. Source passage: Ch_01/Ch_01.md, lines 170-174; manuscript p. 6.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Definition (1.7 unconditional probability)

**Depends on:** Definition 1.2, Definition 1.3

**Statement.**
The notation " $A \mid B$ " means " $A$ given $B$ " or " $A$ assuming that $B$ is true". To add clarity we will sometimes refer to $ℙ[A]$ as the **unconditional probability** to distinguish it from $ℙ[A \mid B]$.

**Note.** Section 1.7 Conditional Probability. Source passage: Ch_01/Ch_01.md, lines 176-176; manuscript p. 6.

---

### Definition 1.4

**Depends on:** Definition 1.1, Definition 1.2

**Statement.**
**Definition 1.4** The events $A$ and $B$ are **statistically independent** if $ℙ[A \cap B]=ℙ[A] ℙ[B]$.

**Note (addendum).** Mathematical completion: Requires $A, B \in ℬ$ (`ProbabilityTheory.IndepSet` in `Mathlib`). Unlike Definition 1.3, the multiplicative criterion $ℙ[A \cap B] = ℙ[A]ℙ[B]$ is symmetric in $(A, B)$ and well-defined without division even when $ℙ[A] = 0$ or $ℙ[B] = 0$; in particular, an event $A \in ℬ$ is independent of every $B \in ℬ$ (equivalently, independent of itself: $ℙ[A] = ℙ[A \cap A] = ℙ[A]^{2}$) if and only if $ℙ[A] \in \lbrace0, 1\rbrace$ (`Definition (1.4 trivial event)`). Moreover, if $A$ and $B$ are independent, then $(A, B^{c})$, $(A^{c}, B)$, and $(A^{c}, B^{c})$ are all independent (Bass (2024, Proposition 21.7); Davidson (1994, Theorem 7.5)): decomposing $A = (A \cap B) \sqcup (A \cap B^{c})$ via Theorem 1.1 and applying finite additivity and part 1 of Theorem 1.2 gives $ℙ[A \cap B^{c}] = ℙ[A] - ℙ[A \cap B] = ℙ[A] - ℙ[A]ℙ[B] = ℙ[A] (1 - ℙ[B]) = ℙ[A]ℙ[B^{c}]$, and applying this implication twice more to $(B, A)$ and $(A^{c}, B)$ yields independence of $(A^{c}, B)$ and $(A^{c}, B^{c})$, which is equivalent to independence of the generated sigma fields $\sigma(\lbrace A\rbrace) = \lbrace\varnothing, A, A^{c}, S\rbrace$ and $\sigma(\lbrace B\rbrace) = \lbrace\varnothing, B, B^{c}, S\rbrace$ (`ProbabilityTheory.Indep` in `Mathlib`).

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 214-214; manuscript p. 7.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Theorem 1.4

**Depends on:** Definition 1.3, Definition 1.4

**Regime.** Independent events A and B with positive marginal probabilities. No moment condition.

**Delivers.** Each conditional probability equals its corresponding marginal probability.

**Statement.**
**Theorem 1.4** If $A$ and $B$ are independent with $ℙ[A]\gt0$ and $ℙ[B]\gt0$, then

$$
    \begin{aligned}
    & ℙ[A \mid B]=ℙ[A] \cr
    & ℙ[B \mid A]=ℙ[B] .
    \end{aligned}
$$

**Proof.**
This discussion implies that two unrelated (independent) events $A$ and $B$ will satisfy the properties $ℙ[A \mid B]=ℙ[A]$ and $ℙ[B \mid A]=ℙ[B]$. In words, the probability that a coin is H is unaffected by the outcome (H or T) of another coin. From the definition of conditional probability this implies $ℙ[A \cap B]=$ $ℙ[A] ℙ[B]$. We use this as the formal definition.

We typically use the simpler label **independent** for brevity. As an immediate consequence of the derivation we obtain the following equivalence.

**Note (addendum).** Mathematical completion: Assume $A, B \in ℬ$ (`ProbabilityTheory.IndepSet` and `ProbabilityTheory.cond` in `Mathlib`; Davidson (1994, Definition 7.1)). In the forward direction, each conditional identity requires positivity only of its own conditioning event: if $ℙ[A \cap B] = ℙ[A]ℙ[B]$ and $ℙ[B] \gt 0$, Definition 1.3 gives $ℙ[A \mid B] = \frac{ℙ[A \cap B]}{ℙ[B]} = \frac{ℙ[A]ℙ[B]}{ℙ[B]} = ℙ[A]$ (valid even when $ℙ[A] = 0$), and symmetrically $ℙ[B \mid A] = ℙ[B]$ requires only $ℙ[A] \gt 0$. Conversely, justifying the \"equivalence\" noted before the theorem, if $ℙ[B] \gt 0$ and $ℙ[A \mid B] = ℙ[A]$, multiplying $\frac{ℙ[A \cap B]}{ℙ[B]} = ℙ[A]$ by $ℙ[B] \gt 0$ recovers $ℙ[A \cap B] = ℙ[A]ℙ[B]$; moreover, when $0 \lt ℙ[B] \lt 1$, independence of $A$ and $B$ is also equivalent to $ℙ[A \mid B] = ℙ[A \mid B^{c}]$, because Theorem 1.5 on the partition $\lbrace B, B^{c}\rbrace$ gives $ℙ[A] = ℙ[A \mid B]ℙ[B] + ℙ[A \mid B^{c}] (1 - ℙ[B])$, so $ℙ[A] - ℙ[A \mid B] = (1 - ℙ[B])(ℙ[A \mid B^{c}] - ℙ[A \mid B])$ vanishes if and only if $ℙ[A \mid B] = ℙ[A \mid B^{c}]$.

**Note.** The discussion before the theorem relates the conditional identities to the product identity by the definition of conditional probability. Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 218-225; proof lines 212-212, 216-216; manuscript p. 8.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L162-L169). Also: [`theorem_1_4_part1`](../../../lean/Hansen_PSE/Ch01.lean#L143-L151), [`theorem_1_4_part2`](../../../lean/Hansen_PSE/Ch01.lean#L153-L160)

---

### Definition (1.8 dependent events)

**Depends on:** Definition 1.4

**Statement.**
If two events are not independent we say that they are **dependent**. In this case the joint event $A \cap B$ occurs at a different rate than predicted if the events were independent.

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 241-241; manuscript p. 8.

---

### Result (1.8 disjoint events and independence)

**Depends on:** Definition 1.1, Definition 1.4, Theorem 1.2

**Regime.** Disjoint events in a common probability space. The passage asserts a nonzero product of their probabilities. No moment condition.

**Delivers.** Incompatibility of disjointness and independence when both marginal probabilities are positive.

**Statement.**
Naïvely, one might think that independence relates to disjoint events, but the converse if true. If $A$ and $B$ are disjoint then they cannot be independent.

**Proof.**
That is, disjointness means $A \cap B=\varnothing$, and by part 2 of Theorem 1.2

$$
    ℙ[A \cap B]=ℙ[\varnothing]=0 \neq ℙ[A] ℙ[B]
$$

and the right-side is non-zero under the definition of independence.

**Note (addendum).** The passage says that disjoint events “cannot be independent” because the product $ℙ[A] ℙ[B]$ “is non-zero under the definition of independence”. Definition 1.4 does not require positive probabilities: if $ℙ[A]=0$ or $ℙ[B]=0$ then $ℙ[A \cap B]=0=ℙ[A] ℙ[B]$, and the disjoint events are independent (for example $A=\varnothing$). The claim holds when $ℙ[A]\gt0$ and $ℙ[B]\gt0$.

**Note (addendum).** Mathematical completion: Complementing the addendum on the missing positivity hypotheses $ℙ[A] \gt 0$ and $ℙ[B] \gt 0$, let $(S, ℬ, ℙ)$ be a probability space and let $A, B \in ℬ$ be disjoint (`Disjoint` and `ProbabilityTheory.IndepSet` in `Mathlib`; Definition 1.1 and Definition 1.4). Because $A \cap B = \varnothing$, part 2 of Theorem 1.2 gives $ℙ[A \cap B] = ℙ[\varnothing] = 0$. Therefore $A$ and $B$ are independent ($ℙ[A \cap B] = ℙ[A]ℙ[B]$) if and only if $ℙ[A]ℙ[B] = 0$; since $ℝ$ has no zero divisors, this holds if and only if $ℙ[A] = 0$ or $ℙ[B] = 0$. Equivalently, whenever $A, B \in ℬ$ satisfy $ℙ[A] \gt 0$ and $ℙ[B] \gt 0$, disjointness $A \cap B = \varnothing$ implies $ℙ[A \cap B] = 0 \lt ℙ[A]ℙ[B]$ (and $ℙ[A \mid B] = 0 \lt ℙ[A]$ under Definition 1.3), so $A$ and $B$ are strictly negatively dependent and cannot be independent.

**Note.** The rest of the same paragraph compares the intersection probability with the product of the marginal probabilities. Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 265-265; proof lines 266-272; manuscript p. 9.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L171-L180). Also: [`result_1_8_disjoint_events_independence_iff`](../../../lean/Hansen_PSE/Ch01.lean#L182-L190)

---

### Result (1.8 product rule for independent events)

**Depends on:** Definition 1.4

**Regime.** Joint occurrence of several independent events. No moment condition.

**Delivers.** Joint probability expressed as a product of individual probabilities.

**Statement.**
Independence lies at the core of many probability calculations. If you can break an event into the joint occurance of several independent events, then the probability of the event is the product of the individual probabilities.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of joint product rule and mutual independence): Definition 1.4 specifies independence only for two events; for an indexed family $\lbrace A _ {i}\rbrace _ {i \in I} \subseteq ℬ$ of size $\vert I\vert \ge 2$, **mutual (total) independence** (`ProbabilityTheory.iIndepSet` in `Mathlib`; Davidson (1994, Section 7.3, eq. (7.5))) is defined by requiring $ℙ[\bigcap _ {k \in J} A _ {k}] = \prod _ {k \in J} ℙ[A _ {k}]$ for *every* finite nonempty subset $J \subseteq I$. For $\vert I\vert \ge 3$, neither pairwise independence (`Pairwise fun i j => ProbabilityTheory.IndepSet (A i) (A j) μ`: $ℙ[A _ {i} \cap A _ {j}] = ℙ[A _ {i}]ℙ[A _ {j}]$ for all $i \ne j$) nor the single full-intersection identity $ℙ[\bigcap _ {k=1}^{n} A _ {k}] = \prod _ {k=1}^{n} ℙ[A _ {k}]$ alone suffices: (i) *Bernstein's tetrahedron / coin-XOR counterexample* (Bernstein (1927)): toss two fair independent coins on $S = \lbrace0, 1\rbrace^{2}$ with uniform $ℙ[\lbrace(\omega _ {1}, \omega _ {2})\rbrace] = 1/4$ and set $A _ {1} := \lbrace\omega _ {1} = 1\rbrace = \lbrace(1, 0), (1, 1)\rbrace$, $A _ {2} := \lbrace\omega _ {2} = 1\rbrace = \lbrace(0, 1), (1, 1)\rbrace$, and $A _ {3} := \lbrace\omega _ {1} = \omega _ {2}\rbrace = \lbrace(0, 0), (1, 1)\rbrace$ (equivalently on ${\lbrace1, 2, 3, 4\rbrace}$ with $A _ {1} = \lbrace1, 2\rbrace, A _ {2} = \lbrace1, 3\rbrace, A _ {3} = \lbrace1, 4\rbrace$); then $ℙ[A _ {i}] = 1/2$ and $ℙ[A _ {i} \cap A _ {j}] = ℙ[\lbrace(1, 1)\rbrace] = 1/4 = ℙ[A _ {i}]ℙ[A _ {j}]$ for all $1 \le i \lt j \le 3$ (pairwise independent), yet $ℙ[A _ {1} \cap A _ {2} \cap A _ {3}] = ℙ[\lbrace(1, 1)\rbrace] = 1/4 \ne 1/8 = ℙ[A _ {1}]ℙ[A _ {2}]ℙ[A _ {3}]$; (ii) conversely, on $S = \lbrace1, \dots, 8\rbrace$ with uniform probability ${1}/8$, $B _ {1} = \lbrace1, 2, 3, 4\rbrace$, $B _ {2} = \lbrace1, 2, 3, 5\rbrace$, and $B _ {3} = \lbrace1, 6, 7, 8\rbrace$ satisfy $ℙ[B _ {1} \cap B _ {2} \cap B _ {3}] = ℙ[\lbrace1\rbrace] = 1/8 = (1/2)^{3} = ℙ[B _ {1}]ℙ[B _ {2}]ℙ[B _ {3}]$, yet $ℙ[B _ {1} \cap B _ {2}] = 3/8 \ne 1/4 = ℙ[B _ {1}]ℙ[B _ {2}]$. *Proof of complement-closed product rule* (Bass (2024, Proposition 21.7); Davidson (1994, Theorem 7.5)): Let $A _ {1}, \dots, A _ {n} \in ℬ$ be mutually independent; we prove $ℙ[\bigcap _ {k=1}^{n} E _ {k}] = \prod _ {k=1}^{n} ℙ[E _ {k}]$ for every choice of $E _ {k} \in \sigma(\lbrace A _ {k}\rbrace) = \lbrace\varnothing, A _ {k}, A _ {k}^{c}, S\rbrace$ ($1 \le k \le n$). If some $E _ {m} = \varnothing$, both sides equal ${0}$ (part 2 of Theorem 1.2); factors with $E _ {m} = S$ have $ℙ[S] = 1$ and leave the intersection unchanged, reducing to any nonempty subcollection where $E _ {k} \in \lbrace A _ {k}, A _ {k}^{c}\rbrace$ (with the empty product equal to $ℙ[S] = 1$). Inducting on the number $r \ge 0$ of indices where $E _ {k} = A _ {k}^{c}$, the base case $r = 0$ holds directly by mutual independence; for $r \ge 1$, choose $m$ with $E _ {m} = A _ {m}^{c}$ and set $F := \bigcap _ {k \ne m} E _ {k} \in ℬ$. By Theorem 1.1 and finite additivity, $ℙ[F] = ℙ[F \cap A _ {m}] + ℙ[F \cap A _ {m}^{c}]$, and applying the induction hypothesis (with $r - 1$ complements) to $ℙ[F]$ and $ℙ[F \cap A _ {m}]$ gives $ℙ[F \cap A _ {m}^{c}] = \prod _ {k \ne m} ℙ[E _ {k}] - ℙ[A _ {m}]\prod _ {k \ne m} ℙ[E _ {k}] = (1 - ℙ[A _ {m}])\prod _ {k \ne m} ℙ[E _ {k}] = ℙ[A _ {m}^{c}]\prod _ {k \ne m} ℙ[E _ {k}]$ by part 1 of Theorem 1.2. More generally, by Dynkin's $\pi\text{-}\lambda$ theorem (Davidson (1994, Theorem 1.27), with the closure step of Davidson (1994, Theorem 7.6)), if $\pi$-systems $𝒞 _ {1}, \dots, 𝒞 _ {n} \subseteq ℬ$ satisfy $ℙ[\bigcap _ {k \in J} C _ {k}] = \prod _ {k \in J} ℙ[C _ {k}]$ for all $J \subseteq \lbrace1, \dots, n\rbrace$ and $C _ {k} \in 𝒞 _ {k}$, then the generated $\sigma$-fields $\sigma(𝒞 _ {1}), \dots, \sigma(𝒞 _ {n})$ are mutually independent (underpinning product spaces via Bass (2024, Proposition 11.2) and i.i.d. random samples in Definition 6.2), and for an infinite sequence of mutually independent events $(A _ {n}) _ {n=1}^{\infty}$ with $\sum _ {n=1}^{\infty} ℙ[A _ {n}] = \infty$, complement factorization and $1 - x \le e^{-x}$ give $ℙ[\bigcap _ {k=n}^{N} A _ {k}^{c}] = \prod _ {k=n}^{N}(1 - ℙ[A _ {k}]) \le \exp(-\sum _ {k=n}^{N} ℙ[A _ {k}]) \to 0$ as $N \to \infty$, yielding the second Borel–Cantelli lemma $ℙ[\bigcap _ {n=1}^{\infty}\bigcup _ {k=n}^{\infty} A _ {k}] = 1$ (Bass (2024, Lemma 21.9)).

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 274-274; manuscript p. 9.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Bernstein, Sergei N. (1927): *Theory of Probability* (in Russian), Moscow. · No DOI, ISBN or JSTOR identifier found. (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L192-L198). Also: [`result_1_8_product_rule_independent_events_iff`](../../../lean/Hansen_PSE/Ch01.lean#L200-L205)

---

[Next part](part_02.md)
