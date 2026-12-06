[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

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
