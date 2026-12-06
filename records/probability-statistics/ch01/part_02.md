[Probability and Statistics: records](../README.md) / [`ch01`](../ch01.md) / part 2 of 2

### Theorem 1.5

**Depends on:** Definition 1.1, Definition 1.2, Definition 1.3, Theorem 1.1

**Regime.** A partition of the sample space with positive probability in every cell. No moment condition.

**Delivers.** An event probability as a weighted sum of conditional probabilities.

**Statement.**
**Theorem 1.5 Law of Total Probability**. If $\left\lbrace B _ {1}, B _ {2}, \cdots\right\rbrace$ is a partition of $S$ and $ℙ\left[B _ {i}\right]\gt0$ for all $i$ then

$$
    ℙ[A]=\sum _ {i=1}^{\infty} ℙ\left[A \mid B _ {i}\right] ℙ\left[B _ {i}\right] .
$$

**Proof.**
An important relationship can be derived from the partitioning theorem (Theorem 1.1) which states that if $\left\lbrace B _ {i}\right\rbrace$ is a partition of the sample space $S$ then

$$
    A=\bigcup _ {i=1}^{\infty}\left(A \cap B _ {i}\right) .
$$

Since the events $\left(A \cap B _ {i}\right)$ are disjoint an application of the third Axiom and the definition of conditional probability implies

$$
    ℙ[A]=\sum _ {i=1}^{\infty} ℙ\left[A \cap B _ {i}\right]=\sum _ {i=1}^{\infty} ℙ\left[A \mid B _ {i}\right] ℙ\left[B _ {i}\right] .
$$

This is called the Law of Total Probability.

**Note (addendum).** Mathematical completion: Assume $A \in ℬ$ and $\lbrace B _ {i}\rbrace _ {i \in I} \subseteq ℬ$ is a finite ($I = \lbrace1, \dots, K\rbrace$) or countably infinite ($I = ℕ$) measurable partition of $S$ (so $\sum _ {i \in I} ℙ[B _ {i}] = ℙ[\bigcup _ {i \in I} B _ {i}] = ℙ[S] = 1$) satisfying the division guard $ℙ[B _ {i}] \gt 0$ for all $i \in I$, yielding $ℙ[A] = \sum _ {i \in I} ℙ[A \mid B _ {i}]ℙ[B _ {i}]$ (in `Mathlib` via `ProbabilityTheory.cond_mul_eq_inter`, `MeasureTheory.measure_iUnion` and `Set.inter_iUnion`; two-cell case `ProbabilityTheory.cond_add_cond_compl_eq`). Allowing finite index sets $I$ explicitly without padding by $B _ {i} = \varnothing$ ($i \gt K$) is essential (as used in `Example (1.9 odd die roll)` and Theorem 1.6), because $B _ {i} = \varnothing$ has $ℙ[B _ {i}] = 0$ and violates $ℙ[B _ {i}] \gt 0$ for all $i \ge 1$. More generally, if $\lbrace B _ {i}\rbrace _ {i \in I} \subseteq ℬ$ are pairwise disjoint with $\sum _ {i \in I} ℙ[B _ {i}] = ℙ[\bigcup _ {i \in I} B _ {i}] = 1$ (an almost-sure countable partition possibly containing null cells), then part 4 of Theorem 1.2 (Bass (2024, Proposition 3.5)) gives $0 \le ℙ[A \cap (\bigcup _ {i \in I} B _ {i})^{c}] \le 1 - ℙ[\bigcup _ {i \in I} B _ {i}] = 0$ and $0 \le ℙ[A \cap B _ {i}] \le ℙ[B _ {i}] = 0$ whenever $ℙ[B _ {i}] = 0$, so restricting the sum to $I _ {+} := \lbrace i \in I : ℙ[B _ {i}] \gt 0\rbrace$ gives $ℙ[A] = \sum _ {i \in I _ {+}} ℙ[A \mid B _ {i}]ℙ[B _ {i}]$. In random-variable terms, writing $ℙ[A] = 𝔼[\mathbb{1} _ {A}]$ and $𝒢 := \sigma(\lbrace B _ {i} : i \in I\rbrace)$ makes Theorem 1.5 the discrete-partition specialization of the Law of Iterated Expectations $𝔼[Y] = 𝔼[𝔼[Y \mid 𝒢]]$ at $Y = \mathbb{1} _ {A}$ (Theorem 4.13; Davidson (1994, Theorem 10.8); companion `hansen_2022_econometrics :: Theorem 2.1`).

**Note.** The section derives the identity just before naming it, starting with the partition of the event into disjoint intersections. Section 1.9 Law of Total Probability. Source passage: Ch_01/Ch_01.md, lines 325-329; proof lines 311-323; manuscript p. 10.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L209-L224)

---

### Theorem 1.6

**Depends on:** Definition 1.3, Theorem 1.5

**Regime.** Events A and B with positive probabilities as stated. No moment condition.

**Delivers.** Posterior probability from the prior and the two conditional likelihoods.

**Statement.**
**Theorem 1.6 Bayes Rule**. If $ℙ[A]\gt0$ and $ℙ[B]\gt0$ then

$$
    ℙ[A \mid B]=\frac{ℙ[B \mid A] ℙ[A]}{ℙ[B \mid A] ℙ[A]+ℙ\left[B \mid A^{c}\right] ℙ\left[A^{c}\right]} .
$$

**Proof.**
The definition of conditional probability (applied twice) implies

$$
    ℙ[A \cap B]=ℙ[A \mid B] ℙ[B]=ℙ[B \mid A] ℙ[A] .
$$

Solving we find

$$
    ℙ[A \mid B]=\frac{ℙ[B \mid A] ℙ[A]}{ℙ[B]} .
$$

Applying the law of total probability to $ℙ[B]$ using the partition $\left\lbrace A, A _ {c}\right\rbrace$ we obtain the stated result.

**Note (printed slip).** The last sentence of the proof prints the partition as $\left\lbrace A, A _ {c}\right\rbrace$, with $c$ as a subscript. Read $\left\lbrace A, A^{c}\right\rbrace$, the event $A$ and its complement, as in the statement.

**Note (addendum).** Mathematical completion: As printed, the hypotheses $ℙ[A] \gt 0$ and $ℙ[B] \gt 0$ omit the strict upper bound $ℙ[A] \lt 1$ (equivalently $ℙ[A^{c}] = 1 - ℙ[A] \gt 0$, with $A, B \in ℬ$; cf. `ProbabilityTheory.cond_eq_inv_mul_cond_mul` in `Mathlib`): if $ℙ[A] = 1$ (for example $A = S$), then $ℙ[A^{c}] = 0$, so $ℙ[B \mid A^{c}]$ in the denominator is undefined under Definition 1.3 and the binary partition $\lbrace A, A^{c}\rbrace$ violates the positivity hypothesis $ℙ[B _ {i}] \gt 0$ of Theorem 1.5 (though the intermediate two-event Bayes identity $ℙ[A \mid B] = \frac{ℙ[B \mid A]ℙ[A]}{ℙ[B]}$ holds for all $A, B \in ℬ$ with $ℙ[A] \gt 0$ and $ℙ[B] \gt 0$). Under $A, B \in ℬ$ and $0 \lt ℙ[A] \lt 1$, Theorem 1.5 shows $ℙ[B] \gt 0$ is equivalent to $ℙ[B \mid A]ℙ[A] + ℙ[B \mid A^{c}]ℙ[A^{c}] \gt 0$ (i.e., $ℙ[B \mid A] \gt 0$ or $ℙ[B \mid A^{c}] \gt 0$). More generally, replacing $\lbrace A, A^{c}\rbrace$ in the proof by any finite or countably infinite measurable partition $\lbrace A _ {i}\rbrace _ {i \in I} \subseteq ℬ$ with $\sum _ {i \in I} ℙ[A _ {i}] = 1$ and $ℙ[A _ {i}] \gt 0$ for all $i \in I$ (plus $ℙ[B] \gt 0$) yields the **general Bayes' Theorem** $ℙ[A _ {k} \mid B] = \frac{ℙ[B \mid A _ {k}]ℙ[A _ {k}]}{\sum _ {i \in I} ℙ[B \mid A _ {i}]ℙ[A _ {i}]}$ ($k \in I$), and dividing $ℙ[A \mid B]$ by $ℙ[A^{c} \mid B]$ when $0 \lt ℙ[A] \lt 1$ and $ℙ[B \mid A^{c}] \gt 0$ cancels $ℙ[B]$ to give the posterior-odds / Bayes-factor identity $\frac{ℙ[A \mid B]}{ℙ[A^{c} \mid B]} = \frac{ℙ[B \mid A]}{ℙ[B \mid A^{c}]}\frac{ℙ[A]}{ℙ[A^{c}]}$ (cf. `Definition (16.3 posterior density)` and `Definition (16.11 prior odds and Bayes Factor)`).

**Note.** Section 1.10 Bayes Rule. Source passage: Ch_01/Ch_01.md, lines 343-347; proof lines 349-361; manuscript p. 10.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L228-L241)

---

### Theorem 1.7

**Depends on:** none

**Regime.** Deterministic counting for K separate tasks with the stated number of ways to perform each.

**Delivers.** Product of the task counts.

**Statement.**
**Theorem 1.7 Counting Rule**. If a job consists of $K$ separate tasks, the $k^{t h}$ of which can be done in $n _ {k}$ ways, then the entire job can be done in $n _ {1} n _ {2} \cdots n _ {K}$ ways.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 1.7): Assume integers $K \ge 1$ and $n _ {k} \ge 0$ ($1 \le k \le K$; at $K = 0$, the empty job has $\prod _ {k=1}^{0} n _ {k} = 1$ way). In Lean 4 (`Fintype.card_sigma` and `Fintype.card_pi` in `Mathlib`), \"separate tasks\" requires that for every admissible prefix $(x _ {1}, \dots, x _ {k-1})$ of choices in tasks $1, \dots, k - 1$, the finite set $T _ {k}(x _ {1}, \dots, x _ {k-1})$ of admissible ways to perform task $k$ has *constant* cardinality $\vert T _ {k}(x _ {1}, \dots, x _ {k-1})\vert = n _ {k}$ independent of $(x _ {1}, \dots, x _ {k-1})$ (note that the set $T _ {k}$ itself may depend on prior choices, as in Theorem 1.8 and Theorem 1.9, whereas if $\vert T _ {2}(x _ {1})\vert$ varies with $x _ {1}$ then $\vert J _ {2}\vert = \sum _ {x _ {1} \in T _ {1}} \vert T _ {2}(x _ {1})\vert$ is not a single product), and that distinct $K$-tuples $(x _ {1}, \dots, x _ {K})$ represent distinct ways to complete the job. We prove $\vert J _ {K}\vert = n _ {1}n _ {2}\cdots n _ {K}$ for $J _ {K} := \lbrace(x _ {1}, \dots, x _ {K}) : x _ {k} \in T _ {k}(x _ {1}, \dots, x _ {k-1}) \text{ for } 1 \le k \le K\rbrace$ by induction on $K \ge 1$: for $K = 1$, $\vert J _ {1}\vert = \vert T _ {1}\vert = n _ {1}$; assuming $\vert J _ {K-1}\vert = \prod _ {k=1}^{K-1} n _ {k}$ for some $K \ge 2$, the projection $(x _ {1}, \dots, x _ {K}) \mapsto (x _ {1}, \dots, x _ {K-1})$ decomposes $J _ {K} = \bigsqcup _ {𝒙 \in J _ {K-1}} (\lbrace 𝒙\rbrace \times T _ {K}(𝒙))$ into $\vert J _ {K-1}\vert$ pairwise disjoint fibers, each in bijection with $T _ {K}(𝒙)$ via $(𝒙, y) \mapsto y$ of cardinality $n _ {K}$, so $\vert J _ {K}\vert = \sum _ {𝒙 \in J _ {K-1}} \vert T _ {K}(𝒙)\vert = \vert J _ {K-1}\vert\thinspace n _ {K} = n _ {1}n _ {2}\cdots n _ {K}$.

**Note.** Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 408-408; manuscript p. 11.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L245-L250)

---

### Definition (1.11 permutation)

**Depends on:** none

**Statement.**
The second definition we explore is a **permutation**. A permutation is a re-arrangement of the order.

**Note.** Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 412-412; manuscript p. 11.

---

### Definition (1.11 factorial notation)

**Depends on:** Definition A.8

**Statement.**
Here, the symbol ! denotes the factorial. (See Section A.3.)

**Note.** Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 419-419; manuscript p. 12.

---

### Theorem 1.8

**Depends on:** Definition (1.11 permutation), Theorem 1.7, Definition (1.11 factorial notation)

**Regime.** Deterministic ordering of a group of N objects.

**Delivers.** Factorial count of all permutations.

**Statement.**
**Theorem 1.8** The number of **permutations** of a group of $N$ objects is $N!$

**Proof.**
Suppose you take a classroom of 30 students. How many ways can you arrange their order? Each arrangement is called a permutation. To calculate the number of permutations, observe that there are 30 students who can be placed first. Given this choice there are 29 students who can be placed second. Given these two choices there are 28 students for the third position, and so on. The total number of permutations is

$$
    30 \times 29 \times \cdots \times 1=30!
$$

Here, the symbol ! denotes the factorial. (See Section A.3.)

**Note (addendum).** Mathematical completion: Requires an integer $N \ge 0$ and a finite set $A$ of $N$ *distinct* (distinguishable) objects (`Fintype.card_perm` and `Nat.factorial` in `Mathlib`; $\vert A\vert = N$, whereas if objects fall into $r$ indistinguishable types with multiplicities $m _ {1} + \cdots + m _ {r} = N$ and some $m _ {j} \ge 2$, the number of distinct orderings is the multinomial count $\frac{N!}{m _ {1}!\cdots m _ {r}!} \lt N!$, cf. `Definition (3.5 multinomial counts)`). The printed argument checks only $N = 30$. For general $N \ge 1$, a permutation is a bijection $x : \lbrace1, \dots, N\rbrace \to A$: at each step $1 \le k \le N$, given distinct prior choices $(x _ {1}, \dots, x _ {k-1})$, position $k$ is chosen from $A \setminus \lbrace x _ {1}, \dots, x _ {k-1}\rbrace$ of constant cardinality $n _ {k} = N - (k - 1) = N - k + 1$, so Theorem 1.7 and Definition A.8 give $\prod _ {k=1}^{N} (N - k + 1) = N!$, while at $N = 0$ the unique empty bijection $\varnothing \to \varnothing$ matches ${0}! = 1$ (Definition A.8). For large $N$, parts 1 and 8 of Theorem A.28 give **Stirling's asymptotic formula** $N! = \Gamma(N + 1) = \sqrt{2\pi N}(N/e)^{N}(1 + O(1/N))$ as $N \to \infty$, refined for *every* integer $N \ge 1$ by Robbins's sharp two-sided bounds (Robbins (1955)): $\sqrt{2\pi N}(N/e)^{N}e^{1/(12N+1)} \lt N! \lt \sqrt{2\pi N}(N/e)^{N}e^{1/(12N)}$. *Proof of bounds*: Setting $d _ {n} := \log(n!/(n^{n+1/2}e^{-n}))$, we have $d _ {n} - d _ {n+1} = (n + \frac{1}{2})\log(1 + \frac{1}{n}) - 1 = \sum _ {k=1}^{\infty} \frac{t^{2k}}{2k+1}$ with $t := \frac{1}{2n+1} \in (0, \frac{1}{3}]$; since $(5/3)^{k-1}\cdot 3 \ge 2k + 1 \ge 3$ for all $k \ge 1$ (strict for $k \ge 3$), comparing with geometric series gives $\frac{1}{12n+1} - \frac{1}{12(n+1)+1} = \frac{1}{12n^{2}+14n+13/12} \lt \frac{1}{12n^{2}+12n+6/5} = \frac{t^{2}/3}{1 - 3t^{2}/5} \lt d _ {n} - d _ {n+1} \lt \frac{t^{2}/3}{1 - t^{2}} = \frac{1}{12n(n+1)} = \frac{1}{12n} - \frac{1}{12(n+1)}$, and telescoping over $n \ge N$ with $\lim _ {n \to \infty} d _ {n} = \frac{1}{2}\log(2\pi)$ (established in part 8 of Theorem A.28) yields $\frac{1}{12N+1} \lt d _ {N} - \frac{1}{2}\log(2\pi) \lt \frac{1}{12N}$.

**Note.** The book counts the successive positions in a class of 30 students and presents the theorem as the general solution. Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 423-423; proof lines 413-419; manuscript p. 12.

**Note (references).** (1) Robbins, Herbert (1955): “A remark on Stirling's formula,” *The American Mathematical Monthly*, 62, 26-29. · [DOI 10.2307/2308012](https://doi.org/10.2307/2308012)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L252-L256)

---

### Theorem 1.9

**Depends on:** Definition (1.11 permutation), Theorem 1.7, Definition (1.11 factorial notation)

**Regime.** Deterministic selection of K of N objects in order.

**Delivers.** Count of ordered selections without replacement.

**Statement.**
**Theorem 1.9** The number of **permutations** of a group of $N$ objects taken $K$ at a time is

$$
    P(N, K)=\frac{N!}{(N-K)!}
$$

**Proof.**
Suppose we are trying to select an ordered five-student team from a 30-student class for a competition. How many ordered groups of five can are there? The calculation is much the same as above, but we stop once the fifth position is filled. Thus the number is

$$
    30 \times 29 \times 28 \times 27 \times 26=\frac{30!}{25!} .
$$

**Note (addendum).** Mathematical completion: Requires integers $0 \le K \le N$ and a finite set $A$ of $N$ distinct objects (`Nat.descFactorial` and `Fintype.card_embedding_eq` in `Mathlib`; $\vert A\vert = N$); for $K \gt N$, there are ${0}$ without-replacement ordered selections of length $K$ by the pigeonhole principle, whereas $(N - K)!$ is undefined under Definition A.8. The printed calculation treats only $N = 30, K = 5$. For general $1 \le K \le N$, an ordered $K$-selection without replacement is an injective map $x : \lbrace1, \dots, K\rbrace \to A$; at step $1 \le k \le K$, $A \setminus \lbrace x _ {1}, \dots, x _ {k-1}\rbrace$ has constant cardinality $n _ {k} = N - k + 1$, so Theorem 1.7 gives $P(N, K) = \prod _ {k=1}^{K} (N - k + 1)$, and multiplying and dividing by $(N - K)! \ge 1$ (Definition A.8) yields $\frac{N!}{(N - K)!}$. At $K = 0$, ${0}! = 1$ gives $P(N, 0) = N!/N! = 1$ (the unique empty map $\varnothing \to A$), and at $K = N$, $P(N, N) = N!/0! = N!$ recovers Theorem 1.8; moreover, for $1 \le K \le N$, the ratio of without-replacement to with-replacement ordered counts satisfies $\frac{P(N, K)}{N^{K}} = \prod _ {j=0}^{K-1}(1 - \frac{j}{N}) \le \exp(-\frac{K(K - 1)}{2N})$.

**Note.** The preceding calculation stops the classroom permutation count at five places. The book then states the general solution. Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 433-437; proof lines 425-429; manuscript p. 12.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L258-L264)

---

### Definition (1.11 combination)

**Depends on:** none

**Statement.**
The third definition we introduce is **combinations**. A combination is an unordered group of objects.

**Note.** Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 439-439; manuscript p. 12.

---

### Theorem 1.10

**Depends on:** Definition (1.11 combination), Theorem 1.8, Theorem 1.9

**Regime.** Deterministic selection of K of N objects without regard to order.

**Delivers.** Binomial coefficient counting unordered selections.

**Statement.**
**Theorem 1.10** The number of **combinations** of a group of $N$ objects taken $K$ at a time is

$$
    \binom{N}{K}=\frac{N!}{K!(N-K)!} .
$$

**Proof.**
For example revisit the idea of sending a five-student team for a competition but now assume that the team is unordered. Then the question is: How many five-member teams can we construct from a class of 30 students? In general, how many groups of $K$ objects can be extracted from a group of $N$ objects? We call this the number of combinations.

The extreme cases are easy. If $K=1$ then there are $N$ combinations (each individual student). If $K=N$ then there is one combination (the entire class). The general answer can be found by noting that the number of ordered groups is the number of permutations $P(N, K)$. Each group of $K$ can be ordered $K!$ ways (since this is the number of permutations of a group of $K$ ). This means that the number of unordered groups is $P(N, K) / K!$. We have found the following.

**Note (addendum).** Mathematical completion: Requires integers $0 \le K \le N$ and a finite set $A$ of $N$ distinct objects (`Nat.choose` and `Finset.card_powersetCard` in `Mathlib`; $\vert A\vert = N$); for $K \lt 0$ or $K \gt N$, the number of $K$-element subsets of $A$ is ${0}$ (the convention adopted by `Nat.choose` in `Mathlib` for $K \gt N$), whereas the factorial ratio is undefined under Definition A.8. At $K = 0$ (omitted from the text's check of extreme cases, though needed in Theorem 1.11) and $K = N$, ${0}! = 1$ gives $\binom{N}{0} = \frac{N!}{0!\thinspace N!} = 1$ (the empty subset $\varnothing$) and $\binom{N}{N} = 1$ (the full set $A$). For any $0 \le K \le N$, let $ℐ _ {K}(A)$ be the set of injective $K$-tuples from $A$ ($\vert ℐ _ {K}(A)\vert = P(N, K)$ by Theorem 1.9) and $𝒫 _ {K}(A) := \lbrace B \subseteq A : \vert B\vert = K\rbrace$; the surjective map $\pi : ℐ _ {K}(A) \to 𝒫 _ {K}(A)$ sending $(x _ {1}, \dots, x _ {K}) \mapsto \lbrace x _ {1}, \dots, x _ {K}\rbrace$ has fiber $\pi^{-1}(\lbrace B\rbrace)$ equal to the set of bijections $\lbrace1, \dots, K\rbrace \to B$ of constant cardinality $K! \ge 1$ (Theorem 1.8), so $P(N, K) = \sum _ {B \in 𝒫 _ {K}(A)} \vert\pi^{-1}(\lbrace B\rbrace)\vert = \vert 𝒫 _ {K}(A)\vert\thinspace K!$ and hence $\vert 𝒫 _ {K}(A)\vert = \frac{P(N, K)}{K!} = \frac{N!}{K!(N - K)!}$. This immediately implies complement symmetry $\binom{N}{K} = \binom{N}{N - K}$ ($0 \le K \le N$), Pascal's recurrence $\binom{N}{K} = \binom{N - 1}{K - 1} + \binom{N - 1}{K}$ ($1 \le K \le N - 1$, partitioning $K$-subsets by whether a fixed $a _ {0} \in A$ is included), and via Stirling's formula (Theorem 1.8 and part 8 of Theorem A.28) the binary-entropy asymptotic $\binom{N}{K} = \frac{\exp(N H(p))}{\sqrt{2\pi N p(1 - p)}}(1 + O(\frac{1}{\min(K, N - K)}))$ for $1 \le K \le N - 1$ with $p := K/N$ and $H(p) := -p\log p - (1 - p)\log(1 - p)$.

**Note.** The paragraphs immediately before the theorem count ordered groups and divide by the number of orderings of each selected group. Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 444-448; proof lines 440-442; manuscript p. 12.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L266-L271)

---

### Definition (1.11 binomial coefficient)

**Depends on:** Definition (1.11 combination)

**Statement.**
The symbol $\binom{N}{K}$, in words " $N$ choose $K$ ", is a commonly-used notation for combinations. They are also known as the **binomial coefficients**. The latter name is because they are the coefficients from the binomial expansion.

**Note.** Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 450-450; manuscript p. 12.

---

### Theorem 1.11

**Depends on:** Theorem 1.10, Definition (1.11 binomial coefficient)

**Regime.** Deterministic algebra for a nonnegative integer exponent N.

**Delivers.** Finite polynomial expansion of a binomial power.

**Statement.**
**Theorem 1.11 Binomial Theorem**. For any integer $N \geq 0$

$$
    (a+b)^{N}=\sum _ {K=0}^{N}\binom{N}{K} a^{K} b^{N-K} .
$$

**Proof.**
Multiplying out, the expression

$$
    (a+b)^{N}=(a+b) \times \cdots \times(a+b) \qquad (1.2)
$$

is a polynomial in $a$ and $b$ with $2^{N}$ terms. Each term takes the form of the product of $K$ of the $a$ and $N-K$ of the $b$, thus of the form $a^{K} b^{N-K}$. The number of terms of this form is equal to the number of combinations of the $a$ 's, which is $\binom{N}{K}$. Consequently expression (1.2) equals $\sum _ {K=0}^{N}\binom{N}{K} a^{K} b^{N-K}$ as stated.

**Note (addendum).** Mathematical completion: Requires $a, b \in ℝ$ (or elements of any commutative semiring/ring, `Commute.add_pow` and `add_pow` in `Mathlib`: commutativity $a b = b a$ is essential to collect all mixed words with $K$ factors of $a$ and $N - K$ factors of $b$ into $a^{K}b^{N-K}$, failing for non-commuting matrices where $(A + B)^{2} = A^{2} + A B + B A + B^{2}$), together with the zero-exponent convention $x^{0} := 1$ for *all* $x \in ℝ$ including $0^{0} = 1$ (needed at $N = 0$, where $(a + b)^{0} = 1 = \binom{0}{0}a^{0}b^{0}$, and at the $K = 0$ and $K = N$ boundary terms whenever $a = 0$ or $b = 0$). For $N \ge 1$, iterated distributivity across the $N$ factors indexed by $\lbrace1, \dots, N\rbrace$ and $a b = b a$ give $\prod _ {i=1}^{N} (a + b) = \sum _ {I \subseteq \lbrace1,\dots,N\rbrace} a^{\vert I\vert}b^{N-\vert I\vert}$, and grouping subsets $I$ by cardinality $K = \vert I\vert \in \lbrace0, \dots, N\rbrace$ via Theorem 1.10 yields $\sum _ {K=0}^{N} \binom{N}{K}a^{K}b^{N-K}$ (equivalently, by induction on $N \ge 0$ using Pascal's recurrence $\binom{N}{K} = \binom{N-1}{K-1} + \binom{N-1}{K}$: $(a + b)^{N} = (a + b)\sum _ {j=0}^{N-1} \binom{N-1}{j}a^{j}b^{N-1-j} = a^{N} + \sum _ {K=1}^{N-1}(\binom{N-1}{K-1} + \binom{N-1}{K})a^{K}b^{N-K} + b^{N}$). Specializing $(a, b)$ gives $\sum _ {K=0}^{N} \binom{N}{K} = (1 + 1)^{N} = 2^{N}$, $\sum _ {K=0}^{N} (-1)^{K}\binom{N}{K} = (1 - 1)^{N} = 0$ for $N \ge 1$, and normalization $\sum _ {K=0}^{N} \binom{N}{K}p^{K}(1 - p)^{N-K} = (p + 1 - p)^{N} = 1$ for $p \in [0, 1]$ (cf. `Definition (3.4 binomial distribution)`).

**Note.** Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 452-456; proof lines 679-685; manuscript p. 12.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L273-L278)

---

### Definition (1.12 order and replacement)

**Depends on:** Definition (1.11 permutation), Definition (1.11 combination)

**Statement.**
The first question, of whether a number can repeat or not, is called "sampling with replacement" versus "sampling without replacement". In the actual Powerball game 69 ping-pong balls are numbered and put in a rotating air machine with a small exit. As the balls bounce around some find the exit. The first five to exit are the winning numbers. In this setting we have "sampling without replacement" as once a ball exits it is not among the remaining balls. A consequence for the lottery is that a winning ticket cannot have duplicate numbers. However, an alternative way to play the game would be to extract the first ball, replace it into the chamber, and repeat. This would be "sampling with replacement". In this game a winning ticket could have repeated numbers.

The second question, of whether the order matters, is the same as the distinction between permutations and combinations as discussed in the previous section. In the case of the Powerball game the balls emerge in a specific order. However, this order is ignored for the purpose of a winning ticket. This is the case of unordered sets. If the rules of the game were different the order could matter. If so we would use the tools of ordered sets.

**Note.** Section 1.12 Sampling With and Without Replacement. Source passage: Ch_01/Ch_01.md, lines 468-470; manuscript p. 13.

---

### Theorem 1.12

**Depends on:** Definition (1.11 binomial coefficient)

**Regime.** Deterministic counting of N-tuples of non-negative integers with sum K.

**Delivers.** Binomial coefficient counting weak compositions.

**Statement.**
**Theorem 1.12 Stars and Bars Theorem**. The number of $N$-tuples of non-negative integers whose sum is $K$ is equal to $\binom{N+K-1}{K}$.

**Proof.** Not proved in source. The book says: "The proof of the stars and bars theorem is omitted as it is rather tedious."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 1.12): Requires integers $N \ge 1$ and $K \ge 0$ (`Sym.card_sym_eq_choose` in `Mathlib`; then $N + K - 1 \ge K \ge 0$ so $\binom{N+K-1}{K}$ is well-defined under Theorem 1.10, whereas at $N = 0$ the unique empty ${0}$-tuple has sum ${0}$, giving ${1}$ solution if $K = 0$ and ${0}$ if $K \ge 1$, while $\binom{-1}{0}$ is undefined under Definition A.8; with truncated subtraction, $N + K - 1 := \max(N + K - 1, 0)$, and the convention $\binom{n}{K} = 0$ for $K \gt n$ used by `Nat.choose` in `Mathlib`, the formula $\binom{N+K-1}{K}$ returns exactly these two counts at $N = 0$, namely $\binom{0}{0} = 1$ and $\binom{K-1}{K} = 0$, so the Lean statement of this theorem needs no hypothesis $N \ge 1$). Let $W(N, K) := \lbrace(x _ {1}, \dots, x _ {N}) \in ℤ _ {\ge 0}^{N} : \sum _ {i=1}^{N} x _ {i} = K\rbrace$ and let $𝒫 _ {N-1}(M)$ denote the $(N - 1)$-element subsets of $M := \lbrace1, \dots, N + K - 1\rbrace$ (interpreting $M = \varnothing$ when $N = 1, K = 0$, where $\vert W(1, 0)\vert = \vert\lbrace(0)\rbrace\vert = 1 = \vert 𝒫 _ {0}(\varnothing)\vert = \binom{0}{0}$). Define $\Phi : W(N, K) \to 𝒫 _ {N-1}(M)$ by $\Phi(x _ {1}, \dots, x _ {N}) := \lbrace b _ {1}, \dots, b _ {N-1}\rbrace$ where $b _ {j} := j + \sum _ {i=1}^{j} x _ {i}$ for $1 \le j \le N - 1$ (positions of the $N - 1$ \"bars\" in a row of $K$ \"stars\" and $N - 1$ \"bars\", with $\Phi(x _ {1}) = \varnothing$ when $N = 1$). Since $x _ {i} \ge 0$ and $\sum _ {i=1}^{N-1} x _ {i} = K - x _ {N} \le K$, we have $b _ {j} - b _ {j-1} = 1 + x _ {j} \ge 1$ and $1 \le b _ {1} \lt b _ {2} \lt \cdots \lt b _ {N-1} \le N + K - 1$, so $\Phi(x _ {1}, \dots, x _ {N}) \in 𝒫 _ {N-1}(M)$. Conversely, for any $B \in 𝒫 _ {N-1}(M)$ written in strictly increasing order $1 \le b _ {1} \lt \cdots \lt b _ {N-1} \le N + K - 1$, set $b _ {0} := 0$, $b _ {N} := N + K$, and $\Psi(B) := (x _ {1}, \dots, x _ {N})$ with $x _ {i} := b _ {i} - b _ {i-1} - 1 \ge 0$ ($1 \le i \le N$); telescoping yields $\sum _ {i=1}^{N} x _ {i} = \sum _ {i=1}^{N}(b _ {i} - b _ {i-1}) - N = (b _ {N} - b _ {0}) - N = K$, so $\Psi(B) \in W(N, K)$. Direct substitution verifies $\Psi(\Phi(𝒙)) = 𝒙$ (since $b _ {i} - b _ {i-1} - 1 = x _ {i}$ for $1 \le i \le N - 1$ and $(N + K) - (N - 1 + \sum _ {i=1}^{N-1} x _ {i}) - 1 = K - \sum _ {i=1}^{N-1} x _ {i} = x _ {N}$) and $\Phi(\Psi(B)) = B$ (since $j + \sum _ {i=1}^{j}(b _ {i} - b _ {i-1} - 1) = b _ {j}$), establishing a bijection; hence Theorem 1.10 gives $\vert W(N, K)\vert = \vert 𝒫 _ {N-1}(M)\vert = \binom{N+K-1}{N-1} = \frac{(N+K-1)!}{(N-1)!\thinspace K!} = \binom{N+K-1}{K}$. (As an immediate corollary, for $K \ge N \ge 1$, substituting $y _ {i} := x _ {i} - 1 \ge 0$ bijects strictly positive integer $N$-tuples $\lbrace(x _ {1}, \dots, x _ {N}) \in ℤ _ {\ge 1}^{N} : \sum _ {i=1}^{N} x _ {i} = K\rbrace$ onto $W(N, K - N)$ of cardinality $\binom{K - 1}{K - N} = \binom{K - 1}{N - 1}$.)

**Note.** Section 1.12 Sampling With and Without Replacement. Source passage: Ch_01/Ch_01.md, lines 508-508; manuscript p. 14.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L282-L287). Also: [`theorem_1_12_tuples`](../../../lean/Hansen_PSE/Ch01.lean#L289-L309)

---

### Result (1.12 counts for four sampling schemes)

**Depends on:** Definition (1.12 order and replacement), Theorem 1.7, Theorem 1.9, Theorem 1.10, Theorem 1.12

**Regime.** Deterministic sampling of K items from N under the four order and replacement conventions.

**Delivers.** Numbers of ordered and unordered selections with and without replacement.

**Statement.**
Table 1.1: Number of possible arrangments of size $K$ from $N$ items

| &nbsp; | Without Replacement | With Replacement |
| :--- | :--- | :--- |
| Ordered | $\frac{N!}{(N-K)!}$ | $N^{K}$ |
| Unordered | $\binom{N}{K}$ | $\binom{N+K-1}{K}$ |

**Proof.**
We now describe the four sampling problems. We want to find the number of groups of size $K$ which can be taken from $N$ items, e.g. the number of five integers taken from the set ${\lbrace1, \ldots, 69\rbrace}$.

**Ordered, with replacement**. Consider selecting the items in sequence. The first item can be any of the $N$, the second can be any of the $N$, the third can be any of the $N$, etc. So by the counting rule the total number of possible groups is

$$
    N \times N \times \cdots \times N=N^{K} .
$$

In the powerball example this is

$$
    69^{5}=1,564,031,359 .
$$

This is a very large number of potential tickets!

**Ordered, without replacement**. This is the number of permutations $P(N, K)=N!/(N-K)!$ In the powerball example this is

$$
    \frac{69!}{(69-5)!}=\frac{69!}{64!}=69 \times 68 \times 67 \times 66 \times 65=1,348,621,560 .
$$

This is nearly as large as the case with replacement.

**Unordered, without replacement**. This is the number of combinations $N!/ K!(N-K)!$ In the powerball example this is

$$
    \frac{69!}{5!(69-5)!}=11,238,513 .
$$

This is a large number but considerably smaller than the cases of ordered sampling.

**Unordered, with replacement**. This is a tricky computation. It is not $N^{K}$ (ordered with replacement) divided by $K!$ because the number of orderings per group depends on whether or not there are repeats.

The trick is to recast the question as a different problem. It turns out that the number we are looking for is the same as the number of $N$-tuples of non-negative integers $\left\lbrace x _ {1}, \ldots, x _ {N}\right\rbrace$ whose sum is $K$. To see this, a lottery ticket (unordered with replacement) can be represented by the number of "1's" $x _ {1}$, the number of "2's" $x _ {2}$, the number of "3's" $x _ {3}$, etc, and we know that the sum of these numbers ( $x _ {1}+\cdots+x _ {N}$ ) must equal $K$. The solution has a clever name based on the original proof notation.

The proof of the stars and bars theorem is omitted as it is rather tedious.
It does give us the answer to the question we started to address, namely the number of unordered sets taken with replacement. In the powerball example this is

$$
    \binom{69+5-1}{5}=\frac{73!}{5!68!}=15,020,334 .
$$

**Note (printed slip).** In the ordered, with replacement case of the argument the text prints $69^{5}=1,564,031,359$. The correct value is ${1,564,031,349}$; the formula $N^{K}$ in the table is not affected.

**Note (addendum).** Mathematical completion: Assume a population of $N$ distinct items. Each cell of Table 1.1 carries its own integer domain constraint: without replacement (ordered $\frac{N!}{(N-K)!}$ and unordered $\binom{N}{K}$) requires $0 \le K \le N$ (with ${0}$ samples for $K \gt N$); ordered with replacement ($N^{K}$) holds for all $N \ge 0, K \ge 0$ under $0^{0} = 1$; and unordered with replacement ($\binom{N+K-1}{K}$, counting $\text{size-}K$ multisets via the multiplicity bijection $M \mapsto (\text{mult} _ {M}(1), \dots, \text{mult} _ {M}(N)) \in W(N, K)$ and Theorem 1.12) requires $N \ge 1$ and $K \ge 0$ under Definition A.8, although with truncated subtraction and the convention $\binom{n}{K} = 0$ for $K \gt n$ (as in `Nat.choose` in `Mathlib`) it also holds at $N = 0$, where there is one empty multiset if $K = 0$ and none if $K \ge 1$. Crucially for probability models, under fair sequential sampling *without* replacement (a finite exchangeable urn sequence in Kallenberg (2005, Proposition 1.8)), all $P(N, K)$ ordered $K$-tuples have equal probability ${1}/P(N, K)$ and every unordered $K$-subset corresponds to exactly $K!$ ordered tuples, so all $\binom{N}{K}$ unordered subsets are also equally likely with probability $\binom{N}{K}^{-1}$; by contrast, under fair independent sampling *with* replacement (i.i.d. uniform draws, cf. Definition 6.2), all $N^{K}$ ordered $K$-tuples have equal probability $N^{-K}$, whereas for $N \ge 2$ and $K \ge 2$ the $\binom{N+K-1}{K}$ unordered multisets are **not** equally likely: a multiset with multiplicities $(x _ {1}, \dots, x _ {N}) \in W(N, K)$ corresponds to $\frac{K!}{x _ {1}!\cdots x _ {N}!}$ ordered tuples (`Definition (3.5 multinomial counts)`) and therefore has multinomial probability $\frac{K!}{x _ {1}!\cdots x _ {N}!}N^{-K}$ rather than $\binom{N+K-1}{K}^{-1}$ (and when $1 \le K \le N$, the eventwise total-variation distance $\sup _ {E} \vert ℙ _ {\text{wo}}[E] - ℙ _ {\text{wr}}[E]\vert$ between the ordered without-replacement and i.i.d. with-replacement laws is at most $\frac{K(K - 1)}{2N}$, corresponding to signed-measure norm $\le \frac{K(K - 1)}{N}$ in Kallenberg (2005, Proposition 1.9)).

**Note.** The four run-ins explain the counting arguments with the Powerball numbers. The last reduces the count to the nonnegative integer tuples counted by the stars and bars theorem. Section 1.12 Sampling With and Without Replacement. Source passage: Ch_01/Ch_01.md, lines 519-524; proof lines 472-506, 510-515; manuscript p. 14.

**Note (references).** (1) Kallenberg, Olav (2005): *Probabilistic Symmetries and Invariance Principles*, Springer. · [DOI 10.1007/0-387-28861-9](https://doi.org/10.1007/0-387-28861-9) · [ISBN 978-0-387-25115-8](https://openlibrary.org/isbn/9780387251158)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L311-L327). Also: [`result_1_12_counts_four_sampling_schemes_factorial`](../../../lean/Hansen_PSE/Ch01.lean#L329-L341)

---

### Definition 1.5

**Depends on:** Definition 1.2, Definition 1.6

**Statement.**
**Definition 1.5** A **probability function** $ℙ$ is a function from a sigma field $ℬ$ to the real line which satisfies the Axioms of Probability.

**Note (addendum).** Mathematical completion: In measure-theoretic probability (`MeasureTheory.MeasureSpace` and `MeasureTheory.IsProbabilityMeasure` in `Mathlib`; Kolmogorov (1933); Bass (2024, Definition 3.1); Davidson (1994, Definition 7.1)), a **probability space** is an ordered triple $(S, ℬ, ℙ)$ where $S \ne \varnothing$ is the sample space, $ℬ \subseteq 𝒫(S)$ is a sigma field on $S$ (Definition 1.6), and $ℙ : ℬ \to [0, 1]$ satisfies axioms 1–3 of Definition 1.2 for all $A, A _ {j} \in ℬ$. Closure of $ℬ$ under complements and countable unions guarantees $S = \varnothing^{c} \in ℬ$ and $\bigcup _ {j=1}^{\infty} A _ {j} \in ℬ$ whenever $A _ {1}, A _ {2}, \dots \in ℬ$, so axioms 2 and 3 of Definition 1.2 are well-typed even when $ℬ \subsetneq 𝒫(S)$ excludes non-measurable sets (Vitali (1905); Bass (2024, Theorem 4.16)). Moreover, by Carathéodory's extension theorem (Bass (2024, Theorem 4.17)) and Dynkin's $\pi\text{-}\lambda$ uniqueness theorem (Davidson (1994, Theorem 1.27); Davidson (1994, Theorem 3.13)), a countably additive pre-probability on an algebra generating $ℬ$ extends uniquely to $ℬ$, and any two probability measures on $(S, ℬ)$ agreeing on an intersection-closed generator ($\pi$-system) $𝒞$ with $\sigma(𝒞) = ℬ$ coincide on all of $ℬ$ (for instance, $𝒞 = \lbrace(-\infty, y] : y \in ℝ\rbrace$ on $(ℝ, ℬ(ℝ))$, so a cumulative distribution function uniquely determines the Borel probability law; cf. `hansen_2022_econometrics :: Definition (2.2 probability distribution)`).

**Note.** Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 585-585; manuscript p. 16.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Kolmogoroff, Andrei N. (1933): *Grundbegriffe der Wahrscheinlichkeitsrechnung*, Springer. · [DOI 10.1007/978-3-642-49888-6](https://doi.org/10.1007/978-3-642-49888-6) (5) Vitali, Giuseppe (1905): *Sul problema della misura dei gruppi di punti di una retta*, Tipografia Gamberini e Parmeggiani, Bologna. · No DOI, ISBN or JSTOR identifier found.

---

### Definition 1.6

**Depends on:** Definition 1.1

**Statement.**
**Definition 1.6** A collection $ℬ$ of sets is called a **sigma field** if it satisfies the following three properties:

1. $\varnothing \in ℬ$.
2. If $A \in ℬ$ then $A^{c} \in ℬ$.
3. If $A _ {1}, A _ {2}, \ldots \in ℬ$ then $\bigcup _ {i=1}^{\infty} A _ {i} \in ℬ$.

**Note (addendum).** Mathematical completion: A sigma field $ℬ$ (`MeasurableSpace` in `Mathlib`; Bass (2024, Definition 2.1)) is defined relative to a fixed ambient sample space $S$, meaning $ℬ \subseteq 𝒫(S)$ and $A^{c} := S \setminus A$ in property 2. Properties 1–3 immediately imply closure under all countable Boolean set operations: (1) $S = \varnothing^{c} \in ℬ$ (by properties 1 and 2); (2) finite unions $\bigcup _ {i=1}^{n} A _ {i} \in ℬ$ (setting $A _ {i} = \varnothing$ for $i \gt n$ in property 3); (3) countable intersections $\bigcap _ {i=1}^{\infty} A _ {i} = (\bigcup _ {i=1}^{\infty} A _ {i}^{c})^{c} \in ℬ$ by De Morgan's law (Davidson (1994, Theorem 1.1)) and properties 2 and 3 (and finite intersections by setting $A _ {i} = S$ for $i \gt n$); (4) set differences $A \setminus B = A \cap B^{c} \in ℬ$ and symmetric differences $A \triangle B := (A \setminus B) \cup (B \setminus A) \in ℬ$; and (5) tail limit events $\limsup _ {n} A _ {n} := \bigcap _ {n=1}^{\infty}\bigcup _ {k=n}^{\infty} A _ {k} \in ℬ$ and $\liminf _ {n} A _ {n} := \bigcup _ {n=1}^{\infty}\bigcap _ {k=n}^{\infty} A _ {k} \in ℬ$. By contrast, a sigma field need not be closed under *uncountable* unions: on $ℝ$, every singleton $\lbrace x\rbrace$ belongs to the Borel sigma field $ℬ(ℝ)$ (Definition 1.7), yet uncountable unions of singletons include Vitali non-Borel sets (Bass (2024, Theorem 4.16)).

**Note.** The book also calls a sigma field a “sigma algebra”. Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 591-595; manuscript p. 16.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Definition 1.7

**Depends on:** Definition 1.6

**Statement.**
**Definition 1.7** The **Borel sigma field** is the smallest sigma field on $ℝ$ containing all open intervals ( $a, b$ ). It contains all open intervals and closed intervals, and their countable unions, intersections, and complements.

**Note (addendum).** Mathematical completion: Let $𝒞 := \lbrace(a, b) : a, b \in ℝ,\thinspace a \lt b\rbrace$ (`borel ℝ` via `MeasurableSpace.generateFrom` in `Mathlib`; Bass (2024, Proposition 2.8); Davidson (1994, Example 1.21)). Because $𝒫(ℝ)$ is a sigma field containing $𝒞$ and any nonempty intersection of sigma fields on $ℝ$ is again a sigma field on $ℝ$ (Bass (2024, Lemma 2.7)), the Borel sigma field $ℬ(ℝ) := \bigcap\lbrace ℱ \subseteq 𝒫(ℝ) : ℱ \text{ is a sigma field on }ℝ\text{ and }𝒞 \subseteq ℱ\rbrace$ exists uniquely. Closed intervals $[a, b]$ ($a \le b$, including singletons $\lbrace a\rbrace = [a, a]$) belong to $ℬ(ℝ)$ via $[a, b] = \bigcap _ {n=1}^{\infty} (a - 1/n, b + 1/n)$, open rays via $(a, \infty) = \bigcup _ {n=1}^{\infty} (a, a + n)$ and $(-\infty, b) = \bigcup _ {n=1}^{\infty} (b - n, b)$, closed rays via $(-\infty, b] = (b, \infty)^{c}$ (so $\lbrace(-\infty, b] : b \in ℝ\rbrace$ and $\lbrace(-\infty, q] : q \in ℚ\rbrace$ generate the exact same $ℬ(ℝ)$, since $(a, b) = (\bigcup _ {n=1}^{\infty}(-\infty, b - 1/n]) \setminus (-\infty, a]$ for $a \lt b$), half-open intervals via $(a, b] = (-\infty, b] \cap (a, \infty)$, and arbitrary open sets $U \subseteq ℝ$ via $U = \bigcup _ {(p, q) \in ℚ^{2} : (p, q) \subseteq U} (p, q)$ (cf. Bass (2024, Proposition 1.5)). Note that the second sentence of Definition 1.7 means $ℬ(ℝ)$ is *closed* under complements and countable unions/intersections (requiring transfinite iteration over all countable ordinals $\alpha \lt \omega _ {1}$), not exhausted by a single round of countable operations on intervals.

**Note.** Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 601-601; manuscript p. 16.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Definition (1.14 generated sigma field)

**Depends on:** Definition 1.6

**Statement.**
A sigma-field can be **generated** from a finite collection of events by taking all unions, intersections, and complements.

**Note (addendum).** The book describes generation for a finite collection only, and the closing paragraph of Section 1.14 says that with an infinite number of events “it may not be possible to generate a sigma field through set operations”. This should not be read as saying that a generated sigma field may fail to exist: every collection of subsets of $S$, finite or infinite, generates a sigma field, namely the smallest sigma field containing it (the intersection of all sigma fields that contain the collection). Definition 1.7 is an instance, with the infinitely many open intervals as the generating collection.

**Note (addendum).** Mathematical completion: Complementing the addendum that *every* collection $𝒢 \subseteq 𝒫(S)$ (finite or infinite) generates a unique smallest sigma field $\sigma(𝒢) := \bigcap\lbrace ℱ \subseteq 𝒫(S) : ℱ \text{ is a sigma field on } S \text{ and } 𝒢 \subseteq ℱ\rbrace$ (`MeasurableSpace.generateFrom` in `Mathlib`; Bass (2024, Lemma 2.7)), when $𝒢 = \lbrace E _ {1}, \dots, E _ {m}\rbrace \subseteq 𝒫(S)$ is finite, finitary unions, intersections, and complements do suffice to construct $\sigma(𝒢)$ explicitly (Bass (2024, Example 2.6); Davidson (1994, Theorem 1.20)): for each $\varepsilon = (\varepsilon _ {1}, \dots, \varepsilon _ {m}) \in \lbrace0, 1\rbrace^{m}$, define the intersection atom $C _ {\varepsilon} := \bigcap _ {k=1}^{m} E _ {k}^{\varepsilon _ {k}}$ where $E _ {k}^{1} := E _ {k}$ and $E _ {k}^{0} := S \setminus E _ {k}$. Distinct $\varepsilon \ne \varepsilon^{\prime}$ disagree at some coordinate $k$, so $C _ {\varepsilon} \cap C _ {\varepsilon^{\prime}} = \varnothing$, and every $\omega \in S$ belongs to $C _ {(\mathbb{1} _ {E _ {1}}(\omega), \dots, \mathbb{1} _ {E _ {m}}(\omega))}$; thus the $r \le 2^{m}$ nonempty atoms partition $S$, each $E _ {k} = \bigcup _ {\varepsilon : \varepsilon _ {k}=1} C _ {\varepsilon}$, and $\sigma(𝒢)$ consists of all $2^{r} \le 2^{2^{m}}$ unions of subcollections of these nonempty atoms (with the empty union equal to $\varnothing$), where every countable union automatically reduces to a finite union (whereas any infinite sigma field has uncountable cardinality $\ge 2^{\aleph _ {0}}$ by Davidson (1994, Theorem 1.20)).

**Note.** Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 603-603; manuscript p. 17.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

[Previous part](part_01.md) · End of [`ch01`](../ch01.md)
