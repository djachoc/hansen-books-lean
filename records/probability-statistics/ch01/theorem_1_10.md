[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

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
