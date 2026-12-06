[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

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
