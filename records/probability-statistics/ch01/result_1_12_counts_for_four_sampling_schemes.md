[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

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
