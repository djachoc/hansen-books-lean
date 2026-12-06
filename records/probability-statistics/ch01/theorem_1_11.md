[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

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
