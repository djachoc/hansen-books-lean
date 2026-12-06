[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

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
