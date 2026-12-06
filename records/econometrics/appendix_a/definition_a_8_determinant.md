[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.8 determinant)

**Depends on:** Definition (A.1 square symmetric diagonal and triangular matrices)

**Statement.**
The **determinant** is a measure of the volume of a square matrix. It is written as $\mathop{\mathrm{det}}\nolimits 𝑨$ or $\vert 𝑨\vert$. In this textbook we use $\mathop{\mathrm{det}}\nolimits 𝑨$ for clarity.

While the determinant is widely used, its precise definition is rarely needed. However, we present the definition here for completeness. Let $𝑨=\left(a _ {i j}\right)$ be a $k \times k$ matrix. Let $\pi=\left(j _ {1}, \ldots, j _ {k}\right)$ denote a permutation of $(1, \ldots, k)$. There are $k!$ such permutations. There is a unique count of the number of inversions of the indices of such permutations (relative to the natural order ( $1, \ldots, k$ ), and let $\varepsilon _ {\pi}=+1$ if this count is even and $\varepsilon _ {\pi}=-1$ if the count is odd. Then the determinant of $𝑨$ is defined as

$$
    \mathop{\mathrm{det}}\nolimits 𝑨=\sum _ {\pi} \varepsilon _ {\pi} a _ {1 j _ {1}} a _ {2 j _ {2}} \cdots a _ {k j _ {k}} .
$$

**Note (addendum).** Mathematical completion: Formally, for $\pi = (j _ {1}, \dots, j _ {k})$ in the symmetric group $S _ {k}$ of bijections on $\lbrace1, \dots, k\rbrace$ (`Equiv.Perm (Fin k)` in `Mathlib`, `Matrix.det_apply`), the inversion count is $\mathop{\mathrm{inv}}\nolimits(\pi) := \vert\lbrace(u, v) : 1 \le u \lt v \le k,\mkern5mu \pi(u) \gt \pi(v)\rbrace\vert$, and the permutation sign $\varepsilon _ {\pi} := (-1)^{\mathop{\mathrm{inv}}\nolimits(\pi)} \in \lbrace+1, -1\rbrace = \prod _ {1 \le u \lt v \le k} \frac{\pi(v) - \pi(u)}{v - u}$ is a group homomorphism $\varepsilon _ {\pi \circ \sigma} = \varepsilon _ {\pi}\varepsilon _ {\sigma}$ satisfying $\varepsilon _ {\pi^{-1}} = \varepsilon _ {\pi}$ and $\varepsilon _ {\pi \circ (u\thinspace v)} = -\varepsilon _ {\pi}$ for every transposition $(u\thinspace v)$ ($u \ne v$). Geometrically, $\mathop{\mathrm{det}}\nolimits 𝑨 \in ℝ$ is the *signed* volume scaling factor of $𝑨$ on $ℝ^{k}$, while the unsigned $k$-dimensional Lebesgue volume of $𝑨([0, 1]^{k})$ is $\vert\mathop{\mathrm{det}}\nolimits 𝑨\vert$.

**Note.** Section A.8 Determinant. Source passage: Appendix_A/Appendix_A.md, lines 385-391; manuscript p. 963.
