[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.12

**Depends on:** Definition 6.2

**Regime.** Convergence in distribution and a common upper bound on the expected norms.

**Delivers.** The limit vector satisfies the same first absolute moment bound.

**Statement.**
**Theorem 6.12** If $Z _ {n} \xrightarrow[d]{ } Z$ and $𝔼\left\Vert Z _ {n}\right\Vert \leq C$ then $𝔼\Vert Z\Vert \leq C$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted proof of weak-limit moment bound): Let $Z _ {n} : (\Omega _ {n}, ℱ _ {n}, ℙ _ {n}) \to ℝ^{k}$ and $Z : (\Omega, ℱ, ℙ) \to ℝ^{k}$ ($k \ge 1$) satisfy $Z _ {n} \xrightarrow{d} Z$ and $𝔼\Vert Z _ {n}\Vert \le C$ for all $n \ge 1$—more generally, $\liminf _ {n \to \infty} 𝔼\Vert Z _ {n}\Vert \le C$ with $C \in [0, \infty)$ (strict inequality $𝔼\Vert Z\Vert \lt \lim _ {n \to \infty} 𝔼\Vert Z _ {n}\Vert$ can occur without uniform integrability: for scalar $ℙ[Z _ {n} = n] = 1/n$ and $ℙ[Z _ {n} = 0] = 1 - 1/n$, $Z _ {n} \xrightarrow{d} 0 = Z$ and $𝔼\vert Z _ {n}\vert = 1$ while $𝔼\vert Z\vert = 0 \lt 1$). *Proof* (Billingsley (1999, Theorem 3.4); van der Vaart (1998, Lemma 2.2); cf. `hansen_2022_probabilitystatistics :: Theorem 9.8`): Fix any truncation threshold $M \in (0, \infty)$ and define $f _ {M} : ℝ^{k} \to [0, M]$ by $f _ {M}(z) := \Vert z\Vert \wedge M = \min(\Vert z\Vert, M)$. Because $z \mapsto \Vert z\Vert$ and $u \mapsto \min(u, M)$ are continuous, $f _ {M}$ is continuous and bounded ($0 \le f _ {M}(z) \le M$). By the Portmanteau characterization of `Definition 6.2`, $Z _ {n} \xrightarrow{d} Z$ implies $𝔼[\Vert Z\Vert \wedge M] = \lim _ {n \to \infty} 𝔼[\Vert Z _ {n}\Vert \wedge M]$. Since $\Vert Z _ {n}\Vert \wedge M \le \Vert Z _ {n}\Vert$ pointwise, $𝔼[\Vert Z _ {n}\Vert \wedge M] \le 𝔼\Vert Z _ {n}\Vert$ for every $n$, yielding $𝔼[\Vert Z\Vert \wedge M] \le \liminf _ {n \to \infty} 𝔼\Vert Z _ {n}\Vert \le C$ for every $M \gt 0$. Letting $m \to \infty$ along $ℕ _ {\gt0}$, we have $0 \le \Vert Z\Vert \wedge m \uparrow \Vert Z\Vert$ pointwise on $\Omega$, so the Monotone Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.25`) gives $𝔼\Vert Z\Vert = \lim _ {m \to \infty} 𝔼[\Vert Z\Vert \wedge m] \le C$.

**Note.** Section 6.8 Convergence of Moments. Source passage: Ch_06/Ch_06.md, lines 181-181; manuscript p. 161.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L565-L577). Also: [`theorem_6_12_liminf`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L579-L591)
