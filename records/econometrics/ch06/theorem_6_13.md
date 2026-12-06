[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.13

**Depends on:** Definition 6.4

**Regime.** A uniform finite bound on moments of order 1 + δ for some δ > 0.

**Delivers.** Uniform integrability of the random vectors.

**Statement.**
**Theorem 6.13** If for some $\delta\gt0, 𝔼\left\Vert Z _ {n}\right\Vert^{1+\delta} \leq C\lt\infty$, then $Z _ {n}$ is uniformly integrable.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (sharpness and omitted proof): Assume $(Z _ {n}) _ {n \ge 1}$ are Borel-measurable $ℝ^{k}$-valued random vectors ($k \ge 1$) satisfying $\sup _ {n \ge 1} 𝔼\Vert Z _ {n}\Vert^{1+\delta} \le C \lt \infty$ for fixed ${\delta \gt 0}$ and $C \in [0, \infty)$ independent of $n$ (establishing $\sup _ {n \ge 1}$ uniform integrability; $\limsup _ {n \to \infty} 𝔼\Vert Z _ {n}\Vert^{1+\delta} \le C$ with $𝔼\Vert Z _ {n}\Vert \lt \infty$ suffices for `Definition 6.4`). The strict inequality ${\delta \gt 0}$ is sharp: at $\delta = 0$, scalar $Z _ {n}$ with $ℙ[Z _ {n} = n] = 1/n$ and $ℙ[Z _ {n} = 0] = 1 - 1/n$ satisfies $𝔼\vert Z _ {n}\vert = 1 \le 1$ for all $n$, yet $𝔼[\vert Z _ {n}\vert\mathbb{1}\lbrace\vert Z _ {n}\vert \gt M\rbrace] = 1$ for all $n \gt M$, failing `Definition 6.4`. *Proof* (Billingsley (1999, p. 31); cf. `hansen_2022_probabilitystatistics :: Theorem 9.6`): By Hölder's inequality, $𝔼\Vert Z _ {n}\Vert \le (𝔼\Vert Z _ {n}\Vert^{1+\delta})^{1/(1+\delta)} \le C^{1/(1+\delta)} \lt \infty$ for all $n \ge 1$. Fix any $M \gt 0$. Pointwise on $\Omega _ {n}$, if $\Vert Z _ {n}\Vert \le M$ then $\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace = 0 \le M^{-\delta}\Vert Z _ {n}\Vert^{1+\delta}$, whereas if $\Vert Z _ {n}\Vert \gt M \gt 0$ then ${\delta \gt 0}$ implies $\Vert Z _ {n}\Vert^{\delta} \gt M^{\delta}$ and hence $\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace \le M^{-\delta}\Vert Z _ {n}\Vert^{1+\delta}\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace \le M^{-\delta}\Vert Z _ {n}\Vert^{1+\delta}$ (avoiding division by $\Vert Z _ {n}\Vert^{\delta}$ on $\lbrace Z _ {n} = 0\rbrace$). Taking expectations and the supremum over $n \ge 1$ gives $0 \le \limsup _ {n \to \infty} 𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace] \le \sup _ {n \ge 1} 𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace] \le CM^{-\delta} \to 0$ as $M \to \infty$ since ${\delta \gt 0}$.

**Note.** Section 6.8 Convergence of Moments. Source passage: Ch_06/Ch_06.md, lines 189-189; manuscript p. 161.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L786-L819). Also: [`theorem_6_13_limsup`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L821-L859)
