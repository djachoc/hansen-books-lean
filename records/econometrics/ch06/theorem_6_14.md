[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.14

**Depends on:** Definition 6.2, Definition 6.4

**Regime.** Convergence in distribution and uniform integrability.

**Delivers.** Convergence of expectations to the expectation of the distributional limit.

**Statement.**
**Theorem 6.14** If $Z _ {n} \xrightarrow[d]{ } Z$ and $Z _ {n}$ is uniformly integrable then $𝔼\left[Z _ {n}\right] \longrightarrow 𝔼[Z]$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (omitted proof of vector moment convergence): Assume $Z _ {n} : (\Omega _ {n}, ℱ _ {n}, ℙ _ {n}) \to ℝ^{k}$ and $Z : (\Omega, ℱ, ℙ) \to ℝ^{k}$ ($k \ge 1$) satisfy $Z _ {n} \xrightarrow{d} Z$, $𝔼\Vert Z _ {n}\Vert \lt \infty$ for all sufficiently large $n$, and `Definition 6.4` (uniform integrability is indispensable: for $ℙ[Z _ {n} = n] = 1/n$ and $ℙ[Z _ {n} = 0] = 1 - 1/n$, $Z _ {n} \xrightarrow{d} 0 = Z$ while $𝔼[Z _ {n}] = 1 \not\to 0 = 𝔼[Z]$). *Proof* (Billingsley (1999, Theorem 3.5); van der Vaart (1998, Theorem 2.20); cf. `hansen_2022_probabilitystatistics :: Theorem 9.9`): First, by `Definition 6.4`, there exist $M _ {0} \gt 0$ and $N _ {0} \in ℕ$ such that $𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M _ {0}\rbrace] \le 1$ for all $n \ge N _ {0}$, so $𝔼\Vert Z _ {n}\Vert \le M _ {0} + 1$ for $n \ge N _ {0}$ and `Theorem 6.12` yields $𝔼\Vert Z\Vert \le M _ {0} + 1 \lt \infty$ (ensuring $𝔼[Z] \in ℝ^{k}$ is finite). For each $M \gt 0$, define the bounded continuous radial retraction $\psi _ {M} : ℝ^{k} \to ℝ^{k}$ by $\psi _ {M}(z) := z$ if $\Vert z\Vert \le M$ and $\psi _ {M}(z) := (M/\Vert z\Vert)z$ if $\Vert z\Vert \gt M$; then $\Vert\psi _ {M}(z)\Vert \le M$ and $\Vert z - \psi _ {M}(z)\Vert = (\Vert z\Vert - M)\mathbb{1}\lbrace\Vert z\Vert \gt M\rbrace \le \Vert z\Vert\mathbb{1}\lbrace\Vert z\Vert \gt M\rbrace$ for all $z \in ℝ^{k}$. Fix ${\epsilon \gt 0}$. By `hansen_2022_probabilitystatistics :: Theorem A.26` applied to $\Vert Z\Vert \in L^{1}$ and `Definition 6.4` applied to $(Z _ {n})$, there exist $M \gt 0$ and $N _ {1} \ge N _ {0}$ such that $𝔼[\Vert Z\Vert\mathbb{1}\lbrace\Vert Z\Vert \gt M\rbrace] \le \epsilon/3$ and $𝔼[\Vert Z _ {n}\Vert\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt M\rbrace] \le \epsilon/3$ for all $n \ge N _ {1}$, whence $\Vert 𝔼[Z] - 𝔼[\psi _ {M}(Z)]\Vert \le \epsilon/3$ and $\Vert 𝔼[Z _ {n}] - 𝔼[\psi _ {M}(Z _ {n})]\Vert \le \epsilon/3$ for $n \ge N _ {1}$. Because each coordinate $\psi _ {M,j} : ℝ^{k} \to [-M, M]$ ($1 \le j \le k$) is bounded and continuous, Portmanteau (`Definition 6.2`) gives $𝔼[\psi _ {M}(Z _ {n})] \to 𝔼[\psi _ {M}(Z)]$ in $ℝ^{k}$, so $\Vert 𝔼[\psi _ {M}(Z _ {n})] - 𝔼[\psi _ {M}(Z)]\Vert \le \epsilon/3$ for all $n \ge N _ {2} \ge N _ {1}$. Evaluating norms in $ℝ^{k}$ (without subtracting $Z _ {n} - Z$ across distinct probability spaces) yields $\Vert 𝔼[Z _ {n}] - 𝔼[Z]\Vert \le \Vert 𝔼[Z _ {n}] - 𝔼[\psi _ {M}(Z _ {n})]\Vert + \Vert 𝔼[\psi _ {M}(Z _ {n})] - 𝔼[\psi _ {M}(Z)]\Vert + \Vert 𝔼[\psi _ {M}(Z)] - 𝔼[Z]\Vert \le \epsilon$ for all $n \ge N _ {2}$ (when $Z _ {n} \xrightarrow{p} Z$ on a common probability space, applying this to $\Vert Z _ {n} - Z\Vert \xrightarrow{d} 0$ yields Vitali's $L^{1}$ convergence theorem $𝔼\Vert Z _ {n} - Z\Vert \to 0$).

**Note.** Section 6.8 Convergence of Moments. Source passage: Ch_06/Ch_06.md, lines 191-191; manuscript p. 161.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L1058-L1116). Also: [`theorem_6_14_of_asympUI`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L1118-L1156)
