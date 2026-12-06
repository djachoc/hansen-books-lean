[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.6

**Depends on:** Definition 6.1

**Regime.** Convergence in probability to a constant c and continuity of the map at c. No moment condition.

**Delivers.** Convergence in probability of the transformed vector to the transformed constant.

**Statement.**
**Theorem 6.6 Continuous Mapping Theorem (CMT)**. Let $Z _ {n} \in ℝ^{k}$ and $g(u)$ : $ℝ^{k} \rightarrow ℝ^{q}$. If $Z _ {n} \xrightarrow[p]{ } c$ as $n \rightarrow \infty$ and $g(u)$ is continuous at $c$ then $g\left(Z _ {n}\right) \xrightarrow[p]{ } g(c)$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (measurability hypothesis and omitted proof): Assume $Z _ {n} : (\Omega _ {n}, ℱ _ {n}, ℙ _ {n}) \to ℝ^{k}$ ($n \ge 1$) are Borel measurable, $c \in ℝ^{k}$ is deterministic, and $g : ℝ^{k} \to ℝ^{q}$ ($k, q \ge 1$) is $(ℬ(ℝ^{k}), ℬ(ℝ^{q}))$-measurable as well as continuous at $c$: continuity at $c$ alone without Borel measurability away from $c$ does not make $g(Z _ {n})$ measurable (for $Z _ {n} \sim \mathrm{N}(0, 1/n) \xrightarrow{p} 0$ and a non-Borel set $E \subset [1, 2]$, $g(u) = u\mathbb{1} _ {E}(u)$ vanishes on $(-1, 1)$ and so is smooth at ${0}$, yet $\lbrace g(Z _ {n}) \gt 1/2\rbrace = \lbrace Z _ {n} \in E\rbrace$ is not an event; if $g$ is defined on an open subset $U \subseteq ℝ^{k}$ containing $c$, extending $g$ Borel-measurably outside $U$ makes $g(Z _ {n})$ well-defined at every finite $n$), while dropping continuity at $c$ fails (for $Z _ {n} = 1/n \xrightarrow{p} 0$ and $g(u) = \mathbb{1}\lbrace u \gt 0\rbrace$, $g(Z _ {n}) = 1 \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0 = g(0){}$). *Proof* (cf. `hansen_2022_probabilitystatistics :: Theorem 7.7`): Fix any ${\epsilon \gt 0}$. By continuity of $g$ at $c$, there exists ${\delta \gt 0}$ such that $\Vert u - c\Vert \le \delta \implies \Vert g(u) - g(c)\Vert \le \epsilon$ (with $\lbrace u : \Vert u - c\Vert \le \delta\rbrace \subseteq U$ when $g$ is extended from open $U \ni c$). Thus $\lbrace\Vert Z _ {n} - c\Vert \le \delta\rbrace \subseteq \lbrace\Vert g(Z _ {n}) - g(c)\Vert \le \epsilon\rbrace$ for all $n \ge 1$, so monotonicity of probability and `Definition 6.1` give $1 \ge ℙ[\Vert g(Z _ {n}) - g(c)\Vert \le \epsilon] \ge ℙ[\Vert Z _ {n} - c\Vert \le \delta] \to 1$, proving $g(Z _ {n}) \xrightarrow{p} g(c)$. More generally (van der Vaart (1998, Theorem 2.3)), if $Z _ {n} \xrightarrow{p} Z$ on a common probability space and $ℙ[Z \in D _ {g}] = 0$, then $g(Z _ {n}) \xrightarrow{p} g(Z)$.

**Note.** Section 6.5 Continuous Mapping Theorem and Delta Method. Source passage: Ch_06/Ch_06.md, lines 89-89; manuscript p. 158.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L342-L351). Also: [`theorem_6_6_varying`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L353-L371)
