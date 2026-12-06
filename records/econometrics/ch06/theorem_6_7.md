[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.7

**Depends on:** Definition 6.2

**Regime.** Convergence in distribution with zero probability under the limit law for the discontinuity set of g. No moment condition.

**Delivers.** Convergence in distribution to the image of the limiting random vector.

**Statement.**
**Theorem 6.7 Continuous Mapping Theorem.** If $Z _ {n} \xrightarrow[d]{ } Z$ as $n \rightarrow \infty$ and $g$ : $ℝ^{m} \rightarrow ℝ^{k}$ has the set of discontinuity points $D _ {g}$ such that $ℙ\left[Z \in D _ {g}\right]=0$, then $g\left(Z _ {n}\right) \xrightarrow[d]{ } g(Z)$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (measurability hypothesis and omitted proof): Assume $Z _ {n} : (\Omega _ {n}, ℱ _ {n}, ℙ _ {n}) \to ℝ^{m}$ and $Z : (\Omega, ℱ, ℙ) \to ℝ^{m}$ ($m, k \ge 1$) are Borel measurable and $g : ℝ^{m} \to ℝ^{k}$ is $(ℬ(ℝ^{m}), ℬ(ℝ^{k}))$-measurable so that $g(Z _ {n})$ and $g(Z)$ are random vectors; the discontinuity set $D _ {g} = \bigcup _ {r=1}^{\infty}\lbrace x \in ℝ^{m} : \inf _ {\delta \gt 0}\sup _ {y, z \in B(x, \delta)}\Vert g(y) - g(z)\Vert \ge 1/r\rbrace$ is a countable union of closed sets ($F _ {\sigma}$) and hence automatically Borel measurable. The hypothesis $ℙ[Z \in D _ {g}] = 0$ is sharp: for $Z _ {n} = 1/n \xrightarrow{d} 0 = Z$ and $g(x) = \mathbb{1}\lbrace x \gt 0\rbrace$, $D _ {g} = \lbrace0\rbrace$ has $ℙ[Z \in D _ {g}] = 1$ and $g(Z _ {n}) = 1 \overset{d\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0 = g(Z)$. *Proof* (Billingsley (1999, Theorem 2.7); van der Vaart (1998, Theorem 2.3); cf. `hansen_2022_probabilitystatistics :: Theorem 8.6`): By the Portmanteau closed-set criterion (`Definition 6.2`; Billingsley (1999, Theorem 2.1)), it suffices to show $\limsup _ {n \to \infty} ℙ[g(Z _ {n}) \in F] \le ℙ[g(Z) \in F]$ for every closed set $F \subseteq ℝ^{k}$. Fix $F \subseteq ℝ^{k}$ closed and let $x \in \overline{g^{-1}(F)}$, so $x _ {j} \to x$ for some sequence $x _ {j} \in g^{-1}(F)$ ($g(x _ {j}) \in F$). Either $x \in D _ {g}$, or $g$ is continuous at $x$ so $g(x _ {j}) \to g(x) \in F$ (since $F$ is closed), giving $x \in g^{-1}(F)$; hence $\overline{g^{-1}(F)} \subseteq g^{-1}(F) \cup D _ {g}$. Applying Portmanteau to $Z _ {n} \xrightarrow{d} Z$ on the closed set $\overline{g^{-1}(F)}$ and using $ℙ[Z \in D _ {g}] = 0$ yields $\limsup _ {n \to \infty} ℙ[g(Z _ {n}) \in F]$ ${} = \limsup _ {n \to \infty} ℙ[Z _ {n} \in g^{-1}(F)]$ ${} \le \limsup _ {n \to \infty} ℙ[Z _ {n} \in \overline{g^{-1}(F)}]$ ${} \le ℙ[Z \in \overline{g^{-1}(F)}]$ ${} \le ℙ[Z \in g^{-1}(F)] + ℙ[Z \in D _ {g}]$ ${} = ℙ[g(Z) \in F]$, proving $g(Z _ {n}) \xrightarrow{d} g(Z)$. In particular, when $Z _ {n} \xrightarrow{d} Z$ and $c _ {n} \xrightarrow{p} c$ (deterministic $c$) on $(\Omega _ {n}, ℱ _ {n}, ℙ _ {n})$, characteristic functions give joint convergence $(Z _ {n}, c _ {n}) \xrightarrow{d} (Z, c)$ (van der Vaart (1998, Theorem 2.7)), yielding Slutsky's theorem (`hansen_2022_probabilitystatistics :: Theorem 8.7`) via `Theorem 6.7`.

**Note.** Section 6.5 Continuous Mapping Theorem and Delta Method. Source passage: Ch_06/Ch_06.md, lines 91-91; manuscript p. 158.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L373-L388)
