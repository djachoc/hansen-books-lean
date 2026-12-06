[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.17

**Depends on:** Theorem 10.16, Definition (10.19 robust covariance and standard errors)

**Regime.** i.i.d. maximum likelihood estimation allowing mis-specification, inherited: Theorem 10.16.

**Delivers.** Consistency in probability of the sandwich covariance estimator.

**Statement.**
**Theorem 10.17** Under the conditions of Theorem 10.16, as $n \rightarrow \infty, \widehat{𝑽} \xrightarrow[p]{ } 𝑽$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 10.17): Just as in part (3) of `Theorem 10.11`, since `Theorem 10.16` (via `Theorem 10.9`) assumes only Lipschitz continuity of $\nabla _ {\theta}\log f(X \mid \theta)$ and does not assume twice differentiability of $\log f(X \mid \theta)$, consistency of the sample Hessian $\widehat{ℋ} = -\frac{1}{n}\sum _ {i=1}^{n}\nabla _ {\theta}^{2}\log f(X _ {i} \mid \widehat{\theta})$ requires assuming in addition on a compact ball $\overline{U} \subseteq 𝒩$ around $\theta _ {0}$ that $\theta \mapsto \log f(X \mid \theta)$ is a.s. twice continuously differentiable with $𝔼[\sup _ {\theta \in \overline{U}}\Vert\nabla _ {\theta}^{2}\log f(X \mid \theta)\Vert] \lt \infty$ (White (1982, Theorem 3.2), Newey and McFadden (1994, Theorem 4.1), Newey and McFadden (1994, Lemma 4.3), `hansen_2022_econometrics :: Definition (22.8 sandwich covariance matrix estimator)`). Under this condition together with the local $L^{1}$ score bound from assumptions 1 and 3, `Result (10.7 expected single-observation Hessian)` gives $-𝔼[\nabla _ {\theta}^{2}\log f(X \mid \theta)] = ℋ _ {\theta}(\theta)$ on $\overline{U}$, so `Theorem 18.2` (part (c)), $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ (`Theorem 10.8`), and continuity of $ℋ _ {\theta}(\cdot)$ (assumption 2) imply $\widehat{ℋ} \xrightarrow{p} ℋ _ {\theta}$. Meanwhile, the proof in part (2) of `Theorem 10.11` uses only `Theorem 10.8` and assumptions 1 and 3 of `Theorem 10.9` (not assumption 6 or $ℐ _ {\theta} \gt 0$) to yield $\widehat{ℐ} \xrightarrow{p} ℐ _ {\theta}$. Because $ℋ _ {\theta} \gt 0$ is nonsingular (assumption 4), the matrix map $(𝑨, 𝑩) \mapsto 𝑨^{-1}𝑩𝑨^{-1}$ is continuous at $(ℋ _ {\theta}, ℐ _ {\theta})$ on $\lbrace 𝑨 \in ℝ^{m \times m} : \det 𝑨 \ne 0\rbrace \times ℝ^{m \times m}$, so `Theorem 7.7` gives $\widehat{𝑽} = \widehat{ℋ}^{-1}\widehat{ℐ}\widehat{ℋ}^{-1} \xrightarrow{p} ℋ _ {\theta}^{-1}ℐ _ {\theta}ℋ _ {\theta}^{-1} = 𝑽$.

**Note.** Section 10.19 Variance Estimation under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1078-1078; manuscript p. 216.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1707-L1762). Also: [`theorem_10_17`](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1248-L1303)
