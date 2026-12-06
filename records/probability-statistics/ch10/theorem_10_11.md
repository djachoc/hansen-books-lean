[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.11

**Depends on:** Theorem 10.9, Definition (10.15 expected Hessian estimator), Definition (10.15 sample Hessian estimator), Definition (10.15 outer product estimator)

**Regime.** i.i.d. maximum likelihood estimation, inherited: Theorem 10.9.

**Delivers.** Consistency in probability of all three estimators of the inverse information.

**Statement.**
**Theorem 10.11** Under the conditions of Theorem 10.9

$$
    \begin{aligned}
    & \widehat{𝑽} _ {0} \xrightarrow[p]{ } 𝑽 \cr
    & \widehat{𝑽} _ {1} \xrightarrow[p]{ } 𝑽 \cr
    & \widehat{𝑽} _ {2} \xrightarrow[p]{ } 𝑽
    \end{aligned}
$$

where $𝑽=ℐ _ {\theta}^{-1}=ℋ _ {\theta}^{-1}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 10.11): Write $\widehat{ℋ} _ {0,\theta} = ℋ _ {\theta}(\widehat{\theta})$ and $\widehat{ℋ} _ {1,\theta} = -\frac{1}{n}\sum _ {i=1}^{n}\nabla _ {\theta}^{2}\log f(X _ {i} \mid \widehat{\theta})$; compare Newey and McFadden (1994, Lemma 4.3) and Newey and McFadden (1994, Theorem 4.4). (1) *Consistency of* $\widehat{𝑽} _ {0}$: Since $\widehat{\theta} \xrightarrow{p} \theta _ {0} \in 𝒩$ (`Theorem 10.8`) and $ℋ _ {\theta}(\cdot)$ is continuous on $𝒩$ (assumption 2 of `Theorem 10.9`), `Theorem 7.7` gives $\widehat{ℋ} _ {0,\theta} \xrightarrow{p} ℋ _ {\theta}$; since $ℋ _ {\theta} \gt 0$ (assumption 4) is nonsingular and $𝑨 \mapsto 𝑨^{-1}$ is continuous on $\lbrace\det 𝑨 \ne 0\rbrace$, `Theorem 7.7` and assumption 6 ($ℐ _ {\theta} = ℋ _ {\theta}$) yield $\widehat{𝑽} _ {0} \xrightarrow{p} ℋ _ {\theta}^{-1} = 𝑽$. (2) *Consistency of* $\widehat{𝑽} _ {2}$ *(OPG / BHHH)*: Let $s _ {i}(\theta) = \nabla _ {\theta}\log f(X _ {i} \mid \theta)$ and $\widetilde{ℐ} _ {n} = \frac{1}{n}\sum _ {i=1}^{n} s _ {i}(\theta _ {0})s _ {i}(\theta _ {0})'$. By assumption 1 ($𝔼\Vert s _ {1}(\theta _ {0})\Vert^{2} \lt \infty$) and `Theorem 7.6`, $\widetilde{ℐ} _ {n} \xrightarrow{p} ℐ _ {\theta}$. On $\lbrace\widehat{\theta} \in 𝒩\rbrace$ ($ℙ(\widehat{\theta} \in 𝒩) \to 1$), writing $s _ {i}(\widehat{\theta})s _ {i}(\widehat{\theta})' - s _ {i}(\theta _ {0})s _ {i}(\theta _ {0})' = (s _ {i}(\widehat{\theta}) - s _ {i}(\theta _ {0}))(s _ {i}(\widehat{\theta}) - s _ {i}(\theta _ {0}))' + (s _ {i}(\widehat{\theta}) - s _ {i}(\theta _ {0}))s _ {i}(\theta _ {0})' + s _ {i}(\theta _ {0})(s _ {i}(\widehat{\theta}) - s _ {i}(\theta _ {0}))'$ and applying assumption 3 ($\Vert s _ {i}(\widehat{\theta}) - s _ {i}(\theta _ {0})\Vert \le B(X _ {i})\Vert\widehat{\theta} - \theta _ {0}\Vert$) and `Theorem 4.11` give $\Vert\widehat{ℐ} _ {\theta} - \widetilde{ℐ} _ {n}\Vert \le \Vert\widehat{\theta} - \theta _ {0}\Vert^{2}(\frac{1}{n}\sum _ {i=1}^{n} B(X _ {i})^{2}) + 2\Vert\widehat{\theta} - \theta _ {0}\Vert(\frac{1}{n}\sum _ {i=1}^{n} B(X _ {i})^{2})^{1/2}(\frac{1}{n}\sum _ {i=1}^{n}\Vert s _ {i}(\theta _ {0})\Vert^{2})^{1/2} \xrightarrow{p} 0$ since $\frac{1}{n}\sum _ {i=1}^{n} B(X _ {i})^{2} = O _ {p}(1)$ and $\frac{1}{n}\sum _ {i=1}^{n}\Vert s _ {i}(\theta _ {0})\Vert^{2} = O _ {p}(1)$ by `Theorem 7.4`, so $\widehat{ℐ} _ {\theta} \xrightarrow{p} ℐ _ {\theta} \gt 0$ and `Theorem 7.7` gives $\widehat{𝑽} _ {2} = \widehat{ℐ} _ {\theta}^{-1} \xrightarrow{p} ℐ _ {\theta}^{-1} = 𝑽$. (3) *Additional* $C^{2}$ *hypotheses needed for* $\widehat{𝑽} _ {1}$: `Theorem 10.9` assumes only Lipschitz continuity of $\nabla _ {\theta}\log f(X \mid \theta)$, which does not guarantee that $\nabla _ {\theta}^{2}\log f(X _ {i} \mid \widehat{\theta})$ even exists. Assuming in addition on a compact ball $\overline{U} \subseteq 𝒩$ around $\theta _ {0}$ that $\theta \mapsto \log f(X \mid \theta)$ is a.s. $C^{2}$ with $𝔼[\sup _ {\theta \in \overline{U}}\Vert\nabla _ {\theta}^{2}\log f(X \mid \theta)\Vert] \lt \infty$ (Newey and McFadden (1994, Lemma 4.3), Newey and McFadden (1994, Theorem 4.4)), `Result (10.7 expected single-observation Hessian)` (with the local $L^{1}$ score bound from assumptions 1 and 3) gives $-𝔼[\nabla _ {\theta}^{2}\log f(X \mid \theta)] = ℋ _ {\theta}(\theta)$ on $\overline{U}$, and `Theorem 18.2` (part (c)) applied entrywise yields $\sup _ {\theta \in \overline{U}}\Vert-\frac{1}{n}\nabla _ {\theta}^{2}\ell _ {n}(\theta) - ℋ _ {\theta}(\theta)\Vert \xrightarrow{p} 0$; combined with $ℋ _ {\theta}(\widehat{\theta}) \xrightarrow{p} ℋ _ {\theta}$, the triangle inequality gives $\widehat{ℋ} _ {1,\theta} \xrightarrow{p} ℋ _ {\theta} \gt 0$, so `Theorem 7.7` yields $\widehat{𝑽} _ {1} = \widehat{ℋ} _ {1,\theta}^{-1} \xrightarrow{p} ℋ _ {\theta}^{-1} = 𝑽$.

**Note.** Immediately before the theorem the author says that consistency can be shown using tools related to the proofs of consistency and asymptotic normality. Section 10.15 Variance Estimation. Source passage: Ch_10/Ch_10.md, lines 925-935; manuscript p. 213.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1764-L1817). Also: [`theorem_10_11_part_a`](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1305-L1334), [`theorem_10_11_part_b`](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1336-L1358), [`theorem_10_11_part_c`](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1360-L1391), [`theorem_10_11`](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1393-L1449)
