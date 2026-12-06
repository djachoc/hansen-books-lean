[Probability and Statistics: records](../README.md) / [`ch10`](../ch10.md) / part 3 of 3

### Definition 10.10

**Depends on:** Definition 10.6

**Statement.**
**Definition 10.10** An estimator $\widetilde{\theta}$ is **asymptotically Cramér-Rao efficient** if $\sqrt{n}\left(\widetilde{\theta}-\theta _ {0}\right) \xrightarrow[d]{ } Z$ where $𝔼[Z]=$ 0 and $\mathop{\mathrm{var}}\nolimits[Z]=ℐ _ {\theta}^{-1}$.

**Note (addendum).** Mathematical completion: Requires $ℐ _ {\theta} \gt 0$ and $𝔼\Vert Z\Vert^{2} \lt \infty$. Critically, in pointwise asymptotics at a fixed $\theta _ {0}$, non-regular shrinkage estimators can *violate* the bound $\mathop{\mathrm{var}}\nolimits[Z] \ge ℐ _ {\theta}^{-1}$ (van der Vaart (1998, Example 8.1)): for $X _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(\theta _ {0}, 1)$, Hodges's superefficient estimator $\widetilde{\theta} _ {n} = \bar{X} _ {n}\mathbb{1}\lbrace\vert\bar{X} _ {n}\vert \gt n^{-1/4}\rbrace$ satisfies $\sqrt{n}(\widetilde{\theta} _ {n} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, 1)$ for all $\theta _ {0} \ne 0$ yet $\sqrt{n}(\widetilde{\theta} _ {n} - 0) \xrightarrow{p} 0$ at $\theta _ {0} = 0$ (limiting variance $0 \lt 1 = ℐ _ {0}^{-1}$), paid for by worst-case local MSE spikes $n\thinspace 𝔼 _ {\theta _ {n}}[(\widetilde{\theta} _ {n} - \theta _ {n})^{2}] \sim \frac{1}{4}n^{1/2} \to +\infty$ along $\theta _ {n} = \frac{1}{2}n^{-1/4}$ (similarly, James–Stein shrinkage for $m \ge 3$ is non-regular at ${0}$, van der Vaart (1998, Example 8.12)). In rigorous Hájek–Le Cam efficiency theory, $ℐ _ {\theta}^{-1}$ is the sharp lower bound in two exact senses: (i) *Hájek–Le Cam Convolution Theorem* (van der Vaart (1998, Theorem 8.8), Bickel, Klaassen, Ritov, and Wellner (1993, Theorem 2.3.1)): under DQM, every *locally regular* estimator sequence—whose law $ℒ _ {\theta _ {0}+h/\sqrt{n}}(\sqrt{n}(T _ {n} - \theta _ {0} - h/\sqrt{n}))$ converges to a limit independent of $h \in ℝ^{m}$—has limiting law equal to the convolution $\mathrm{N}(0, ℐ _ {\theta}^{-1}) \ast M$ for some probability measure $M$ (so $\mathop{\mathrm{var}}\nolimits[Z] = ℐ _ {\theta}^{-1} + \mathop{\mathrm{var}}\nolimits[M] \ge ℐ _ {\theta}^{-1}$, with equality iff $M = \delta _ {0}$, i.e., $T _ {n}$ is asymptotically linear with efficient influence function $ℐ _ {\theta}^{-1}S$), while Le Cam's theorem (van der Vaart (1998, Theorem 8.9)) shows any pointwise asymptotically normal sequence can be superefficient only on a Lebesgue-null set of $\theta _ {0}$; and (ii) *Local Asymptotic Minimax Theorem* (van der Vaart (1998, Theorem 8.11)): for *every* estimator sequence $T _ {n}$ (without regularity) and every symmetric bowl-shaped loss $\ell$, $\lim _ {c\to\infty}\liminf _ {n\to\infty}\sup _ {\Vert h\Vert \le c}𝔼 _ {\theta _ {0}+h/\sqrt{n}}[\ell(\sqrt{n}(T _ {n} - \theta _ {0} - h/\sqrt{n}))] \ge 𝔼[\ell(Z _ {0})]$ with $Z _ {0} \sim \mathrm{N}(0, ℐ _ {\theta}^{-1})$.

**Note.** Section 10.14 Asymptotic Cramér-Rao Efficiency. Source passage: Ch_10/Ch_10.md, lines 875-875; manuscript p. 211.

**Note (references).** (1) Bickel, Peter J., Chris A. J. Klaassen, Ya'acov Ritov, and Jon A. Wellner (1993): *Efficient and Adaptive Estimation for Semiparametric Models*, Johns Hopkins University Press; reprinted 1998, Springer. · [ISBN 0-8018-4541-6](https://openlibrary.org/isbn/0801845416) · [ISBN 0-387-98473-9 (1998 reprint)](https://openlibrary.org/isbn/0387984739) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Theorem 10.10

**Depends on:** Theorem 10.9, Definition 10.10

**Regime.** i.i.d. maximum likelihood estimation, inherited: Theorem 10.9.

**Delivers.** Asymptotic Cramér-Rao efficiency of the MLE.

**Statement.**
**Theorem 10.10** Under the conditions of Theorem 10.9 the MLE is asymptotically Cramér-Rao efficient.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 10.10 and Hájek–Le Cam regularity verification): Under the assumptions of `Theorem 10.9`, $ℋ _ {\theta} \gt 0$ and $ℐ _ {\theta} = ℋ _ {\theta}$ imply that $ℐ _ {\theta}$ is symmetric positive definite, so $ℐ _ {\theta}^{-1} \gt 0$ exists, and Step 3 of `Theorem 10.9` gives the asymptotically linear expansion $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = ℐ _ {\theta}^{-1}\frac{1}{\sqrt{n}}\sum _ {i=1}^{n} s(X _ {i}, \theta _ {0}) + o _ {P _ {\theta _ {0}}}(1) \xrightarrow{d} Z \sim \mathrm{N}(0, ℐ _ {\theta}^{-1})$. Since $Z \sim \mathrm{N}(0, ℐ _ {\theta}^{-1})$ has $𝔼\Vert Z\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(ℐ _ {\theta}^{-1}) \lt \infty$, $𝔼[Z] = 0$, and $\mathop{\mathrm{var}}\nolimits[Z] = ℐ _ {\theta}^{-1}$, $\widehat{\theta}$ satisfies `Definition 10.10`. Moreover, when the model is DQM at $\theta _ {0}$ (van der Vaart (1998, Lemma 7.6)), Le Cam's third lemma and the efficient influence function $\psi _ {\text{eff}} = ℐ _ {\theta}^{-1}S$ imply that under every local alternative $\theta _ {n} = \theta _ {0} + h/\sqrt{n}$ ($h \in ℝ^{m}$), $\sqrt{n}(\widehat{\theta} - \theta _ {n}) \xrightarrow{d} _ {P _ {\theta _ {n}}^{\otimes n}} \mathrm{N}(0, ℐ _ {\theta}^{-1})$ (van der Vaart (1998, Theorem 5.39)), certifying that $\widehat{\theta}$ is locally regular and achieves the convolution and local asymptotic minimax bounds of van der Vaart (1998, Theorem 8.8) and van der Vaart (1998, Theorem 8.11) (as well as GMM efficiency in Newey and McFadden (1994, Theorem 5.1) and RAL efficiency in Tsiatis (2006, Theorem 3.5)). Note also the commentary's crucial distinction between limiting variance $\mathop{\mathrm{var}}\nolimits[Z]$ and finite-sample $\mathop{\mathrm{var}}\nolimits[\sqrt{n}(\widehat{\theta} - \theta _ {0})]$: in `Example (10.5 exponential rate transformation)`, for $n = 1$ with $X _ {1} \sim \mathrm{Exponential}(\lambda _ {0})$, $\widehat{\beta} = 1/X _ {1}$ has $𝔼[\widehat{\beta}] = +\infty$, whereas for all $n \ge 3$ it has finite variance and $\sqrt{n}(\widehat{\beta} - \beta _ {0}) \xrightarrow{d} \mathrm{N}(0, \beta _ {0}^{2})$.

**Note.** Theorem 10.9 gives the limiting distribution that meets Definition 10.10. Section 10.14 Asymptotic Cramér-Rao Efficiency. Source passage: Ch_10/Ch_10.md, lines 877-877; manuscript p. 211.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7 (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1640-L1705). Also: [`theorem_10_10`](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L714-L779)

---

### Definition (10.15 expected Hessian estimator)

**Depends on:** Definition 10.4, Definition (10.13 expected Hessian function)

**Statement.**
**Expected Hessian Estimator**. Recall the expected log density $\ell(\theta)$ and (10.2). Evaluated at the MLE the latter is

$$
    \widehat{ℋ} _ {\theta}=ℋ _ {\theta}(\widehat{\theta}) .
$$

The expected Hessian estimator of the variance is

$$
    \widehat{𝑽} _ {0}=\widehat{ℋ} _ {\theta}^{-1} .
$$

This can only be computed when $ℋ _ {\theta}(\theta)$ is available as an explicit function of $\theta$, which is not common.

**Referenced equations:**

$$
    ℋ _ {\theta}(\theta)=-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 𝔼[\log f(X \mid \theta)] . \qquad (10.2)
$$

**Note (addendum).** Mathematical completion: In finite samples $\widehat{𝑽} _ {0} = ℋ _ {\theta}(\widehat{\theta})^{-1}$ (the expected/Fisher-scoring information inverse of Newey and McFadden (1994, Theorem 4.4)) is defined on the event $\lbrace\widehat{\theta} \in 𝒩\rbrace \cap \lbrace\det ℋ _ {\theta}(\widehat{\theta}) \ne 0\rbrace$, which has probability tending to ${1}$ under `Theorem 10.9` since $\widehat{\theta} \xrightarrow{p} \theta _ {0} \in 𝒩$, $ℋ _ {\theta}(\cdot)$ is continuous on $𝒩$, and $ℋ _ {\theta}(\theta _ {0}) \gt 0$ (in total-function `Mathlib` formalizations, assign a fallback or Moore–Penrose pseudoinverse outside this event).

**Note.** Section 10.15 Variance Estimation. Source passage: Ch_10/Ch_10.md, lines 889-901; manuscript p. 212.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Definition (10.15 sample Hessian estimator)

**Depends on:** Definition 10.4, Definition (10.7 likelihood Hessian)

**Statement.**
**Sample Hessian Estimator**. This is the most common variance estimator. It is based on the formula for the expected Hessian, and equals the second derivative matrix of the log-likelihood function

$$
    \begin{aligned}
    \widehat{ℋ} _ {\theta} & =\frac{1}{n} \sum _ {i=1}^{n}-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \log f\left(X _ {i} \mid \widehat{\theta}\right)=-\frac{1}{n} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}(\widehat{\theta}) \cr
    \widehat{𝑽} _ {1} & =\widehat{ℋ} _ {\theta}^{-1} .
    \end{aligned}
$$

The second derivative matrix can be calculated analytically if the derivatives are known. Alternatively it can be calculated using numerical derivatives.

**Note (printed slip).** The prose identifies the estimator with the second derivative matrix, although the display takes the inverse of the negative average second derivative matrix.

**Note (addendum).** Mathematical completion: Note that the text reuses the symbol $\widehat{ℋ} _ {\theta}$ from `Definition (10.15 expected Hessian estimator)` for the distinct observed-information average $\widehat{ℋ} _ {1,\theta} := -\frac{1}{n}\sum _ {i=1}^{n}\frac{\partial^{2}}{\partial \theta \partial \theta'}\log f(X _ {i} \mid \widehat{\theta})$. In finite samples $\widehat{𝑽} _ {1} = \widehat{ℋ} _ {1,\theta}^{-1}$ requires $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, $f(X _ {i} \mid \widehat{\theta}) \gt 0$ and twice differentiability of $\theta \mapsto \log f(X _ {i} \mid \theta)$ at $\widehat{\theta}$ for all $i = 1, \dots, n$, and $\det \widehat{ℋ} _ {1,\theta} \ne 0$ (even at an interior maximum of a $C^{2}$ log-likelihood, second-order optimality guarantees only $\widehat{ℋ} _ {1,\theta} \ge 0$, while strict positive definiteness holds w.p.a. ${1}$ when $\widehat{ℋ} _ {1,\theta} \xrightarrow{p} ℋ _ {\theta} \gt 0$).

**Note.** Section 10.15 Variance Estimation. Source passage: Ch_10/Ch_10.md, lines 903-912; manuscript p. 212.

---

### Definition (10.15 outer product estimator)

**Depends on:** Definition 10.4, Definition 10.6

**Statement.**
**Outer Product Estimator**. This is based on the formula for the Fisher Information. It is

$$
    \begin{aligned}
    \widehat{ℐ} _ {\theta} & =\frac{1}{n} \sum _ {i=1}^{n}\left(\frac{\partial}{\partial \theta} \log f\left(X _ {i} \mid \widehat{\theta}\right)\right)\left(\frac{\partial}{\partial \theta} \log f\left(X _ {i} \mid \widehat{\theta}\right)\right)^{\prime} \cr
    \widehat{𝑽} _ {2} & =\widehat{ℐ} _ {\theta}^{-1} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Whenever $\theta \mapsto \log f(X _ {i} \mid \theta)$ is differentiable at $\widehat{\theta} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ with $f(X _ {i} \mid \widehat{\theta}) \gt 0$, the outer-product-of-gradients (OPG / BHHH) matrix $\widehat{ℐ} _ {\theta} = \frac{1}{n}\sum _ {i=1}^{n} s _ {i}(\widehat{\theta})s _ {i}(\widehat{\theta})'$ ($s _ {i}(\theta) = \nabla _ {\theta}\log f(X _ {i} \mid \theta)$; Berndt, Hall, Hall, and Hausman (1974), Newey and McFadden (1994, Definition (the information matrix estimators from the score))) is symmetric positive semidefinite without requiring second derivatives. However, at any interior MLE, `Result (10.7 score at an interior maximum)` enforces $\sum _ {i=1}^{n} s _ {i}(\widehat{\theta}) = 0$, so $\lbrace s _ {1}(\widehat{\theta}), \dots, s _ {n}(\widehat{\theta})\rbrace \subseteq ℝ^{m}$ spans a subspace of dimension at most $\min(m, n - 1)$; hence $\widehat{ℐ} _ {\theta}$ has rank at most $\min(m, n - 1)$ and is algebraically singular whenever $n \le m$, making $n \ge m + 1$ strictly necessary for $\widehat{𝑽} _ {2} = \widehat{ℐ} _ {\theta}^{-1}$ to exist.

**Note.** Section 10.15 Variance Estimation. Source passage: Ch_10/Ch_10.md, lines 914-921; manuscript p. 212.

**Note (references).** (1) Berndt, Ernst R., Bronwyn H. Hall, Robert E. Hall, and Jerry A. Hausman (1974): “Estimation and inference in nonlinear structural models,” *Annals of Economic and Social Measurement*, 3, 653-665. · No DOI, ISBN or JSTOR identifier found. (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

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

---

### Definition (10.15 asymptotic standard errors)

**Depends on:** Definition (10.15 expected Hessian estimator), Definition (10.15 sample Hessian estimator), Definition (10.15 outer product estimator)

**Statement.**
Asymptotic standard errors are constructed by taking the squares roots of the diagonal elements of $n^{-1} \widehat{𝑽}$. When $\theta$ is scalar this is $s(\widehat{\theta})=\sqrt{n^{-1} \widehat{V}}$.

**Note (addendum).** Mathematical completion: Real-valued standard errors $\sqrt{n^{-1}[\widehat{𝑽}] _ {jj}}$ ($j = 1, \dots, m$) require $n \ge 1$ and $[\widehat{𝑽}] _ {jj} \ge 0$, which holds whenever $\widehat{𝑽}$ is positive semidefinite (automatic for $\widehat{𝑽} _ {2} = \widehat{ℐ} _ {\theta}^{-1}$ whenever $\widehat{ℐ} _ {\theta}$ is invertible, and holding w.p.a. ${1}$ for $\widehat{𝑽} _ {0}$ and $\widehat{𝑽} _ {1}$ since $ℋ _ {\theta}^{-1} \gt 0$).

**Note.** Section 10.15 Variance Estimation. Source passage: Ch_10/Ch_10.md, lines 937-937; manuscript p. 213.

---

### Definition 10.11

**Depends on:** none

**Statement.**
**Definition 10.11** The **Kullback-Leibler divergence** between densities $f(x)$ and $g(x)$ is

$$
    \mathop{\mathrm{KLIC}}\nolimits(f, g)=\int f(x) \log \left(\frac{f(x)}{g(x)}\right) d x .
$$

**Note (addendum).** Mathematical completion: For general probability measures $P, Q$ on $(𝒳, ℬ)$ dominated by a common $\sigma$-finite measure $\mu$ with Radon–Nikodym densities $f = dP/d\mu$ and $g = dQ/d\mu$ (Bass (2024, Theorem 13.4), covering discrete, continuous, and mixed distributions), define $\mathop{\mathrm{KLIC}}\nolimits(f, g) \in [0, +\infty]$ by integrating over $S _ {f} = \lbrace x \in 𝒳 : f(x) \gt 0\rbrace$ with the conventions $0\log(0/g) := 0$ and $a\log(a/0) := +\infty$ for $a \gt 0$ (so $\mathop{\mathrm{KLIC}}\nolimits(f, g) = +\infty$ whenever $P(\lbrace x : g(x) = 0\rbrace) \gt 0$, i.e., $P \not\ll Q$). When $P \ll Q$, the bound $-\log u \ge 1 - u$ ($u \gt 0$) implies $(f\log(f/g)) _ {-} = f(\log(g/f)) _ {+} \le f(g/f) = g \in L^{1}(\mu)$, so the Lebesgue integral $\mathop{\mathrm{KLIC}}\nolimits(f, g) = \int _ {S _ {f}} f(x)\log\frac{f(x)}{g(x)}\thinspace d\mu(x) = \int _ {𝒳} \log\left(\frac{dP}{dQ}\right) dP \in [0, +\infty]$ is unconditionally well-defined without any moment or finite-entropy assumption and is invariant to the choice of dominating measure $\mu$; compare `hansen_2022_econometrics :: Definition (28.4 Kullback-Leibler information criterion and target T)`.

**Note.** Section 10.16 Kullback-Leibler Divergence. Source passage: Ch_10/Ch_10.md, lines 975-979; manuscript p. 213.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Theorem 10.12

**Depends on:** Definition 10.11, Theorem 2.9

**Regime.** Deterministic comparison of probability densities using Kullback-Leibler divergence, no moment condition stated.

**Delivers.** Nonnegative divergence, zero at equality, and minimization by the true density.

**Statement.**
**Theorem 10.12** **Properties of KLIC**

1. $\mathop{\mathrm{KLIC}}\nolimits(f, f)=0$.
2. $\mathop{\mathrm{KLIC}}\nolimits(f, g) \geq 0$.
3. $f=\underset{g}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{KLIC}}\nolimits(f, g)$.

**Proof.**
Part 1 holds since $\log (f(x) / f(x))=0$. For part 2, let $X$ be a random variable with density $f(x)$. Then since the logarithm is concave, using Jensen's inequality (Theorem 2.9)

$$
    -\mathop{\mathrm{KLIC}}\nolimits(f, g)=𝔼\left[\log \left(\frac{g(X)}{f(X)}\right)\right] \leq \log 𝔼\left[\frac{g(X)}{f(X)}\right]=\log \int g(x) d x=0
$$

which is part 2. Part 3 follows from the first two parts. That is, $\mathop{\mathrm{KLIC}}\nolimits(f, g)$ is non-negative and $\mathop{\mathrm{KLIC}}\nolimits(f, f)=$ 0. So $\mathop{\mathrm{KLIC}}\nolimits(f, g)$ is minimized over $g$ by setting $g=f$.

**Note (addendum).** Mathematical completion: Let $f = dP/d\mu$ and $g = dQ/d\mu$ be probability densities with respect to a $\sigma$-finite measure $\mu$ (Bass (2024, Theorem 13.4)), and set $S _ {f} = \lbrace x \in 𝒳 : f(x) \gt 0\rbrace$. (1) In part 1, restricting the integral to $S _ {f}$ (equivalently $0\log(0/0) := 0$) avoids ${0}/0$ on $S _ {f}^{c}$ and gives $\int _ {S _ {f}} f\log(f/f)\thinspace d\mu = 0$. (2) In part 2, the printed equality $𝔼[g(X)/f(X)] = \int g(x)\thinspace dx = 1$ fails whenever $Q(S _ {f}^{c}) = \int _ {\lbrace f=0\rbrace} g\thinspace d\mu \gt 0$ (then $𝔼[g(X)/f(X)] = \int _ {S _ {f}} g\thinspace d\mu = Q(S _ {f}) \lt 1$), and `Theorem 2.9` also requires $\log(g(X)/f(X)) \in L^{1}(P)$. Both gaps are resolved unconditionally (van der Vaart (1998, Lemma 5.35)): if $P(\lbrace g = 0\rbrace) \gt 0$ then $\mathop{\mathrm{KLIC}}\nolimits(f, g) = +\infty \ge 0$; otherwise $g \gt 0$ $P$-a.s., and applying $-\log u \ge 1 - u$ ($u \gt 0$, with equality iff $u = 1$) to $u = g(x)/f(x)$ on $S _ {f}$ gives $\mathop{\mathrm{KLIC}}\nolimits(f, g) = \int _ {S _ {f}} f(x)\big(-\log\frac{g(x)}{f(x)}\big)\thinspace d\mu(x) \ge \int _ {S _ {f}} (f(x) - g(x))\thinspace d\mu(x) = 1 - Q(S _ {f}) \ge 0$ (and even more sharply, $\mathop{\mathrm{KLIC}}\nolimits(f, g) \ge \int _ {𝒳}(\sqrt{f} - \sqrt{g})^{2}\thinspace d\mu$ by van der Vaart (1998, Lemma 5.35)). (3) In part 3, the printed proof shows only weak minimization ($\mathop{\mathrm{KLIC}}\nolimits(f, g) \ge 0 = \mathop{\mathrm{KLIC}}\nolimits(f, f){}$); strict Gibbs uniqueness up to $\mu$-null sets ($\mathop{\mathrm{KLIC}}\nolimits(f, g) = 0 \iff g = f$ $\mu$-a.e., i.e., $Q = P$) follows because $\mathop{\mathrm{KLIC}}\nolimits(f, g) = 0$ forces both $1 - Q(S _ {f}) = 0$ (so $g = 0 = f$ $\mu$-a.e. on $S _ {f}^{c}$) and $-\log(g/f) - (1 - g/f) = 0$ $\mu$-a.e. on $S _ {f}$ (so $g = f$ $\mu$-a.e. on $S _ {f}$).

**Note.** Section 10.16 Kullback-Leibler Divergence. Source passage: Ch_10/Ch_10.md, lines 983-987; proof lines 989-995; manuscript p. 214.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/KullbackLeibler.lean#L41-L74). Also: [`theorem_10_12_bridge`](../../../lean/Hansen_PSE/Ch10/KullbackLeibler.lean#L19-L39)

---

### Theorem 10.13

**Depends on:** Definition 10.2, Theorem 10.12

**Regime.** A parametric density equals the true density at the stated parameter, no moment condition stated.

**Delivers.** The true parameter minimizes Kullback-Leibler divergence over the family.

**Statement.**
**Theorem 10.13** If $f(x)=f\left(x \mid \theta _ {0}\right)$ for some $\theta \in \Theta _ {0}$ then

$$
    \theta _ {0}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{KLIC}}\nolimits\left(f, f _ {\theta}\right) .
$$

**Proof.**
Let $f _ {\theta}=f(x \mid \theta)$ be a parametric family with $\theta \in \Theta$. From part 3 of the above theorem we deduce that $\theta _ {0}$ minimizes the KLIC divergence between $f$ and $f _ {\theta}$.

This simply points out that since the KLIC divergence is minimized by setting the densities equal, the KLIC divergence is minimized by setting the parameter equal to the true value.

**Note (printed slip).** In 'for some θ ∈ Θ₀', read 'for some θ₀ ∈ Θ'.

**Note (addendum).** Mathematical completion: Under $f(x) = f(x \mid \theta _ {0})$ $\mu$-almost everywhere for $\theta _ {0} \in \Theta$, `Theorem 10.12` gives $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) \ge 0 = \mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta _ {0}})$ for all $\theta \in \Theta$ (without any finite-entropy hypothesis, unlike `Theorem 10.2`), so $\theta _ {0} \in \mathop{\mathrm{argmin}}\nolimits _ {\theta \in \Theta}\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta})$. For $\theta _ {0}$ to be the *unique* minimizer ($\lbrace\theta _ {0}\rbrace = \mathop{\mathrm{argmin}}\nolimits _ {\theta \in \Theta}\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}){}$), one must additionally assume point identification (`Definition 10.2`, Newey and McFadden (1994, Lemma 2.2)): $f(x \mid \theta) = f(x \mid \theta _ {0})$ $\mu$-a.e. implies $\theta = \theta _ {0}$ (without point identification, as in `Example (10.2 normal mixture identification)` where $f = \phi$, every parameter $\theta = (p, 0, 1, 0, 1)$ achieves $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) = 0$).

**Note.** The paragraphs before and after the theorem apply part 3 of Theorem 10.12. Section 10.16 Kullback-Leibler Divergence. Source passage: Ch_10/Ch_10.md, lines 999-1003; proof lines 997-997, 1005-1005; manuscript p. 214.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/KullbackLeibler.lean#L76-L94)

---

### Definition 10.12

**Depends on:** Definition (10.2 parametric model and parameter space), Definition 10.11

**Statement.**
**Definition 10.12** The **pseudo-true parameter** $\theta _ {0}$ for a model $f _ {\theta}$ which best fits the true density $f$ based on Kullback-Leibler divergence is

$$
    \theta _ {0}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{KLIC}}\nolimits\left(f, f _ {\theta}\right) .
$$

**Note (addendum).** Mathematical completion: Well-definedness of a unique pseudo-true parameter $\theta _ {0} \in \Theta$ (White (1982, Theorem 2.2)) requires three conditions that need not hold automatically under mis-specification: (i) finiteness $\inf _ {\theta \in \Theta}\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) \lt \infty$ (if $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) = +\infty$ for all $\theta \in \Theta$, every $\theta \in \Theta$ trivially ties at $+\infty$), (ii) attainment of the infimum on $\Theta$ (which can fail on non-compact $\Theta$, as when fitting Student $t _ {\nu}$ on $\nu \in (0, \infty)$ to $f = \phi$, where $\inf _ {\nu \gt 0}\mathop{\mathrm{KLIC}}\nolimits(\phi, t _ {\nu}) = 0$ is approached as $\nu \to \infty$ but never attained), and (iii) uniqueness of the global minimizer in $\Theta$. Remarkably, Gourieroux, Monfort, and Trognon (1984, Theorem 1) and Gourieroux, Monfort, and Trognon (1984, Theorem 2) prove that under distributional mis-specification, a working likelihood family recovers the true mean (or conditional expectation function) across *all* data-generating distributions with that mean if and only if the working family is a linear exponential family parameterized by its mean—explaining why normal OLS/NLS, Bernoulli logit/probit for binary $Y$, exponential (`Example (10.19 robust exponential variance)`), and Poisson QMLE (`hansen_2022_econometrics :: Result (26.11 Poisson QMLE under CEF specification)`) remain consistent for mean parameters under distributional mis-specification, whereas censored normal Tobit MLE (`hansen_2022_econometrics :: Definition (27.5 Tobit maximum likelihood estimator)`) converges to a shifted pseudo-true vector under non-normality or heteroskedasticity.

**Note.** Section 10.17 Approximating Models. Source passage: Ch_10/Ch_10.md, lines 1016-1020; manuscript p. 215.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471) (2) Gourieroux, Christian, Alain Monfort, and Alain Trognon (1984): “Pseudo maximum likelihood methods: Theory,” *Econometrica*, 52, 681-700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

---

### Theorem 10.14

**Depends on:** Definition 10.12, Definition (10.4 expected log density)

**Regime.** Mis-specified parametric family, pseudo-true parameter selected by Kullback-Leibler divergence, no separate moment condition stated.

**Delivers.** The pseudo-true parameter maximizes the expected log density.

**Statement.**
**Theorem 10.14** Under mis-specification, the pseudo-true parameter satisfies $\theta _ {0}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmax}}\nolimits} \ell(\theta)$.

**Proof.**
To further characterize the pseudo-true value, notice that we can write the KLIC divergence as

$$
    \begin{aligned}
    \mathop{\mathrm{KLIC}}\nolimits\left(f, f _ {\theta}\right) & =\int f(x) \log f(x) d x-\int f(x) \log f(x \mid \theta) d x \cr
    & =\int f(x) \log f(x) d x-\ell(\theta)
    \end{aligned}
$$

where

$$
    \ell(\theta)=\int f(x) \log f(x \mid \theta) d x=𝔼[\log f(X \mid \theta)] .
$$

Since $\int f(x) \log f(x) d x$ does not depend on $\theta, \theta _ {0}$ can be found by maximization of $\ell(\theta)$. Hence $\theta _ {0}=$ $\underset{\theta \in \Theta}{\mathop{\mathrm{argmax}}\nolimits} \ell(\theta)$. This property is shared by the true parameter value under correct specification.

**Note (addendum).** Mathematical completion: Splitting $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) = \int _ {𝒳} f(x)\log f(x)\thinspace d\mu(x) - \ell(\theta)$ without $\infty - \infty$ indeterminacy and concluding $\mathop{\mathrm{argmin}}\nolimits _ {\theta \in \Theta}\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) = \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta}\ell(\theta)$ requires finite entropy of the true distribution, $\int _ {𝒳} f(x)\vert\log f(x)\vert\thinspace d\mu(x) \lt \infty$, together with $𝔼[(\log f(X \mid \theta)) _ {+}] \lt \infty$ for all $\theta \in \Theta$ (for instance under assumption 2 of `Theorem 10.8`). Without $\int _ {𝒳} f\vert\log f\vert\thinspace d\mu \lt \infty$, the literal equivalence can fail: for the true density $f(x) = \frac{\log 2}{x(\log(x/2))^{2}}\mathbb{1} _ {(0,1)}(x)$ (which integrates to ${1}$ with $0 \lt 𝔼[X] \lt 1$ but has $\int _ {0}^{1} f(x)\log f(x)\thinspace dx = +\infty$) and the exponential model $f(x \mid \theta) = \theta e^{-\theta x}$ (${\theta \gt 0}$), $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) = +\infty$ for *every* ${\theta \gt 0}$ whereas $\ell(\theta) = \log\theta - \theta 𝔼[X]$ is finite, strictly concave, and uniquely maximized at $\theta _ {0} = 1/𝔼[X]$. Consequently, in econometric QMLE and M-estimation theory (e.g., `hansen_2022_econometrics :: Definition (25.6 expected log-likelihood and pseudo-true value)` and `hansen_2022_econometrics :: Definition (28.4 Kullback-Leibler information criterion and target T)`), one defines the pseudo-true parameter directly as $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta}\ell(\theta)$, avoiding any entropy condition on the unknown true distribution.

**Note.** The preceding integral decomposition removes the term that is constant in the parameter. Section 10.17 Approximating Models. Source passage: Ch_10/Ch_10.md, lines 1041-1041; proof lines 1024-1039; manuscript p. 215.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/KullbackLeibler.lean#L105-L162)

---

### Result (10.18 consistency for the pseudo-true parameter)

**Depends on:** Theorem 10.8, Definition 10.12, Theorem 10.14

**Regime.** i.i.d. approximating model with a unique pseudo-true maximizer, inherited: Theorem 10.8.

**Delivers.** Consistency of the MLE for the pseudo-true parameter.

**Statement.**
We have shown that the MLE is an analog estimator of the pseudo-true value. Therefore the MLE will be consistent for the pseudo-true value if the assumptions of Theorem 10.8 hold.

**Proof.**
This shows that the pseudo-true parameter, just like the true parameter, is an analog of the MLE which maximizes the sample analog of $\ell(\theta)$. The finite-sample analog of the pseudo-true parameter is thus the MLE. Consequently, the MLE is the natural analog estimator of the pseudo-true parameter

The most important condition for this extension is that $\theta _ {0}$ is a unique maximum. Under mis-specification this is a strong assumption as it is possible that multiple sets of parameters could be equivalently good approximations.

**Note (addendum).** Mathematical completion: Observe that `Theorem 10.8` and its proof never invoke correct specification ($f(x) = f(x \mid \theta _ {0}){}$), so under assumptions 1–5 of `Theorem 10.8`—with $\theta _ {0} \in \Theta$ defined as the unique global maximizer of $\ell(\theta) = 𝔼[\log f(X \mid \theta)]$, i.e., White (1982, Theorem 2.2) and `hansen_2022_econometrics :: Theorem 22.3`—consistency $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ holds directly under mis-specification even without finite differential entropy of the true density; when $\int _ {𝒳} f\vert\log f\vert\thinspace d\mu \lt \infty$, `Theorem 10.14` identifies this unique maximizer with the unique KLIC-minimizing pseudo-true parameter of `Definition 10.12`.

**Note.** The preceding section identifies the population objective. The remainder of the opening paragraph singles out uniqueness when applying the consistency theorem. Section 10.18 Distribution of the MLE under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1051-1051; proof lines 1043-1043, 1052-1052; manuscript p. 215.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L464-L515). Also: [`result_10_18_consistency_pseudo_true_parameter`](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L290-L436)

---

### Theorem 10.15

**Depends on:** Definition 10.2, Theorem 10.5, Definition 10.6, Definition 10.7

**Regime.** Mis-specified parametric model, no moment condition stated.

**Delivers.** The source asserts failure of the information matrix equality under mis-specification.

**Statement.**
**Theorem 10.15** Under mis-specification, $ℐ _ {\theta} \neq ℋ _ {\theta}$.

**Referenced equations:**

$$
    \begin{aligned}
    -\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 𝔼\left[\frac{f(X \mid \theta)}{f\left(X \mid \theta _ {0}\right)}\right]\right\vert _ {\theta=\theta _ {0}} & =-\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \int \frac{f(x \mid \theta)}{f\left(x \mid \theta _ {0}\right)} f\left(x \mid \theta _ {0}\right) d x\right\vert _ {\theta=\theta _ {0}} \cr
    & =-\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \int f(x \mid \theta) d x\right\vert _ {\theta=\theta _ {0}}  \qquad (10.5)\cr
    & =-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 1 \cr
    & =0 .
    \end{aligned}
$$

**Proof.**
One important implication of mis-specification concerns the information matrix equality. If we examine the proof of Theorem 10.5, the assumption of correct specification is used in equation (10.5) where the model density evaluated at the true parameter cancels the true density. Under mis-specification this cancellation does not occur. A consequence is that the information matrix equality fails.

**Note (addendum).** The theorem states I_θ ≠ H_θ unconditionally under mis-specification, which holds in general rather than universally: for example, fitting N(μ, 1) to any nonnormal distribution with variance 1 yields I_μ = H_μ = 1 despite mis-specification.

**Note (addendum).** Mathematical completion: Complementing the preceding note with the exact mis-specification discrepancy formula (White (1982, Theorem 3.2)), let $g = dP _ {0}/d\mu$ be the true density, let $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ be an interior pseudo-true maximizer of $\ell(\theta) = 𝔼 _ {g}[\log f(X \mid \theta)]$, and assume an open neighborhood $U \subseteq \Theta$ of $\theta _ {0}$ on which $\lbrace x : g(x) \gt 0\rbrace \subseteq \lbrace x : f(x \mid \theta) \gt 0\rbrace$, $\theta \mapsto f(x \mid \theta)$ is $C^{2}$, and $\nabla _ {\theta}\log f(X \mid \theta)$ and $\nabla _ {\theta}^{2}\log f(X \mid \theta)$ admit $L^{1}(P _ {0})$ envelopes on $U$ with $𝔼 _ {g}\Vert S\Vert^{2} \lt \infty$. Then $𝔼 _ {g}[S] = \nabla _ {\theta}\ell(\theta _ {0}) = 0$ (so $ℐ _ {\theta} = 𝔼 _ {g}[SS'] = \mathop{\mathrm{var}}\nolimits _ {g}[S]$ still holds), and taking $𝔼 _ {g}[\cdot]$ of the quotient-rule identity $-\nabla _ {\theta}^{2}\log f(X \mid \theta _ {0}) = -f(X \mid \theta _ {0})^{-1}\nabla _ {\theta}^{2} f(X \mid \theta _ {0}) + SS'$ via `Result (10.7 expected single-observation Hessian)` yields $ℋ _ {\theta} - ℐ _ {\theta} = -𝔼 _ {g}[f(X \mid \theta _ {0})^{-1}\nabla _ {\theta}^{2} f(X \mid \theta _ {0})] = -\int _ {\lbrace f(\cdot \mid \theta _ {0}) \gt 0\rbrace} \nabla _ {\theta}^{2} f(x \mid \theta _ {0})\frac{g(x)}{f(x \mid \theta _ {0})}\thinspace d\mu(x)$. Thus $ℐ _ {\theta} = ℋ _ {\theta}$ holds if and only if $𝔼 _ {g}[f(X \mid \theta _ {0})^{-1}\nabla _ {\theta}^{2} f(X \mid \theta _ {0})] = 0$, which generically fails when $g \ne f(\cdot \mid \theta _ {0})$ (for instance, in `Example (10.19 robust exponential variance)` with $\lambda _ {0} = 𝔼 _ {g}[X] \gt 0$, $ℋ _ {\lambda} - ℐ _ {\lambda} = (\lambda _ {0}^{2} - \mathop{\mathrm{var}}\nolimits _ {g}[X])/\lambda _ {0}^{4} \ne 0$ whenever $\mathop{\mathrm{var}}\nolimits _ {g}[X] \ne (𝔼 _ {g}[X])^{2}$—the population basis for White's information matrix test in White (1982, Theorem 4.1) and for Takeuchi's mis-specification-robust information penalty $2\mathop{\mathrm{tr}}\nolimits(ℋ _ {\theta}^{-1}ℐ _ {\theta}) \ne 2m$ in `hansen_2022_econometrics :: Theorem 28.4`).

**Note.** The preceding paragraph points to the density cancellation in (10.5). Section 10.18 Distribution of the MLE under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1056-1056; proof lines 1054-1054; manuscript p. 215.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L553-L627)

---

### Theorem 10.16

**Depends on:** Theorem 10.9, Definition 10.12, Result (10.13 classical MLE normal approximation)

**Regime.** i.i.d. sample under the conditions of Theorem 10.9 except its information equality assumption.

**Delivers.** Root-n asymptotic normality about the pseudo-true parameter with sandwich covariance.

**Statement.**
**Theorem 10.16** Assume the conditions of Theorem 10.9 hold excluding Assumption 6. Then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, ℋ _ {\theta}^{-1} ℐ _ {\theta} ℋ _ {\theta}^{-1}\right) .
$$

**Proof.**
We can derive the asymptotic distribution of the MLE under mis-specification using exactly the same steps as under correct specification. Examining our informal derivation of Theorem 10.9, the only place where the correct specification assumption is used in in the final equality. Omitting this step we have the following asymptotic distribution.

**Note (addendum).** Mathematical completion: In the informal derivation (`Result (10.13 classical MLE normal approximation)`), correct specification was invoked *twice*: not only in the final step $ℐ _ {\theta} = ℋ _ {\theta}$, but also when citing `Theorem 10.4` to assert $𝔼[S] = 0$ (since `Theorem 10.4` explicitly assumed correct specification). Nevertheless, under the stated hypotheses of `Theorem 10.16`—assumptions 1–5 of `Theorem 10.9` plus `Theorem 10.8`, assuming $f(X \mid \theta) \gt 0$ and differentiability of $\theta \mapsto \log f(X \mid \theta)$ a.s. on an open convex ball $U = B(\theta _ {0}, r) \subseteq 𝒩 \cap \mathop{\mathrm{int}}\nolimits(\Theta)$ with measurable $B(X)\text{—}𝔼[S] = 0$ still holds without correct specification (White (1982, Theorem 3.2), van der Vaart (1998, Theorem 5.23)): as proved in Step 1 of `Theorem 10.9`, assumptions 1 and 3 yield the uniform envelope $\Vert\nabla _ {\theta}\log f(X \mid \theta)\Vert \le \Vert S\Vert + r B(X) \in L^{2} \subseteq L^{1}$ on $U$, so `Theorem A.14` and `Theorem A.26` give $𝔼[S] = \nabla _ {\theta}\ell(\theta _ {0}) = 0$ because the pseudo-true parameter $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ maximizes $\ell$ over $\Theta$. Hence $\mathop{\mathrm{var}}\nolimits[S] = 𝔼[SS'] = ℐ _ {\theta} \ge 0$ (assuming additionally $ℐ _ {\theta} \gt 0$ if a strictly non-degenerate Gaussian limit is required), and Steps 2–3 of the empirical-process proof of `Theorem 10.9`—which never use assumption 6 (`hansen_2022_econometrics :: Theorem 22.4`, `hansen_2022_econometrics :: Theorem 25.3`)—deliver $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = ℋ _ {\theta}^{-1}\sqrt{n}\bar{s} _ {n}(\theta _ {0}) + o _ {p}(1) \xrightarrow{d} \mathrm{N}(0, ℋ _ {\theta}^{-1}ℐ _ {\theta}ℋ _ {\theta}^{-1})$.

**Note.** The paragraph immediately before the theorem invokes the earlier classical derivation with its final information-equality step omitted. The reference to Theorem 10.9 imports its first five additional conditions and the conditions of Theorem 10.8. Section 10.18 Distribution of the MLE under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1060-1064; proof lines 1058-1058; manuscript p. 216.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (3) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1522-L1582). Also: [`theorem_10_16`](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L25-L635)

---

### Definition (10.19 robust covariance and standard errors)

**Depends on:** Definition (10.15 sample Hessian estimator), Definition (10.15 outer product estimator)

**Statement.**
The conventional estimators of the asymptotic variance of the MLE use the assumption of correct specification. These variance estimators are inconsistent under mis-specification. A consistent estimator needs to be an estimator of $𝑽=ℋ _ {\theta}^{-1} ℐ _ {\theta} ℋ _ {\theta}^{-1}$. This leads to the plug-in estimator

$$
    \widehat{𝑽}=\widehat{ℋ}^{-1} \widehat{ℐ} \widehat{ℋ}^{-1} .
$$

Asymptotic standard errors for $\widehat{\theta}$ are constructed by taking the square roots of the diagonal elements of $n^{-1} \widehat{𝑽}$. When $\theta$ is scalar this is $s(\widehat{\theta})=\sqrt{n^{-1} \widehat{V}}$. These standard errors will be different than the conventional MLE standard errors. This covariance matrix estimator $\widehat{𝑽}$ is called a **robust covariance matrix estimator**. Similarly standard errors constructed from $\widehat{𝑽}$ are called **robust standard errors**. As the word "robust" is used in a wide variety of situations it can often be confusing what is meant by "robust". The robustness for which $\widehat{𝑽}$ is relevant is mis-specification of the parametric model. The covariance matrix estimator $\widehat{𝑽}$ is a valid estimator of the covariance matrix of the estimator $\widehat{\theta}$ whether or not the model is correctly specified. Thus $\widehat{𝑽}$ and the associated standard errors are "model mis-specification robust".

**Note (printed slip).** The prose calls V̂ an estimator of the covariance matrix of θ̂; V̂ estimates the asymptotic variance of √n(θ̂ − θ₀), whereas n⁻¹V̂ estimates the covariance matrix of θ̂.

**Note (addendum).** Mathematical completion: Here $\widehat{ℋ} = -\frac{1}{n}\sum _ {i=1}^{n}\frac{\partial^{2}}{\partial \theta \partial \theta'}\log f(X _ {i} \mid \widehat{\theta})$ is the observed sample Hessian of `Definition (10.15 sample Hessian estimator)` (not `Definition (10.15 expected Hessian estimator)`, whose formula $ℋ _ {\theta}(\theta)$ often substitutes a model-implied expectation that fails under mis-specification) and $\widehat{ℐ} = \frac{1}{n}\sum _ {i=1}^{n} s _ {i}(\widehat{\theta})s _ {i}(\widehat{\theta})'$ is the OPG matrix of `Definition (10.15 outer product estimator)`, forming the Huber–White QMLE sandwich estimator (Huber (1967), White (1982, Theorem 3.2), Newey and McFadden (1994, Definition (the misspecification robust maximum likelihood variance estimator)), `hansen_2022_econometrics :: Definition (22.8 sandwich covariance matrix estimator)`). Well-definedness of $\widehat{𝑽} = \widehat{ℋ}^{-1}\widehat{ℐ}\widehat{ℋ}^{-1}$ requires $\det \widehat{ℋ} \ne 0$, but—unlike $\widehat{𝑽} _ {2} = \widehat{ℐ}^{-1}$—does *not* require $\widehat{ℐ}$ to be invertible (so it remains defined even for $n \le m$ whenever $\det \widehat{ℋ} \ne 0$), and because $\widehat{ℋ}$ is symmetric and $\widehat{ℐ} \ge 0$, $\widehat{𝑽}$ is always symmetric positive semidefinite ($𝒂'\widehat{𝑽}𝒂 = (\widehat{ℋ}^{-1}𝒂)'\widehat{ℐ}(\widehat{ℋ}^{-1}𝒂) \ge 0$), ensuring $[\widehat{𝑽}] _ {jj} \ge 0$.

**Note.** Theorem 10.17 (consistency of V̂ for V) appears in the source between the plug-in formula and the passage naming the robust covariance matrix estimator and robust standard errors. Section 10.19 Variance Estimation under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1070-1074, 1080-1080; manuscript p. 216.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Huber, Peter J. (1967): “The behavior of maximum likelihood estimates under nonstandard conditions,” in *Proceedings of the Fifth Berkeley Symposium on Mathematical Statistics and Probability*, Volume 1, 221-233, University of California Press. · No DOI, ISBN or JSTOR identifier found. (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (4) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

---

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

---

[Previous part](part_02.md) · End of [`ch10`](../ch10.md)
