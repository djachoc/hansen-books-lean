[Probability and Statistics: records](../README.md) / [`ch13`](../ch13.md) / part 3 of 3

### Theorem 13.7

**Depends on:** Theorem 13.6

**Regime.** One-dimensional parameter, large sample under the simple null, inherited: Theorem 13.6.

**Delivers.** Asymptotic equivalence of scalar likelihood-ratio and two-sided t tests with matched critical values.

**Statement.**
**Theorem 13.7** As $n \rightarrow \infty$ the tests "Reject $ℍ _ {0}$ if $\mathrm{LR} _ {n}\gt c$" and "Reject $ℍ _ {0}$ if $\vert T\vert\gt c$" are asymptotically equivalent tests.

**Proof.**
Furthermore, in the one-dimensional case we find $\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽}^{-1}\left(\widehat{\theta}-\theta _ {0}\right)=T^{2}$, the square of the conventional t-ratio. Hence we find that the LR and t tests are asymptotically equivalent tests.

**Note (addendum).** The theorem prints the same cutoff c for LRₙ and &#124;T&#124;; since LRₙ = T² + oₚ(1), asymptotic equivalence requires LRₙ > c² to match &#124;T&#124; > c.

**Note (addendum).** Mathematical completion: Complementing the cutoff-squaring slip ($\mathrm{LR} _ {n} \gt c^{2}$ vs $\vert T\vert \gt c$ for $c \gt 0$, e.g. $q _ {1-\alpha}(\chi _ {1}^{2}) = Z _ {1-\alpha/2}^{2}$), two test sequences $\lbrace\psi _ {1,n}\rbrace$ and $\lbrace\psi _ {2,n}\rbrace$ are **asymptotically equivalent** under $P _ {\theta _ {0}}$ if $ℙ _ {\theta _ {0}}[\psi _ {1,n} \ne \psi _ {2,n}] \to 0$ as $n \to \infty$. Under the $m = 1$ assumptions of `Theorem 13.6` with $T = (\widehat{\theta} - \theta _ {0})/\sqrt{\widehat{V}}$, $\mathrm{LR} _ {n} - T^{2} = o _ {p}(1)$ and $T^{2} \xrightarrow{d} \chi _ {1}^{2}$ imply indicator equivalence for every $c \gt 0$ **because the limit law $\chi _ {1}^{2}$ has no point mass at $c^{2}$** (compare van der Vaart (1998, Example 15.6)): for any $\epsilon \in (0, c^{2})$, $\lbrace\mathrm{LR} _ {n} \gt c^{2}\rbrace \triangle \lbrace\vert T\vert \gt c\rbrace = \lbrace\mathrm{LR} _ {n} \gt c^{2}\rbrace \triangle \lbrace T^{2} \gt c^{2}\rbrace \subseteq \lbrace\vert\mathrm{LR} _ {n} - T^{2}\vert \gt \epsilon\rbrace \cup \lbrace c^{2} - \epsilon \lt T^{2} \le c^{2} + \epsilon\rbrace$, so $\limsup _ {n \to \infty} ℙ _ {\theta _ {0}}[\mathbb{1}\lbrace\mathrm{LR} _ {n} \gt c^{2}\rbrace \ne \mathbb{1}\lbrace\vert T\vert \gt c\rbrace] \le ℙ[c^{2} - \epsilon \le \chi _ {1}^{2} \le c^{2} + \epsilon] \to 0$ as ${\epsilon \downarrow 0}$ (the same holds under contiguous Pitman local alternatives $\theta _ {n} = \theta _ {0} + h/\sqrt{n}$). Regarding the finite-sample advice following the theorem: (1) under any smooth strictly monotone reparameterization $\phi = g(\theta)$ ($g^{\prime}(\theta _ {0}) \ne 0$), $\mathrm{LR} _ {n}$ is identically invariant in every finite sample (`hansen_2022_econometrics :: Result (9.17 invariance of minimum distance tests)`), whereas the delta-method $t$/Wald ratio $T _ {g} = (g(\widehat{\theta}) - g(\theta _ {0}))/(\vert g^{\prime}(\widehat{\theta})\vert\sqrt{\widehat{V}})$ is non-invariant—for example, testing $\theta^{r} = 1$ at $\theta _ {0} = 1$ for any fixed sample with $\widehat{\theta} \gt 1$ and $\sqrt{\widehat{V}} = s \gt 0$ yields $T _ {g _ {r}} = \widehat{\theta}(1 - \widehat{\theta}^{-r})/(r s) \to 0$ as $r \to \infty$ (Gregory and Veall (1985); Lafontaine and White (1986); `hansen_2022_econometrics :: Example (9.17 powers of the mean)`, `hansen_2022_econometrics :: Example (9.17 ratio of coefficients)`); (2) however, preferring $\mathrm{LR} _ {n}$ over $T$ assumes **correct likelihood specification** ($ℐ _ {\theta _ {0}} = ℋ _ {\theta _ {0}}$)—under misspecification (`Theorem 10.15`), $\mathrm{LR} _ {n} \xrightarrow{d} (ℐ _ {\theta _ {0}}/ℋ _ {\theta _ {0}})\chi _ {1}^{2}$ invalidates $\chi _ {1}^{2}$ critical values, whereas the $t$-ratio constructed with the sandwich robust standard error (`Definition (10.19 robust covariance and standard errors)`) remains asymptotically $\mathrm{N}(0, 1)$.

**Note.** The paragraph immediately before the theorem identifies the one-dimensional quadratic form with the squared t-ratio. Section 13.13 Likelihood Ratio and t tests. Source passage: Ch_13/Ch_13.md, lines 573-573; proof lines 571-571; manuscript p. 289.

**Note (references).** (1) Gregory, Allan W. and Michael R. Veall (1985): “On formulating Wald tests of nonlinear restrictions,” *Econometrica*, 53, 1465-1468. · [DOI 10.2307/1913221](https://doi.org/10.2307/1913221) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Lafontaine, Francine and Kenneth J. White (1986): “Obtaining any Wald statistic you want,” *Economics Letters*, 21, 35-40. · [DOI 10.1016/0165-1765(86)90117-5](https://doi.org/10.1016/0165-1765%2886%2990117-5) (4) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L1261-L1328). Added: the density is positive at every observation and at every parameter value, also outside the parameter space. So its support cannot depend on the parameter. Also: [`theorem_13_7_of_regular_mle`](../../../lean/Hansen_PSE/Ch13/RegularMLEBridge.lean#L1022-L1075), [`theorem_13_7`](../../../lean/Hansen_PSE/Ch13/LikelihoodRatioTests.lean#L513-L670)

---

### Definition (13.14 statistical significance)

**Depends on:** Definition 13.8

**Statement.**
When $\theta$ represents an important magnitude or effect it is often of interest to test the hypothesis of no effect, thus $ℍ _ {0}: \theta=0$. If the test rejects the null hypothesis it is common to describe the finding as "the effect is statistically significant". Often asterisks are appended indicating the degree of rejection. It is common to see * for a rejection at the 10\% significance level, ** for a rejection at the 5\% level, and *** for a rejection at the 1\% level.

**Note (addendum).** Mathematical completion: Formally, for a two-sided $t$-test of $ℍ _ {0} : \theta = 0$ rejecting when $\vert\widehat{\theta}\vert/s(\widehat{\theta}) \gt c _ {1-\alpha/2}$ ($s(\widehat{\theta}) \gt 0$), rejection at significance level $\alpha$ holds if and only if $0 \notin C _ {1-\alpha} := [\widehat{\theta} - c _ {1-\alpha/2}s(\widehat{\theta}),\thinspace \widehat{\theta} + c _ {1-\alpha/2}s(\widehat{\theta})]$ (`Theorem 14.1`, `Theorem 14.2`, `hansen_2022_econometrics :: Definition (9.6 statistical significance)`, `hansen_2022_econometrics :: Definition (9.19 test statistic inversion)`), explaining mathematically why reporting $C _ {1-\alpha}$ strictly dominates binary significance asterisks by preserving all rejection decisions at level $\alpha$ while simultaneously displaying effect magnitude and estimation precision.

**Note.** Section 13.14 Statistical Significance. Source passage: Ch_13/Ch_13.md, lines 579-579; manuscript p. 289.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (13.15 p-value)

**Depends on:** Definition (13.4 null sampling distribution)

**Statement.**
Suppose we use a test which has the form: "Reject $ℍ _ {0}$ when $T\gt c$". How should we report our result? Should we report only "Accept" or "Reject"? Should we report the value of $T$ and the critical value $c$? Or, should we report the value of $T$ and the null distribution of $T$?

A simple choice is to report the **p-value**, which is

$$
    p=1-G _ {0}(T)
$$

where $G _ {0}(x)$ is the null sampling distribution.

**Note (addendum).** Mathematical completion: For a general (possibly discrete or mixed) upper-tail test statistic $T$ under $F _ {0}$, the valid finite-sample p-value is $p^{\ast}(t) := ℙ _ {F _ {0}}[T \ge t] = 1 - G _ {0}(t-)$ (and $p^{\ast}(t) := \sup _ {F _ {0} \in ℱ _ {0}} ℙ _ {F _ {0}}[T \ge t]$ for a composite null $ℱ _ {0}$), which agrees with the printed formula $p(t) = 1 - G _ {0}(t)$ whenever $G _ {0}$ is continuous at $t$ (compare the large-sample counterpart in `hansen_2022_econometrics :: Definition (9.7 asymptotic p-value)` and `hansen_2022_econometrics :: Result (9.7 uniform null limit of the p-value)`). *Exact* $\mathrm{Uniform}(0, 1)$ *characterization and discrete stochastic dominance*: (1) $\mathrm{Uniform}(0, 1)$ *exactness iff* $G _ {0}$ *is continuous*: Under $F _ {0}$, $p(T) = 1 - G _ {0}(T) \sim \mathrm{Uniform}(0, 1)$ (equivalently $p^{\ast}(T) \sim \mathrm{Uniform}(0, 1){}$) **if and only if $G _ {0}$ is continuous on $ℝ$**. Indeed, if $G _ {0}$ is continuous, then for every $\alpha \in (0, 1)$, letting $q = G _ {0}^{-1}(1 - \alpha)$, the Galois equivalence $G _ {0}(T) \ge 1 - \alpha \iff T \ge q$ (van der Vaart (1998, Lemma 21.1)) and continuity give $ℙ _ {F _ {0}}[p(T) \le \alpha] = ℙ _ {F _ {0}}[T \ge q] = 1 - G _ {0}(q-) = 1 - G _ {0}(q) = \alpha$. Conversely, if $G _ {0}$ jumps at $x _ {0} \in ℝ$ with $\Delta := G _ {0}(x _ {0}) - G _ {0}(x _ {0}-) \gt 0$, then $ℙ _ {F _ {0}}[p(T) = 1 - G _ {0}(x _ {0})] \ge \Delta \gt 0$ and $ℙ _ {F _ {0}}[p^{\ast}(T) = 1 - G _ {0}(x _ {0}-)] \ge \Delta \gt 0$ (and neither $p(T)$ nor $p^{\ast}(T)$ ever enters $(1 - G _ {0}(x _ {0}), 1 - G _ {0}(x _ {0}-)){}$), contradicting atomlessness of $\mathrm{Uniform}(0, 1)$. (2) *Super-uniformity for discrete/general* $G _ {0}$: Without continuity, $p^{\ast}(T) = 1 - G _ {0}(T-)$ satisfies $ℙ _ {F _ {0}}[p^{\ast}(T) \le \alpha] \le \alpha$ for **every** $\alpha \in [0, 1]$ (first-order stochastic dominance over $\mathrm{Uniform}(0, 1){}$): for $\alpha \in (0, 1)$, let $A _ {\alpha} := \lbrace t \in ℝ : G _ {0}(t-) \ge 1 - \alpha\rbrace$ and $t _ {\alpha} := \inf A _ {\alpha}$; if $A _ {\alpha} = \emptyset$ the probability is ${0 \le \alpha}$, if $t _ {\alpha} \in A _ {\alpha}$ then $A _ {\alpha} = [t _ {\alpha}, \infty)$ has probability $1 - G _ {0}(t _ {\alpha}-) \le \alpha$, and if $t _ {\alpha} \notin A _ {\alpha}$ then $A _ {\alpha} = (t _ {\alpha}, \infty)$ with $G _ {0}(t _ {\alpha}) = \lim _ {t \downarrow t _ {\alpha}} G _ {0}(t-) \ge 1 - \alpha$, giving probability $1 - G _ {0}(t _ {\alpha}) \le \alpha$. By contrast, applying $1 - G _ {0}(T)$ to discrete $T$ violates size control at atoms: for $T \sim \mathrm{Bernoulli}(0.5)$, $1 - G _ {0}(1) = 0$, so $ℙ _ {F _ {0}}[1 - G _ {0}(T) \le 0.05] = 0.5 \gt 0.05$.

**Note.** Section 13.15 P-Value. Source passage: Ch_13/Ch_13.md, lines 588-596; manuscript p. 289-290.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Result (13.15 p-value rejection rule)

**Depends on:** Definition (13.15 p-value), Theorem 13.1

**Regime.** Upper-tail test with null distribution function G₀ and a critical value calibrated to significance level α.

**Delivers.** Equivalence of rejection by the statistic and by its upper-tail p-value.

**Statement.**
Thus the decision "Reject $ℍ _ {0}$ when $T\gt c$" is identical to "Reject $ℍ _ {0}$ when $p\lt\alpha$". Thus a simple reporting rule is: Report $p$. Given $p$, a user can interpret the test using any desired critical value. The p-value $p$ transforms $T$ to an easily interpretable universal scale.

**Proof.**
Since $G _ {0}(x)$ is monotonically increasing, $p$ is a monotonically decreasing function of $T$. Furthermore, $G _ {0}(c)=\alpha$.

**Note (printed slip).** The argument prints G₀(c) = α. The upper-tail probability is 1 − G₀(c) = α.

**Note (addendum).** Mathematical completion: Complementing the printed slip $1 - G _ {0}(c) = \alpha$, pointwise equality of the events $\lbrace T \gt c\rbrace$ and $\lbrace p \lt \alpha\rbrace$ for $c = G _ {0}^{-1}(1 - \alpha)$ and $p = 1 - G _ {0}(T)$ holds if and only if $G _ {0}(c) = 1 - \alpha$ (e.g., $G _ {0}$ **continuous at $c$**; continuity itself is not required, as $\tfrac{1}{2}\delta _ {0} + \tfrac{1}{2}\mathrm{Uniform}(0, 1)$ with $\alpha = \tfrac{1}{2}$ shows) and $G _ {0}$ is **strictly increasing immediately to the right of $c$** ($G _ {0}(t) \gt 1 - \alpha$ for all $t \gt c$), in which case $T \gt c \iff G _ {0}(T) \gt G _ {0}(c) = 1 - \alpha \iff p \lt \alpha$. If $G _ {0}$ (continuous or not) has a flat plateau $G _ {0} \equiv 1 - \alpha$ on $[c, b]$ ($b \gt c$), $\lbrace T \gt c\rbrace$ and $\lbrace p \lt \alpha\rbrace$ differ only on $(c, b]$, which has $F _ {0}$-probability $G _ {0}(b) - G _ {0}(c) = 0$ (so they coincide $F _ {0}$-almost surely). When $G _ {0}$ has discrete jumps, $\lbrace1 - G _ {0}(T) \lt \alpha\rbrace$ can strictly contain $\lbrace T \gt c\rbrace$ and exceed level $\alpha$, whereas rejecting when $p^{\ast}(T) := 1 - G _ {0}(T-) \le \alpha$ always controls size at level $\alpha$ (and coincides identically with $\lbrace T \gt G _ {0}^{-1}(1 - \alpha)\rbrace$ for every pure step-function CDF $G _ {0}$ since $G _ {0}(c-) \lt 1 - \alpha$).

**Note.** The preceding two sentences use monotonicity of the null distribution and its value at the critical threshold. Section 13.15 P-Value. Source passage: Ch_13/Ch_13.md, lines 598-598; proof lines 597-597; manuscript p. 290.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L411-L479). Also: [`result_13_15_p_value_rejection_rule_iff`](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L481-L510), [`result_13_15_p_value_rejection_rule_of_cdf_eq`](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L512-L588)

---

### Definition (13.16 likelihood ratio test for a composite null)

**Depends on:** Definition 13.4

**Statement.**
In this section we focus on parametric examples where likelihood analysis applies. Assume that $X$ has a known parametric distribution with vector-valued parameter $\beta \in ℝ^{k}$. (In the case of the normal distribution, $\beta=\left(\mu, \sigma^{2}\right)$.) Let $\ell _ {n}(\beta)$ be the log-likelihood function. For some real-valued parameter $\theta=h(\beta)$ the null and alternative hypotheses are $ℍ _ {0}: \theta=\theta _ {0}$ and $ℍ _ {1}: \theta \neq \theta _ {0}$.

First consider estimation of $\beta$ under $ℍ _ {1}$. The latter is straightforward. It is the unconstrained MLE

$$
    \widehat{\beta}=\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}(\beta) .
$$

Second consider estimation under $ℍ _ {0}$. This is MLE subject to the contraint $h(\beta)=\theta _ {0}$. This is

$$
    \widetilde{\beta}=\underset{h(\beta)=\theta _ {0}}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}(\beta) .
$$

We use the notation $\widetilde{\beta}$ to refer to constrained estimation. By construction the constrained estimator satisfies the null hypothesis $h(\widetilde{\beta})=\theta _ {0}$.

The likelihood ratio statistic for $ℍ _ {0}$ against $ℍ _ {1}$ is twice the difference in the log-likelihood function evaluated at the two estimators. This is

$$
    \mathrm{LR} _ {n}=2\left(\ell _ {n}(\widehat{\beta})-\ell _ {n}(\widetilde{\beta})\right) .
$$

This likelihood ratio statistic is necessarily non-negative since the unrestricted maximum cannot be smaller than the restricted maximum. The test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\mathrm{LR} _ {n}\gt c$ for some $c$.

**Note (addendum).** Mathematical completion (Wilks (1938); Neyman (1959, Theorem 1); Newey and McFadden (1994, Theorem 9.2); van der Vaart (1998, Theorem 16.7)): Let $ℬ \subseteq ℝ^{k}$ be the ambient parameter space (e.g., $ℬ = ℝ \times (0, \infty)$ for $\beta = (\mu, \sigma^{2}){}$) with nonempty null manifold $ℬ _ {0} := \lbrace\beta \in ℬ : h(\beta) = \theta _ {0}\rbrace \ne \emptyset$. Defining $\mathrm{LR} _ {n} := 2(\sup _ {\beta \in ℬ} \ell _ {n}(\beta) - \sup _ {\beta \in ℬ _ {0}} \ell _ {n}(\beta)) \ge 0$ (`hansen_2022_econometrics :: Definition (9.11 criterion-based statistic)`) guarantees nonnegativity without assuming unique maximizers and preserves exact finite-sample invariance under bijective reparameterizations of $\beta$ and equivalent constraint representations of $ℬ _ {0}$. More generally, for $q$ smooth restrictions $r(\beta) := h(\beta) - \theta _ {0} = 0 \in ℝ^{q}$ ($1 \le q \le k$), under the regular i.i.d. MLE conditions of `Theorem 10.9` at a true null $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(ℬ) \cap ℬ _ {0}$ with Information Matrix Equality $ℐ(\beta _ {0}) = ℋ(\beta _ {0}) \gt 0$, $r \in C^{1}$ near $\beta _ {0}$ with **full row rank Jacobian** $𝑹(\beta _ {0}) := \frac{\partial}{\partial \beta^{\prime}}r(\beta _ {0}) \in ℝ^{q \times k}$ ($\mathop{\mathrm{rank}}\nolimits(𝑹(\beta _ {0})) = q$, ensuring $𝑹(\beta _ {0})ℐ(\beta _ {0})^{-1}𝑹(\beta _ {0})^{\prime} \gt 0$), $\widehat{\beta}, \widetilde{\beta} \xrightarrow{p} \beta _ {0}$ (Newey and McFadden (1994, Theorem 9.1)), and locally uniform Hessian consistency, second-order Taylor and Lagrange-multiplier expansions yield $\mathrm{LR} _ {n} = W _ {n} + o _ {p}(1) = \mathrm{LM} _ {n} + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}$ under $\beta _ {0}$ ($q = 1$ for scalar $h(\beta){}$), where $W _ {n} := n\thinspace r(\widehat{\beta})^{\prime}(𝑹(\widehat{\beta})\widehat{ℋ} _ {\beta}^{-1}𝑹(\widehat{\beta})^{\prime})^{-1}r(\widehat{\beta})$ (`hansen_2022_econometrics :: Definition (9.9 Wald statistic)`) and $\mathrm{LM} _ {n} := (\frac{1}{\sqrt{n}}\frac{\partial}{\partial \beta}\ell _ {n}(\widetilde{\beta}))^{\prime}\widetilde{ℋ} _ {\beta}^{-1}(\frac{1}{\sqrt{n}}\frac{\partial}{\partial \beta}\ell _ {n}(\widetilde{\beta}))$ (`hansen_2022_econometrics :: Definition (9.16 score statistic)`). Under Pitman local alternatives $\beta _ {n} = \beta _ {0} + \delta/\sqrt{n}$, all three converge in distribution to $\chi _ {q}^{2}(\lambda)$ with $\lambda = (𝑹(\beta _ {0})\delta)^{\prime}(𝑹(\beta _ {0})ℐ(\beta _ {0})^{-1}𝑹(\beta _ {0})^{\prime})^{-1}(𝑹(\beta _ {0})\delta)$ (`hansen_2022_econometrics :: Theorem 9.11`); for $q = 1$ the two-sided tests attain the optimal local asymptotic power within the symmetric class $C _ {s}(\alpha)$ of two-sided nuisance-orthogonal $C(\alpha)$ tests (Neyman (1959, Theorem 4)). Under misspecification where $ℐ(\beta _ {0}) \ne ℋ(\beta _ {0})$, however, $\mathrm{LR} _ {n}$ converges to a non-standard weighted sum $\sum _ {j=1}^{q}\mu _ {j}\chi _ {1,j}^{2}$ (Kent (1982, Theorem 3.1)).

**Note.** The restriction is imposed on the function h of the model parameter β. The unrestricted and restricted maximizers define the two likelihood values. Section 13.16 Composite Null Hypothesis. Source passage: Ch_13/Ch_13.md, lines 618-640; manuscript p. 290-291.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kent, John T. (1982): “Robust properties of likelihood ratio tests,” *Biometrika*, 69, 19-27. · [DOI 10.1093/biomet/69.1.19](https://doi.org/10.1093/biomet/69.1.19) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (4) Neyman, Jerzy (1959): “Optimal asymptotic tests of composite statistical hypotheses,” in Ulf Grenander (editor) *Probability and Statistics: The Harald Cramér Volume*, 213-234, Almqvist & Wiksell and Wiley. · No DOI, ISBN or JSTOR identifier found. (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (6) Wilks, S. S. (1938): “The large-sample distribution of the likelihood ratio for testing composite hypotheses,” *The Annals of Mathematical Statistics*, 9, 60-62. · [DOI 10.1214/aoms/1177732360](https://doi.org/10.1214/aoms/1177732360)

---

### Theorem 13.8

**Depends on:** Definition (13.16 likelihood ratio test for a composite null), Definition (13.8 t statistic for a mean), Definition 13.6

**Regime.** i.i.d. normal sample, unknown variance, two-sided test of the specified mean.

**Delivers.** Equivalence of the LR test to an absolute t-ratio test and a claimed exact size of α with the Student critical value.

**Statement.**
**Theorem 13.8** In the normal sampling model $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$, the LR test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu \neq \mu _ {0}$ rejects if $\vert T\vert\gt q$ where $q$ is the $1-\alpha / 2$ quantile of the $t _ {n-1}$ distribution. This test has exact size $\alpha$.

**Proof.**
In some cases, however, we can obtain specific simplications and insight. The primary example is the normal sampling model $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ under a test of $ℍ _ {0}: \mu=\mu _ {0}$ against $ℍ _ {1}: \mu \neq \mu _ {0}$. The log-likelihood function is

$$
    \ell _ {n}(\beta)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(X _ {i}-\mu\right)^{2} .
$$

The unconstrained MLE is $\widehat{\beta}=\left(\bar{X} _ {n}, \widehat{\sigma}^{2}\right)$ with maximized log-likelihood

$$
    \ell _ {n}(\widehat{\beta})=-\frac{n}{2} \log (2 \pi)-\frac{n}{2} \log \left(\widehat{\sigma}^{2}\right)-\frac{n}{2} .
$$

The constrained estimator sets $\mu=\mu _ {0}$ and then maximizes the likelihood over $\sigma^{2}$ alone. This yields $\widetilde{\beta}=\left(\mu _ {0}, \widetilde{\sigma}^{2}\right)$ where

$$
    \tilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2} .
$$

The maximized log-likelihood is

$$
    \ell _ {n}(\widetilde{\beta})=-\frac{n}{2} \log (2 \pi)-\frac{n}{2} \log \left(\widetilde{\sigma}^{2}\right)-\frac{n}{2} .
$$

The likelihood ratio statistic is

$$
    \begin{aligned}
    \mathrm{LR} _ {n} & =2\left(\ell _ {n}(\widehat{\beta})-\ell _ {n}(\widetilde{\beta})\right) \cr
    & =-n \log \left(\widehat{\sigma}^{2}\right)+n \log \left(\widetilde{\sigma}^{2}\right) \cr
    & =n \log \left(\frac{\widetilde{\sigma}^{2}}{\widehat{\sigma}^{2}}\right) .
    \end{aligned}
$$

The test rejects if $\mathrm{LR} _ {n}\gt c$ which is the same as

$$
    n\left(\frac{\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}}{\widehat{\sigma}^{2}}\right)\gt b^{2}
$$

for some $b^{2}$. We can write

$$
    n\left(\frac{\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}}{\widehat{\sigma}^{2}}\right)=\frac{\sum _ {i=1}^{n}\left(X _ {i}-\mu _ {0}\right)^{2}-\sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{2}}{\widehat{\sigma}^{2}}=\frac{n\left(\bar{X} _ {n}-\mu _ {0}\right)^{2}}{\widehat{\sigma}^{2}}=T^{2}
$$

where

$$
    T=\frac{\bar{X} _ {n}-\mu _ {0}}{\sqrt{\widehat{\sigma}^{2} / n}}
$$

is the t-ratio for the sample mean centered at the hypothesized value. Rejection if $T^{2}\gt b^{2}$ is the same as rejection if $\vert T\vert\gt b$. To summarize, we have shown that the LR test is equivalent to the absolute t-ratio.

Since the t-ratio has an exact student t distribution with $n-1$ degrees of freedom, we deduce that the probability of a Type I error is

$$
    ℙ\left[\vert T\vert\gt b \mid \mu _ {0}\right]=2 ℙ\left[t _ {n-1}\gt b\right]=2\left(1-G _ {n-1}(b)\right)
$$

where $G _ {n-1}(x)$ is the student t distribution function. To achieve a test of size $\alpha$ we set

$$
    2\left(1-G _ {n-1}(b)\right)=\alpha
$$

or

$$
    G _ {n-1}(b)=1-\alpha / 2 .
$$

This means that $b$ equals the $1-\alpha / 2$ quantile of the $t _ {n-1}$ distribution.

**Note (addendum).** The proof defines T using the maximum-likelihood variance estimator with divisor n. For this T, the exact critical value is the stated tₙ₋₁ quantile multiplied by √(n/(n − 1)), while the unscaled quantile q applies to the usual t statistic based on the sample variance s² with divisor n − 1.

**Note (addendum).** Mathematical completion: Complementing the $\text{divisor-}n$ vs $\text{divisor-}(n-1)$ slip, assume $(X _ {1}, \dots, X _ {n})$ are i.i.d. $\mathrm{N}(\mu, \sigma^{2})$ with $n \ge 2$, unknown $\sigma^{2} \gt 0$, and $\alpha \in (0, 1)$, and let $T _ {n-1} := \sqrt{n}(\bar{X} _ {n} - \mu _ {0})/s$ denote the standard Student $t$-ratio from `Definition (13.8 t statistic for a mean)` (so the text's MLE-scaled $T _ {\mathrm{ML}} = \sqrt{n}(\bar{X} _ {n} - \mu _ {0})/\widehat{\sigma}$ satisfies $T _ {\mathrm{ML}}^{2} = \frac{n}{n-1}T _ {n-1}^{2}$ since $\widehat{\sigma}^{2} = \frac{n-1}{n}s^{2}$). Then $\mathrm{LR} _ {n} = n\log(\widetilde{\sigma}^{2}/\widehat{\sigma}^{2}) = n\log(1 + \frac{T _ {n-1}^{2}}{n - 1})$ almost surely (van der Vaart (1998, Example 16.9); `hansen_2022_econometrics :: Result (5.13 normal regression log-likelihood ratio)`). Hence setting the LR critical value to $c _ {\alpha} := n\log(1 + \frac{q^{2}}{n - 1}) \gt 0$ (equivalently rejecting for $\vert T _ {\mathrm{ML}}\vert \gt \sqrt{\frac{n}{n-1}}\thinspace q$), where $q = q _ {1-\alpha/2}(t _ {n-1})$, makes $\lbrace\mathrm{LR} _ {n} \gt c _ {\alpha}\rbrace = \lbrace\vert T _ {n-1}\vert \gt q\rbrace$ almost surely, achieving exact uniform size $\sup _ {\sigma^{2} \gt 0} ℙ _ {\mu _ {0}, \sigma^{2}}[\mathrm{LR} _ {n} \gt c _ {\alpha}] = \alpha$ (`Theorem 13.2`) and UMP unbiasedness (Lehmann and Romano (2005, Theorem 5.1.1)); as $n \to \infty$, $c _ {\alpha} = q^{2} + O(n^{-1}) \to Z _ {1-\alpha/2}^{2} = q _ {1-\alpha}(\chi _ {1}^{2})$, recovering `Theorem 13.6`.

**Note.** The worked normal-model example immediately preceding the theorem derives the likelihood ratio and the proposed critical value. Section 13.16 Composite Null Hypothesis. Source passage: Ch_13/Ch_13.md, lines 720-720; proof lines 646-718; manuscript p. 292.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/LikelihoodRatioTests.lean#L750-L858)

---

### Definition 13.10

**Depends on:** Definition 13.6, Definition 13.4

**Statement.**
**Definition 13.10** The **uniform size** of a hypothesis test is

$$
    \alpha=\sup _ {F _ {0} \in ℱ _ {0}} ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right] .
$$

**Note (addendum).** Mathematical completion: Requires $ℱ _ {0} \ne \emptyset$ so that $\sup _ {F _ {0} \in ℱ _ {0}} ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}] \in [0, 1]$ (`hansen_2022_econometrics :: Definition (9.3 Type I error and size)`). A test $\psi$ has finite-sample level $\alpha _ {0} \in (0, 1)$ on $ℱ _ {0}$ if and only if its uniform size is at most $\alpha _ {0}$, and is called **similar** of size $\alpha _ {0}$ on $ℱ _ {0}$ if $ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}] = \alpha _ {0}$ for every $F _ {0} \in ℱ _ {0}$ (as in `Theorem 13.2`, `Theorem 13.8`, and `Exercise 13.9`; Lehmann and Romano (2005, Section 4.3)).

**Note.** Here ℱ₀ is the class of distributions satisfying the null hypothesis. The preceding paragraph introduces this notation and the following paragraph says that many classical authors simply call this the size of the test. Section 13.17 Asymptotic Uniformity. Source passage: Ch_13/Ch_13.md, lines 726-730; manuscript p. 292.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X)

---

### Definition (13.17 uniform asymptotic size)

**Depends on:** Definition 13.9, Definition 13.10

**Statement.**
In practice, most econometric tests are asymptotic tests. While the size of a test may converge pointwise, it does not necessarily converge uniformly across the distributions in the null hypothesis. Consequently it is useful to define the **uniform asymptotic size** of a test as

$$
    \alpha=\limsup _ {n \rightarrow \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right] .
$$

This is a stricter concept than the asymptotic size.

**Note (addendum).** Mathematical completion: Assuming $ℱ _ {0} \ne \emptyset$, for every $F^{\prime} \in ℱ _ {0}$ and $n \ge 1$ we have $ℙ[\text{Reject } ℍ _ {0} \mid F^{\prime}] \le \sup _ {F _ {0} \in ℱ _ {0}} ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}]$; taking $\limsup _ {n \to \infty}$ and then $\sup _ {F^{\prime} \in ℱ _ {0}}$ proves the dominance inequality $\sup _ {F _ {0} \in ℱ _ {0}} \limsup _ {n \to \infty} ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}] \le \limsup _ {n \to \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}]$. Equivalently, choosing $F _ {0,n} \in ℱ _ {0}$ within ${1}/n$ of the $\text{finite-}n$ supremum yields the exact sequential "drifting-DGP" characterization (Andrews, Cheng, and Guggenberger (2020)) $\limsup _ {n \to \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ _ {F _ {0}}[\psi _ {n} = 1] = \sup\lbrace\limsup _ {n \to \infty} ℙ _ {F _ {0,n}}[\psi _ {n} = 1] : \lbrace F _ {0,n}\rbrace _ {n \ge 1} \subseteq ℱ _ {0}\rbrace$, explaining why pointwise asymptotic size (`Definition 13.9`, `hansen_2022_econometrics :: Definition (9.3 asymptotic size)`) fails to imply uniform asymptotic size whenever sequences $F _ {0,n} \in ℱ _ {0}$ drift toward heavy-tailed skewness or near-singular denominators (and by the uniform duality proved in the remark to `Theorem 14.2`, whose printed statement is pointwise, test inversion yields uniform asymptotic coverage $1 - \alpha$ (resp. $\ge 1 - \alpha$) iff the tests have uniform asymptotic size $\alpha$ (resp. $\le \alpha$)).

**Note.** Section 13.17 Asymptotic Uniformity. Source passage: Ch_13/Ch_13.md, lines 736-742; manuscript p. 292-293.

**Note (references).** (1) Andrews, Donald W. K., Xu Cheng, and Patrik Guggenberger (2020): “Generic results for establishing the asymptotic size of confidence sets and tests,” *Journal of Econometrics*, 218, 496-531. · [DOI 10.1016/j.jeconom.2020.04.027](https://doi.org/10.1016/j.jeconom.2020.04.027) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Result (13.17 failure of uniform size control)

**Depends on:** Definition (13.17 uniform asymptotic size), Definition (13.8 t statistic for a mean)

**Regime.** i.i.d. sampling, null class of finite-variance distributions with a specified mean.

**Delivers.** Uniform asymptotic size of one for the mean test based on the t-ratio over the unrestricted finite-variance class.

**Statement.**
Specifically, if $ℱ$ denotes the set of distributions with a finite variance, and $ℱ _ {0}$ is the subset satisfying $ℍ _ {0}: \theta=\theta _ {0}$ where $\theta=𝔼[X]$, then the uniform asymptotic size of any test based on a t-ratio is 1. It is not possible to control the size of the test.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of uniform size ${1}$ for $t$-ratio tests and Bahadur-Savage impossibility; Bahadur and Savage (1956, Corollary 2)): Assume $n \ge 2$ and consider any upper-tail ($T _ {n} \gt c$), lower-tail ($T _ {n} \lt c$), or two-sided ($\vert T _ {n}\vert \gt c$, $c \ge 0$) test with arbitrary critical values $c = c _ {n} \in ℝ$, where $T _ {n} = \sqrt{n}(\bar{X} _ {n} - \theta _ {0})/s$ (replacing $s$ by $\widehat{\sigma} = \sqrt{(n-1)/n}\thinspace s$ simply rescales $c$). For any $p \in (0, 1)$ and ${\eta \gt 0}$, let $B _ {i} \sim \mathrm{Bernoulli}(1 - p)$ and $Z _ {i} \sim \mathrm{N}(0, 1)$ be mutually independent across $i = 1, \dots, n$, and define $F _ {p,\eta}$ as the law of $X _ {i} := \theta _ {0} + (1 + \eta Z _ {i})\mathbb{1}\lbrace B _ {i} = 1\rbrace - \frac{1 - p}{p}\mathbb{1}\lbrace B _ {i} = 0\rbrace$. Then $𝔼[X _ {i}] = \theta _ {0} + (1 - p) - p\frac{1 - p}{p} = \theta _ {0}$ and $\mathop{\mathrm{var}}\nolimits[X _ {i}] = (1 - p)\eta^{2} + \frac{1 - p}{p} \in (0, \infty)$, so $F _ {p,\eta} \in ℱ _ {0}$. On the event $E _ {n} := \lbrace B _ {1} = \dots = B _ {n} = 1\rbrace$, which has probability $ℙ[E _ {n}] = (1 - p)^{n}$ and is independent of $(Z _ {1}, \dots, Z _ {n})$, we have $X _ {i} - \theta _ {0} = 1 + \eta Z _ {i}$, hence $s _ {X} = \eta s _ {Z} \gt 0$ almost surely (avoiding any division by zero) and $T _ {n} = \frac{\sqrt{n}}{\eta s _ {Z}} + T _ {Z}$ where $T _ {Z} := \sqrt{n}\bar{Z} _ {n}/s _ {Z} \sim t _ {n-1}$. Because $s _ {Z} \in (0, \infty)$ and $T _ {Z} \in ℝ$ a.s., $\frac{\sqrt{n}}{\eta s _ {Z}} + T _ {Z} \to +\infty$ a.s. as ${\eta \downarrow 0}$ for fixed $n \ge 2$, so $\lim _ {\eta \downarrow 0} ℙ[\frac{\sqrt{n}}{\eta s _ {Z}} + T _ {Z} \gt c] = 1$. Since $ℙ _ {F _ {p,\eta}}[T _ {n} \gt c] \ge (1 - p)^{n}ℙ[\frac{\sqrt{n}}{\eta s _ {Z}} + T _ {Z} \gt c]$, taking $\sup _ {p \in (0,1),\thinspace \eta \gt 0}$ ($p \downarrow 0$, ${\eta \downarrow 0}$) yields $\sup _ {F _ {0} \in ℱ _ {0}} ℙ _ {F _ {0}}[T _ {n} \gt c] = 1$ for **every** $n \ge 2$ and $c \in ℝ$ (and hence for $\vert T _ {n}\vert \gt c$, $c \ge 0$; reflecting $X _ {i} - \theta _ {0} \mapsto -(X _ {i} - \theta _ {0})$ likewise gives $\sup _ {F _ {0} \in ℱ _ {0}} ℙ _ {F _ {0}}[T _ {n} \lt c] = 1$). Taking $\limsup _ {n \to \infty}$ gives uniform asymptotic size ${1}$. More generally (Bahadur and Savage (1956, Corollary 2)), for **any** $F \in ℱ$ with mean $\mu$ and $\epsilon \in (0, 1)$, the contaminated law $F _ {\epsilon} := (1 - \epsilon)F + \epsilon\delta _ {(\theta _ {0} - (1-\epsilon)\mu)/\epsilon}$ lies in $ℱ _ {0}$ (mean $\theta _ {0}$, finite variance) and satisfies $𝔼 _ {F _ {\epsilon}}[\psi _ {n}] \ge (1 - \epsilon)^{n}𝔼 _ {F}[\psi _ {n}]$ for every measurable test $\psi _ {n} : ℝ^{n} \to [0, 1]$; letting ${\epsilon \downarrow 0}$ proves that any test satisfying $\sup _ {F _ {0} \in ℱ _ {0}} 𝔼 _ {F _ {0}}[\psi _ {n}] \le \alpha$ has trivial power $𝔼 _ {F}[\psi _ {n}] \le \alpha$ against every $F \in ℱ$.

**Note.** The paragraph opens by recalling from Section 9.4 (Example (9.4 truncated standardized mean)) that uniform convergence in distribution can fail, motivating why uniform asymptotic size may be excessive, and states the size-1 claim for tests based on a t-ratio without proof. Section 13.17 Asymptotic Uniformity. Source passage: Ch_13/Ch_13.md, lines 745-745; manuscript p. 293.

**Note (references).** (1) Bahadur, Raghu R. and Leonard J. Savage (1956): “The nonexistence of certain statistical procedures in nonparametric problems,” *The Annals of Mathematical Statistics*, 27, 1115-1122. · [DOI 10.1214/aoms/1177728077](https://doi.org/10.1214/aoms/1177728077)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/UniformSizeFailure.lean#L169-L485). Also: [`result_13_17_failure_uniform_size_control_trivial_power`](../../../lean/Hansen_PSE/Ch13/UniformSizeFailure.lean#L528-L594)

---

### Result (13.17 uniform size control for the t-ratio)

**Depends on:** Definition (13.17 uniform asymptotic size), Definition (13.8 t statistic for a mean)

**Regime.** i.i.d. sampling, null mean fixed, a common absolute moment bound of order r > 2 and a common positive lower bound on the variance.

**Delivers.** Uniform asymptotic size α of the two-sided t-ratio test with normal critical value.

**Statement.**
In order for a test to control size we need to restrict the class of distributions. Let $ℱ$ denote the set of distributions such that for some $r\gt2, B\lt\infty$, and $\delta\gt0, 𝔼\vert X\vert^{r} \leq B$ and $\mathop{\mathrm{var}}\nolimits[X] \geq \delta$. Let $ℱ _ {0}$ be the subset satisfying $ℍ _ {0}: \theta=\theta _ {0}$. Then

$$
    \limsup _ {n \rightarrow \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ\left[\vert T\vert\gt Z _ {1-\alpha / 2} \mid ℱ _ {0}\right]=\alpha .
$$

Thus a test based on the t-ratio has uniform asymptotic size $\alpha$.

**Proof.** Not proved in source.

**Note (printed slip).** The probability in the display conditions on the class ℱ₀. Read the conditioning argument as the individual law F₀ over which the supremum is taken.

**Note (addendum).** Mathematical completion (omitted proof of uniform asymptotic size $\alpha$): Complementing the printed slip $\mid F _ {0}$ inside $ℙ[\vert T\vert \gt Z _ {1-\alpha/2} \mid F _ {0}]$, assume $\alpha \in (0, 1)$ and $B \ge (\delta + \theta _ {0}^{2})^{r/2}$ so that $ℱ _ {0} \ne \emptyset$ (necessary by Lyapunov's inequality $(\delta + \theta _ {0}^{2})^{r/2} \le (𝔼[X^{2}])^{r/2} \le 𝔼\vert X\vert^{r} \le B$, and sufficient because the two-point law placing mass $\frac{1}{2}(1 \pm \theta _ {0}/a)$ at $\pm a$ with $a = \sqrt{\delta + \theta _ {0}^{2}}$ has mean $\theta _ {0}$, variance $\delta$, and $𝔼\vert X\vert^{r} = (\delta + \theta _ {0}^{2})^{r/2} \le B$; note also that $(r, B, \delta)$ are fixed constants defining $ℱ _ {0}$, as in `Theorem 9.5`). For any fixed $F _ {0} \in ℱ _ {0}$, `Theorem 13.3` gives $\lim _ {n \to \infty} ℙ _ {F _ {0}}[\vert T _ {n}\vert \gt Z _ {1-\alpha/2}] = \alpha$, so $\liminf _ {n \to \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ _ {F _ {0}}[\vert T _ {n}\vert \gt Z _ {1-\alpha/2}] \ge \alpha$. Conversely, let $\lbrace F _ {0,n}\rbrace \subseteq ℱ _ {0}$ be any sequence of null laws (chosen along an arbitrary subsequence to approach the supremum within ${1}/n$), let $X _ {n,1}, \dots, X _ {n,n} \stackrel{\mathrm{i.i.d.}}{\sim} F _ {0,n}$ with $\sigma _ {n}^{2} := \mathop{\mathrm{var}}\nolimits[X _ {n,1}] \ge \delta \gt 0$, and set $U _ {n,i} := (X _ {n,i} - \theta _ {0})/\sigma _ {n}$. Then $𝔼[U _ {n,i}] = 0$, $\mathop{\mathrm{var}}\nolimits[U _ {n,i}] = 1$, and $𝔼\vert U _ {n,i}\vert^{r} \le 2^{r-1}(B + \vert\theta _ {0}\vert^{r})/\delta^{r/2} =: C _ {r} \lt \infty$. First, Lyapunov's condition (`Definition (9.2 Lyapunov's condition)`, `Result (9.2 Lyapunov condition implies the CLT)`, `Theorem 9.1`) holds since $n^{-r/2}\sum _ {i=1}^{n}𝔼\vert U _ {n,i}\vert^{r} \le C _ {r}n^{1 - r/2} \to 0$ ($r \gt 2$), yielding $S _ {n} := n^{-1/2}\sum _ {i=1}^{n}U _ {n,i} \xrightarrow{d} Z \sim \mathrm{N}(0, 1)$ (also immediate from `Theorem 9.5`). Second, set $W _ {n,i} := U _ {n,i}^{2} \ge 0$; since $r/2 \gt 1$ and $𝔼[W _ {n,i}^{r/2}] \le C _ {r}$ (`Theorem 9.6`; note $\mathop{\mathrm{var}}\nolimits[W _ {n,i}]$ may be infinite when $2 \lt r \lt 4$), truncating $W _ {n,i} = W _ {n,i}\mathbb{1}\lbrace W _ {n,i} \le M\rbrace + W _ {n,i}\mathbb{1}\lbrace W _ {n,i} \gt M\rbrace$ gives $𝔼[W _ {n,1}\mathbb{1}\lbrace W _ {n,1} \gt M\rbrace] \le C _ {r}M^{1 - r/2}$ (arbitrarily small for large $M$) by Markov's inequality (`Theorem 7.3`) on the tail sum and $\mathop{\mathrm{var}}\nolimits[\frac{1}{n}\sum _ {i=1}^{n}W _ {n,i}\mathbb{1}\lbrace W _ {n,i} \le M\rbrace] \le M^{2}/n \to 0$ by Chebyshev's inequality (`Theorem 7.1`) on the bounded part, proving $\frac{1}{n}\sum _ {i=1}^{n}U _ {n,i}^{2} \xrightarrow{p} 1$. Since $\bar{U} _ {n} = n^{-1/2}S _ {n} \xrightarrow{p} 0$, we obtain $s _ {n}^{2}/\sigma _ {n}^{2} = \frac{n}{n-1}(\frac{1}{n}\sum _ {i=1}^{n}U _ {n,i}^{2} - \bar{U} _ {n}^{2}) \xrightarrow{p} 1$, hence $ℙ[s _ {n} \gt 0] \to 1$ and $s _ {n}/\sigma _ {n} \xrightarrow{p} 1$. By `Theorem 8.7` and `Theorem 8.6`, $T _ {n} = S _ {n}/(s _ {n}/\sigma _ {n}) \xrightarrow{d} Z$ and $\vert T _ {n}\vert \xrightarrow{d} \vert Z\vert$, so $ℙ _ {F _ {0,n}}[\vert T _ {n}\vert \gt Z _ {1-\alpha/2}] \to \alpha$, establishing $\lim _ {n \to \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ _ {F _ {0}}[\vert T _ {n}\vert \gt Z _ {1-\alpha/2}] = \alpha$ (and via scale invariance of $T _ {n}$ applied to $F _ {p,\eta}$ in `Result (13.17 failure of uniform size control)`, omitting any of $r \gt 2$, $𝔼\vert X\vert^{r} \le B$, or $\mathop{\mathrm{var}}\nolimits[X] \ge \delta$ reverts uniform size to ${1}$).

**Note.** Section 13.17 Asymptotic Uniformity. Source passage: Ch_13/Ch_13.md, lines 747-753; manuscript p. 293.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/UniformSizeTRatio.lean#L865-L940)

---

[Previous part](part_02.md) · End of [`ch13`](../ch13.md)
