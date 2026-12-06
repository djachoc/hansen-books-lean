[Econometrics: records](../README.md) / [`ch09`](../ch09.md) / part 4 of 4

### Result (9.19 coverage of an inverted test)

**Depends on:** Definition (9.19 test statistic inversion), Definition (9.3 Type I error and size)

**Regime.** A test at the candidate parameter value and the confidence set obtained by inverting its acceptance region, with no moment condition.

**Delivers.** Coverage probability equals one minus the Type I error probability.

**Statement.**
Thus inverting a test with good Type I error probabilities yields a confidence interval with good coverage probabilities.

**Proof.**
Since the regions are identical the probability of coverage $ℙ[\theta \in \widehat{C}]$ equals the probability of correct acceptance $ℙ[$ Accept $\mid \theta]$ which is exactly 1 minus the Type I error probability.

**Note (addendum).** Mathematical completion: Let $𝒫$ be a statistical model with parameter functional $\theta : 𝒫 \to \Theta$ and null fibers $𝒫(\theta _ {0}) := \lbrace P \in 𝒫 : \theta(P) = \theta _ {0}\rbrace$, and for each $\theta _ {0} \in \Theta$ let $S _ {0}(\theta _ {0}) = \lbrace\omega \in 𝒳 _ {n} : T _ {n}(\omega, \theta _ {0}) \le c _ {n}(\theta _ {0})\rbrace$ be the acceptance region of a test of $ℍ _ {0}(\theta _ {0}) : \theta(P) = \theta _ {0}$. Setting $\widehat{C} _ {n}(\omega) := \lbrace\theta _ {0} \in \Theta : \omega \in S _ {0}(\theta _ {0})\rbrace$ gives the **exact event identity** $\lbrace\omega \in 𝒳 _ {n} : \theta(P) \in \widehat{C} _ {n}(\omega)\rbrace = S _ {0}(\theta(P))$ for every $P \in 𝒫$ (`hansen_2022_probabilitystatistics :: Theorem 14.2`). Evaluating $P^{\otimes n}$ immediately establishes four dualities: (i) pointwise exact coverage $P^{\otimes n}(\theta(P) \in \widehat{C} _ {n}) = 1 - P^{\otimes n}(T _ {n}(\theta(P)) \gt c _ {n}(\theta(P)))$; (ii) uniform finite-sample equivalence $\inf _ {P \in 𝒫} P^{\otimes n}(\theta(P) \in \widehat{C} _ {n}) \ge 1 - \alpha \iff \sup _ {\theta _ {0} \in \Theta}\sup _ {P \in 𝒫(\theta _ {0})} P^{\otimes n}(T _ {n}(\theta _ {0}) \gt c _ {n}(\theta _ {0})) \le \alpha$; (iii) pointwise and uniform asymptotic equivalence $\liminf _ {n \to \infty}\inf _ {P \in 𝒫} P^{\otimes n}(\theta(P) \in \widehat{C} _ {n}) \ge 1 - \alpha \iff \limsup _ {n \to \infty}\sup _ {P \in 𝒫} P^{\otimes n}(T _ {n}(\theta(P)) \gt c _ {n}(\theta(P))) \le \alpha$; and (iv) false-coverage duality $P^{\otimes n}(\theta _ {1} \in \widehat{C} _ {n}) = 1 - \pi _ {n,P}(\theta _ {1})$ for every false value $\theta _ {1} \neq \theta(P)$.

**Note.** The immediately preceding sentence equates coverage of the parameter with acceptance of its true value. Section 9.19 Confidence Intervals by Test Inversion. Source passage: Ch_09/Ch_09.md, lines 821-821; proof lines 820-820; manuscript p. 243.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L415-L431)

---

### Definition (9.20 multiple testing)

**Depends on:** none

**Statement.**
In most applications economists examine a large number of estimates, test statistics, and p-values. What does it mean (or does it mean anything) if one statistic appears to be "significant" after examining a large number of statistics? This is known as the problem of **multiple testing** or **multiple comparisons**.

**Note (addendum).** Mathematical completion: Given a finite family of $k \ge 1$ null hypotheses $ℍ _ {1}, \dots, ℍ _ {k}$, each data distribution $P \in 𝒫$ determines an unknown subset of true nulls $I _ {0}(P) := \lbrace j \in \lbrace1, \dots, k\rbrace : P \text{ satisfies } ℍ _ {j}\rbrace \subseteq \lbrace1, \dots, k\rbrace$, and a multiple-testing procedure returns a random rejected index set $\widehat{ℛ} \subseteq \lbrace1, \dots, k\rbrace$; **weak FWER control** bounds $ℙ _ {P}[\widehat{ℛ} \neq \emptyset] \le \alpha$ only when $I _ {0}(P) = \lbrace1, \dots, k\rbrace$ (as a single joint Wald test does without identifying individual false nulls), whereas **strong FWER control** bounds the familywise error rate $\mathop{\mathrm{FWER}}\nolimits _ {P} := ℙ _ {P}[\widehat{ℛ} \cap I _ {0}(P) \neq \emptyset] \le \alpha$ across *every* configuration $I _ {0}(P) \subseteq \lbrace1, \dots, k\rbrace$.

**Note.** Section 9.20 Multiple Tests and Bonferroni Corrections. Source passage: Ch_09/Ch_09.md, lines 851-851; manuscript p. 244.

---

### Result (9.20 Bonferroni correction)

**Depends on:** Definition (9.20 multiple testing), Definition (9.7 asymptotic p-value)

**Regime.** Joint null across a fixed family of k tests, each with asymptotically uniform p-values under its own null.

**Delivers.** An asymptotic upper bound on the familywise rejection probability and a test controlling it at the chosen level.

**Statement.**
To be specific, suppose we examine a set of $k$ coefficients, standard errors and t-ratios, and consider the "significance" of each statistic. Based on conventional reasoning, for each coefficient we would reject the hypothesis that the coefficient is zero with asymptotic size $\alpha$ if the absolute t-statistic exceeds the $1-\alpha$ critical value of the normal distribution, or equivalently if the p-value for the t-statistic is smaller than $\alpha$. If we observe that one of the $k$ statistics is "significant" based on this criterion, that means that one of the p-values is smaller than $\alpha$, or equivalently, that the smallest p-value is smaller than $\alpha$. We can then rephrase the question: Under the joint hypothesis that a set of $k$ hypotheses are all true, what is the probability that the smallest p-value is smaller than $\alpha$ ? In general, we cannot provide a precise answer to this quesion, but the Bonferroni correction bounds this probability by $\alpha k$. The Bonferroni method furthermore suggests that if we want the **familywise error probability** (the probability that one of the tests falsely rejects) to be bounded below $\alpha$, then an appropriate rule is to reject only if the smallest p-value is smaller than $\alpha / k$. Equivalently, the Bonferroni familywise p-value is $k \min _ {j \leq k} p _ {j}$.

**Proof.**
Formally, suppose we have $k$ hypotheses $ℍ _ {j}, j=1, \ldots, k$. For each we have a test and associated p-value $p _ {j}$ with the property that when $ℍ _ {j}$ is true $\lim _ {n \rightarrow \infty} ℙ\left[p _ {j}\lt\alpha\right]=\alpha$. We then observe that among the $k$ tests, one of the $k$ is "significant" if $\min _ {j \leq k} p _ {j}\lt\alpha$. This event can be written as

$$
    \left\lbrace\min _ {j \leq k} p _ {j}\lt\alpha\right\rbrace=\bigcup _ {j=1}^{k}\left\lbrace p _ {j}\lt\alpha\right\rbrace .
$$

Boole's inequality states that for any $k$ events $A _ {j}, ℙ\left[\bigcup _ {j=1}^{k} A _ {j}\right] \leq \sum _ {j=1}^{k} ℙ\left[A _ {k}\right]$. Thus

$$
    ℙ\left[\min _ {j \leq k} p _ {j}\lt\alpha\right] \leq \sum _ {j=1}^{k} ℙ\left[p _ {j}\lt\alpha\right] \rightarrow k \alpha
$$

as stated. This demonstates that the asymptotic familywise rejection probability is at most $k$ times the individual rejection probability.

Furthermore,

$$
    ℙ\left[\min _ {j \leq k} p _ {j}\lt\frac{\alpha}{k}\right] \leq \sum _ {j=1}^{k} ℙ\left[p _ {j}\lt\frac{\alpha}{k}\right] \rightarrow \alpha .
$$

This demonstrates that the asymptotic familywise rejection probability can be controlled (bounded below $\alpha$ ) if each individual test is subjected to the stricter standard that a p-value must be smaller than $\alpha / k$ to be labeled as "significant".

**Note (printed slip).** The text has each hypothesis rejected at size α “if the absolute t-statistic exceeds the 1 − α critical value of the normal distribution”; for the absolute t-statistic the size-α critical value is the 1 − α/2 quantile of the standard normal (the 1 − α quantile of &#124;Z&#124;), for example 1.96 when α = 0.05.

**Note (printed slip).** Boole’s inequality is printed with ℙ[A_k] inside the sum over j; the summand should be ℙ[A_j], which is how the inequality is applied in the next display.

**Note (addendum).** Mathematical completion (strong FWER control under arbitrary dependence, $\text{fixed-}k$ requirement, and Holm's uniformly more powerful step-down procedure): (1) *Strong FWER control without independence*: Fix $k \ge 1$, $\alpha \in (0, 1)$, and *any* data law $P \in 𝒫$ with true-null index set $I _ {0}(P) \subseteq \lbrace1, \dots, k\rbrace$ of cardinality $m _ {0} := \vert I _ {0}(P)\vert \in \lbrace0, \dots, k\rbrace$, assuming $\limsup _ {n \to \infty}ℙ _ {P}[p _ {n,j} \lt u] \le u$ for each $j \in I _ {0}(P)$ and $u \in (0, 1)$ (satisfied with equality when $p _ {n,j} \xrightarrow{d} \mathrm{U}[0, 1]$ by `Result (9.7 uniform null limit of the p-value)`). Rejecting $ℍ _ {j}$ whenever $p _ {n,j} \lt \alpha/k$ (equivalently when the capped Bonferroni p-value $\widetilde{p} _ {n,j}^{\mathrm{Bonf}} := \min(1, k p _ {n,j}) \lt \alpha$) commits a false rejection iff $\bigcup _ {j \in I _ {0}(P)}\lbrace p _ {n,j} \lt \alpha/k\rbrace$ occurs; by Boole's inequality (`Result (Boole's Inequality (Union Bound) B.24)`, part 6 of `hansen_2022_probabilitystatistics :: Theorem 1.2`) and subadditivity of $\limsup _ {n \to \infty}$ over the **fixed** finite index set $I _ {0}(P)$, $\limsup _ {n \to \infty}ℙ _ {P}[\exists j \in I _ {0}(P) : p _ {n,j} \lt \alpha/k] \le \sum _ {j \in I _ {0}(P)}\limsup _ {n \to \infty}ℙ _ {P}[p _ {n,j} \lt \alpha/k] \le m _ {0}\frac{\alpha}{k} \le \alpha$ under *arbitrary* dependence among $(p _ {n,1}, \dots, p _ {n,k})$. (2) *Counterexample when* $k = k _ {n} \to \infty$ *with asymptotic p-values*: Fixing $k$ (or restricting $k _ {n} = e^{o(n^{1/3})}$ under Cramér moderate-deviation tails, Jing, Shao, and Wang (2003, Theorem 1.1)) is essential because asymptotic uniformity $ℙ[p _ {n,j} \lt u] \to u$ is only pointwise in $u$: let $Y _ {ij} = \sqrt{5/9}\thinspace\varepsilon _ {ij}V _ {ij}$ ($1 \le i \le n, 1 \le j \le k _ {n}$) be i.i.d. with $\varepsilon _ {ij} \in \lbrace\pm 1\rbrace$ Rademacher independent of $ℙ[V _ {ij} \gt t] = t^{-9/2}$ ($t \ge 1$), so $𝔼[Y _ {ij}] = 0, \mathop{\mathrm{var}}\nolimits[Y _ {ij}] = 1, 𝔼[Y _ {ij}^{4}] = \frac{25}{9} \lt \infty$, and $T _ {n,j} := n^{-1/2}\sum _ {i=1}^{n}Y _ {ij} \xrightarrow{d} \mathrm{N}(0, 1)$ for each $j$; yet at $k _ {n} = n^{4}$, $p _ {n,j} = 2(1 - \Phi(\vert T _ {n,j}\vert)) \lt \alpha/n^{4} \iff \vert T _ {n,j}\vert \gt c _ {n} = O(\sqrt{\log n})$, while on $\lbrace Y _ {1j} \gt n^{3/4}\rbrace \cap \lbrace\sum _ {i=2}^{n}Y _ {ij} \ge 0\rbrace$ we have $T _ {n,j} \gt n^{1/4} \gt c _ {n}$ with probability $\ge \frac{1}{4}(5/9)^{9/4}n^{-27/8}$, whence $ℙ[\min _ {j \le n^{4}} p _ {n,j} \lt \alpha/n^{4}] \ge 1 - (1 - c _ {0}n^{-27/8})^{n^{4}} \to 1 \gt \alpha$. (3) *Holm's step-down closed-testing improvement (Holm (1979, Theorem 1))*: Sorting $p _ {n,(1)} \le \dots \le p _ {n,(k)}$ for $ℍ _ {(1)}, \dots, ℍ _ {(k)}$ and rejecting $ℍ _ {(1)}, \dots, ℍ _ {(r^{\ast})}$ where $r^{\ast} := \max\lbrace r \in \lbrace1, \dots, k\rbrace : p _ {n,(s)} \lt \frac{\alpha}{k - s + 1}\nobreakspace\forall s \le r\rbrace$ rejects every hypothesis rejected by Bonferroni (since $\frac{\alpha}{k - s + 1} \ge \frac{\alpha}{k}$) yet still guarantees strong FWER $\le \alpha$ under arbitrary dependence: if $m _ {0} = \vert I _ {0}(P)\vert \ge 1$ and at least one true null is rejected, let $s _ {0} := \min\lbrace s : (s) \in I _ {0}(P)\rbrace \le r^{\ast}$; at most $k - m _ {0}$ false nulls can precede $s _ {0}$, so $s _ {0} \le k - m _ {0} + 1$, whence $\min _ {j \in I _ {0}(P)} p _ {n,j} = p _ {n,(s _ {0})} \lt \frac{\alpha}{k - s _ {0} + 1} \le \frac{\alpha}{m _ {0}}$, an event of $\limsup _ {n \to \infty}$ probability $\le \sum _ {j \in I _ {0}(P)}\frac{\alpha}{m _ {0}} = \alpha$.

**Note.** The next paragraphs represent rejection as a union and apply Boole’s inequality at the individual and Bonferroni thresholds. Section 9.20 Multiple Tests and Bonferroni Corrections. Source passage: Ch_09/Ch_09.md, lines 853-853; proof lines 855-875; manuscript p. 244.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Holm, Sture (1979): “A simple sequentially rejective multiple test procedure,” *Scandinavian Journal of Statistics*, 6, 65-70. · [JSTOR: 4615733](https://www.jstor.org/stable/4615733) (3) Jing, Bing-Yi, Qi-Man Shao, and Qiying Wang (2003): “Self-normalized Cramér-type large deviations for independent random variables,” *The Annals of Probability*, 31, 2167-2215. · [DOI 10.1214/aop/1068646382](https://doi.org/10.1214/aop/1068646382)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L435-L488). Also: [`result_9_20_bonferroni_correction_strong`](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L490-L527), [`result_9_20_bonferroni_correction_fwer`](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L529-L548)

---

### Definition 9.3

**Depends on:** Definition 9.1, Definition 9.2

**Statement.**
**Definition 9.3** A test of $ℍ _ {0}: \theta \in \Theta _ {0}$ is **consistent against fixed alternatives** if for all $\theta \in \Theta _ {1}, ℙ\left[\right.$ Reject $\left.ℍ _ {0} \mid \theta\right] \rightarrow 1$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion: In the semiparametric setting $𝒫 _ {1} = \lbrace P \in 𝒫 : r(\beta(P)) \neq \theta _ {0}\rbrace$, `Definition 9.3` requires $\lim _ {n \to \infty} P^{\otimes n}(\text{Reject } ℍ _ {0}) = 1$ for each *fixed* $P \in 𝒫 _ {1}$ (pointwise consistency); when $\theta _ {0}$ lies in the closure of $\Theta _ {1}$ and the power function $P \mapsto \pi _ {n}(P)$ is continuous with size $\alpha \in (0, 1)$, uniform consistency $\inf _ {P \in 𝒫 _ {1}} \pi _ {n}(P) \to 1$ is impossible because $\inf _ {P \in 𝒫 _ {1}} \pi _ {n}(P) \le \alpha \lt 1$ for every $n$.

**Note.** Section 9.21 Power and Test Consistency. Source passage: Ch_09/Ch_09.md, lines 903-903; manuscript p. 245.

---

### Definition 9.4

**Depends on:** none

**Statement.**
**Definition 9.4** We say that $T \underset{p}{\longrightarrow} \infty$ as $n \rightarrow \infty$ if for all $M\lt\infty, ℙ[T \leq M] \rightarrow 0$ as $n \rightarrow \infty$. Similarly, we say that $T \xrightarrow[p]{ }-\infty$ as $n \rightarrow \infty$ if for all $M\lt\infty$, $ℙ[T \geq-M] \rightarrow 0$ as $n \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Under the order-preserving homeomorphism $\arctan : [-\infty, +\infty] \to [-\pi/2, \pi/2]$ on the two-point compactification of $ℝ$, $T _ {n} \xrightarrow{p} +\infty$ is equivalent to $\arctan(T _ {n}) \xrightarrow{p} \pi/2$ (or $\max(T _ {n}, 1)^{-1} \xrightarrow{p} 0$ in `Definition 6.1`), and $T _ {n} \xrightarrow{p} -\infty$ is equivalent to $-T _ {n} \xrightarrow{p} +\infty$; furthermore, if $T _ {n} \xrightarrow{p} +\infty$ and $U _ {n} = O _ {p}(1)$ is tight (`Definition (6.7 big O in probability)`), then $T _ {n} + U _ {n} \xrightarrow{p} +\infty$ and $ℙ[T _ {n} \gt c _ {n}] \to 1$ for any bounded sequence $\sup _ {n} c _ {n} \lt \infty$.

**Note.** Section 9.21 Power and Test Consistency. Source passage: Ch_09/Ch_09.md, lines 907-907; manuscript p. 246.

---

### Theorem 9.8

**Depends on:** Definition 9.3, Definition 9.4, Definition (9.2 absolute t-statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4

**Regime.** i.i.d. observations, finite fourth moments, nonsingular regressor moment matrix, differentiable full-rank restriction and positive definite restriction covariance, fixed scalar alternative and finite critical value, inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Divergence in probability of the absolute t-statistic and consistency against fixed alternatives.

**Statement.**
**Theorem 9.8** Under Assumptions 7.2, 7.3, and 7.4, for $\theta=r(\beta) \neq \theta _ {0}$ and $q=1$, then $\vert T\vert \xrightarrow[p]{ } \infty$. For any $c\lt\infty$ the test "Reject $ℍ _ {0}$ if $\vert T\vert\gt c$ " is consistent against fixed alternatives.

**Proof.**
In general, t-tests and Wald tests are consistent against fixed alternatives. Take a t-statistic for a test of $ℍ _ {0}: \theta=\theta _ {0}, T=\left(\widehat{\theta}-\theta _ {0}\right) / s(\widehat{\theta})$ where $\theta _ {0}$ is a known value and $s(\widehat{\theta})=\sqrt{n^{-1} \widehat{V} _ {\theta}}$. Note that

$$
    T=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})}+\frac{\sqrt{n}\left(\theta-\theta _ {0}\right)}{\sqrt{\widehat{V} _ {\theta}}} .
$$

The first term on the right-hand-side converges in distribution to N(0, 1). The second term on the right-hand-side equals zero if $\theta=\theta _ {0}$, converges in probability to $+\infty$ if $\theta\gt\theta _ {0}$, and converges in probability to $-\infty$ if $\theta\lt\theta _ {0}$. Thus the two-sided t-test is consistent against $ℍ _ {1}: \theta \neq \theta _ {0}$, and one-sided t-tests are consistent against the alternatives for which they are designed.

**Note (addendum).** Mathematical completion (rigorous tightness proof and directional behavior): Assume `Assumption 7.2`, `Assumption 7.3` ($\nabla r$ continuous near the true $\beta$), `Assumption 7.4` ($V _ {\theta} = 𝑹(\beta)^{\prime}𝑽 _ {\beta}𝑹(\beta) \gt 0$), and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ at a fixed alternative $\beta$ with $\theta = r(\beta) \neq \theta _ {0} \in ℝ$ ($q = 1$). By `Theorem 7.11` and `Theorem 7.10`, $U _ {n} := \frac{\widehat{\theta} - \theta}{s(\widehat{\theta})} \xrightarrow{d} \mathrm{N}(0, 1)$ (hence $U _ {n} = O _ {p}(1)$, since a weakly convergent sequence is tight) and $\widehat{V} _ {\theta} \xrightarrow{p} V _ {\theta} \gt 0$. Fix any $M \in (0, \infty)$ and ${\epsilon \gt 0}$: choose $K \gt 0$ so $\sup _ {n}ℙ[\vert U _ {n}\vert \gt K] \lt \epsilon/2$, and set $E _ {n} := \lbrace0 \lt \widehat{V} _ {\theta} \le 2V _ {\theta}\rbrace$ ($ℙ[E _ {n}^{c}] \lt \epsilon/2$ for $n \ge N _ {1}$). For all $n \ge N := \max(N _ {1},\thinspace \lceil 2V _ {\theta}(M + K)^{2}/(\theta - \theta _ {0})^{2} \rceil + 1)$, on $E _ {n} \cap \lbrace\vert U _ {n}\vert \le K\rbrace$ the reverse triangle inequality gives $\vert T(\theta _ {0})\vert = \vert U _ {n} + \frac{\sqrt{n}(\theta - \theta _ {0})}{\sqrt{\widehat{V} _ {\theta}}}\vert \ge \frac{\sqrt{n}\vert\theta - \theta _ {0}\vert}{\sqrt{2V _ {\theta}}} - K \gt M$, so $ℙ[\vert T(\theta _ {0})\vert \le M] \lt \epsilon$, proving $\vert T(\theta _ {0})\vert \xrightarrow{p} +\infty$ and $ℙ[\vert T(\theta _ {0})\vert \gt c] \to 1$ for every $c \lt \infty$. More weakly, $\vert T(\theta _ {0})\vert \xrightarrow{p} +\infty$ holds even without `Assumption 7.3`–`Assumption 7.4` at the alternative $\beta$ provided $\widehat{\theta} \xrightarrow{p} \theta \neq \theta _ {0}$ and $0 \lt s(\widehat{\theta}) \xrightarrow{p} 0$ w.p.a. 1 (since $\vert T(\theta _ {0})\vert \ge \frac{\vert\theta - \theta _ {0}\vert/2}{s(\widehat{\theta})}$ on $\lbrace\vert\widehat{\theta} - \theta\vert \le \vert\theta - \theta _ {0}\vert/2\rbrace$), whereas for one-sided tests $T(\theta _ {0}) \xrightarrow{p} +\infty$ if $\theta \gt \theta _ {0}$ ($ℙ[T(\theta _ {0}) \gt c] \to 1$) and $T(\theta _ {0}) \xrightarrow{p} -\infty$ if $\theta \lt \theta _ {0}$ (so the upper-tail test has $ℙ[T(\theta _ {0}) \gt c] \to 0$ on $\theta \lt \theta _ {0}$).

**Note.** The preceding paragraphs separate the centered t-statistic from the term that diverges under a fixed alternative. Section 9.21 Power and Test Consistency. Source passage: Ch_09/Ch_09.md, lines 917-917; proof lines 909-915; manuscript p. 246.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L552-L677). Also: [`theorem_9_8_one_sided`](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L679-L758)

---

### Theorem 9.9

**Depends on:** Definition 9.3, Definition 9.4, Definition (9.9 Wald statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4

**Regime.** i.i.d. observations, finite fourth moments, nonsingular regressor moment matrix, differentiable full-rank restriction and positive definite restriction covariance, fixed alternative and finite critical value, inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** Divergence in probability of the Wald statistic and consistency against fixed alternatives.

**Statement.**
**Theorem 9.9** Under Assumptions 7.2, 7.3, and 7.4, for $\theta=r(\beta) \neq \theta _ {0}$, then $W \underset{p}{\longrightarrow} \infty$. For any $c\lt\infty$ the test "Reject $ℍ _ {0}$ if $W\gt c$ " is consistent against fixed alternatives.

**Proof.**
The Wald statistic for $ℍ _ {0}: \theta=r(\beta)=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ is $W=n\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\theta}^{-1}\left(\widehat{\theta}-\theta _ {0}\right)$. Under $ℍ _ {1}$, $\widehat{\theta} \xrightarrow[p]{ } \theta \neq \theta _ {0}$. Thus $\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\theta}^{-1}\left(\widehat{\theta}-\theta _ {0}\right) \underset{p}{\longrightarrow}\left(\theta-\theta _ {0}\right)^{\prime} 𝑽 _ {\theta}^{-1}\left(\theta-\theta _ {0}\right)\gt0$. Hence under $ℍ _ {1}, W \xrightarrow[p]{ } \infty$. Again, this implies that Wald tests are consistent.

**Note (addendum).** Mathematical completion (exact linear divergence rate $W/n \xrightarrow{p} \mu \gt 0$ and nonlinear finite-sample power caveat): Assume `Assumption 7.2`, `Assumption 7.3` ($\beta \mapsto \frac{\partial}{\partial\beta}r(\beta)^{\prime}$ continuous at the true $\beta$), `Assumption 7.4` ($𝑽 _ {\theta} = 𝑹(\beta)^{\prime}𝑽 _ {\beta}𝑹(\beta) \gt 0$), and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ at $\theta = r(\beta) \neq \theta _ {0} \in ℝ^{q}$. By `Theorem 7.8` and `Theorem 7.10`, $\widehat{\theta} \xrightarrow{p} \theta$ and $\widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta} \gt 0$, so $ℙ[\widehat{𝑽} _ {\theta} \gt 0] \to 1$ and `Theorem 6.6` gives $Q _ {n} := n^{-1}W = (\widehat{\theta} - \theta _ {0})^{\prime}\widehat{𝑽} _ {\theta}^{-1}(\widehat{\theta} - \theta _ {0}) \xrightarrow{p} \mu := (\theta - \theta _ {0})^{\prime}𝑽 _ {\theta}^{-1}(\theta - \theta _ {0}) \ge \lambda _ {\max}(𝑽 _ {\theta})^{-1}\Vert\theta - \theta _ {0}\Vert^{2} \gt 0$ (`Result (A.15 quadratic form and trace extrema)`). For every $M \in (0, \infty)$ and all $n \gt 2M/\mu$, $\lbrace W \le M\rbrace = \lbrace Q _ {n} \le M/n\rbrace \subseteq \lbrace\vert Q _ {n} - \mu\vert \ge \mu/2\rbrace$, whence $ℙ[W \le M] \to 0$, establishing $W \xrightarrow{p} +\infty$ at exact linear order $W/n \xrightarrow{p} \mu \gt 0$ and $ℙ[W \gt c] \to 1$ for all $c \lt \infty$ (moreover, if `Assumption 7.3` fails at an alternative $\beta$ so $𝑹(\beta)$ loses rank and $\widehat{𝑽} _ {\theta}$ becomes singular, $W$ may be undefined, while for rapidly growing gradients $\Vert 𝑹(\beta)\Vert$—such as $r(\beta) = \beta^{s}$ for large $s$ on ${\beta \gt 1}$ in `Example (9.17 powers of the mean)` where $\mu = (\beta^{s} - 1)^{2}/(s^{2}\beta^{2s-2}\sigma^{2}) \approx \beta^{2}/(s^{2}\sigma^{2})$ shrinks at rate $s^{-2}$—finite-sample Wald power can drop non-monotonically below size before $n \to \infty$ restores consistency; Nelson and Savin (1988)).

**Note.** The preceding paragraph gives the positive probability limit of the quadratic form before multiplication by sample size. Section 9.21 Power and Test Consistency. Source passage: Ch_09/Ch_09.md, lines 921-921; proof lines 919-919; manuscript p. 246.

**Note (references).** (1) Nelson, Forrest D. and N. E. Savin (1988): “The non-monotonicity of the power function of the Wald test in nonlinear models,” Working Paper, Department of Economics, University of Iowa. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L762-L872). Also: [`theorem_9_9_of_assumption7_1`](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L874-L1028)

---

### Definition (9.22 local alternatives)

**Depends on:** Definition (9.1 point hypothesis)

**Statement.**
The standard asymptotic method for power analysis uses what are called **local alternatives**. This is similar to our analysis of restriction estimation under misspecification (Section 8.13). The technique is to index the parameter by sample size so that the asymptotic distribution of the statistic is continuous in a localizing parameter. In this section we consider t-tests on real-valued parameters and in the next section Wald tests. Specifically, we consider parameter vectors $\beta _ {n}$ which are indexed by sample size $n$ and satisfy the real-valued relationship

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.17)
$$

where the scalar $h$ is called a **localizing parameter**. We index $\beta _ {n}$ and $\theta _ {n}$ by sample size to indicate their dependence on $n$. The way to think of (9.17) is that the true value of the parameters are $\beta _ {n}$ and $\theta _ {n}$. The parameter $\theta _ {n}$ is close to the hypothesized value $\theta _ {0}$, with deviation $n^{-1 / 2} h$.

The specification (9.17) states that for any fixed $h, \theta _ {n}$ approaches $\theta _ {0}$ as $n$ gets large. Thus $\theta _ {n}$ is "close" or "local" to $\theta _ {0}$. The concept of a localizing sequence (9.17) might seem odd since in the actual world the sample size cannot mechanically affect the value of the parameter. Thus (9.17) should not be interpreted literally. Instead, it should be interpreted as a technical device which allows the asymptotic distribution to be continuous in the alternative hypothesis.

**Note (addendum).** Mathematical completion: Indexing $\beta _ {n}$ by sample size $n$ means the observations $\lbrace(Y _ {n,i}, X _ {n,i})\rbrace _ {i=1}^{n}$ form a row-wise i.i.d. **triangular array** governed by a sequence of probability measures $\lbrace ℙ _ {n}\rbrace _ {n \ge 1}$ (`Definition (8.13 local misspecification)`). Existence of $\beta _ {n} \in ℝ^{k}$ solving $r(\beta _ {n}) = \theta _ {0} + n^{-1/2}h$ for all large $n$ follows from `Assumption 7.3`: if $r \in C^{1}(U)$ on an open neighborhood $U$ of $\beta _ {0} \in B _ {0}$ ($r(\beta _ {0}) = \theta _ {0}$) with $𝑹 := \nabla r(\beta _ {0}) \neq 𝟎$, the Implicit Function Theorem applied to $\phi(t, \delta) := r(\beta _ {0} + \delta 𝑹/\Vert 𝑹\Vert^{2}) - \theta _ {0} - th$ at $(0, 0)$ ($\frac{\partial\phi}{\partial\delta}(0, 0) = 1$) produces a smooth path $\beta _ {n} = \beta _ {0} + n^{-1/2}d + o(n^{-1/2})$ ($d = h𝑹/\Vert 𝑹\Vert^{2}$) satisfying $r(\beta _ {n}) = \theta _ {0} + n^{-1/2}h$ exactly for all large $n$. The Pitman (1949) $n^{-1/2}$ scaling is the unique critical rate for $\sqrt{n}$-consistent tests: if $\theta _ {n} - \theta _ {0} = a _ {n}h$ ($h \neq 0$) with $\sqrt{n}a _ {n} \to 0$, asymptotic rejection collapses to $\alpha$, whereas if $\sqrt{n}a _ {n} \to +\infty$, asymptotic rejection converges to ${1}$.

**Note.** Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 927-935; manuscript p. 246-247.

**Note (references).** (1) Pitman, E. J. G. (1949): *Notes on Non-Parametric Statistical Inference*, mimeographed lecture notes, Columbia University. · No DOI, ISBN or JSTOR identifier found.

---

### Definition (9.22 asymptotic local power)

**Depends on:** Definition (9.22 local alternatives), Definition (9.5 Type II error and power)

**Statement.**
Consider a t-test of $ℍ _ {0}$ against the one-sided alternative $ℍ _ {1}: \theta\gt\theta _ {0}$ which rejects $ℍ _ {0}$ for $T\gt c$ where $\Phi(c)=1-\alpha$. The **asymptotic local power** of this test is the limit (as the sample size diverges) of the rejection probability under the local alternative (9.17)

$$
    \begin{aligned}
    \lim _ {n \rightarrow \infty} ℙ\left[\text { Reject } ℍ _ {0}\right] & =\lim _ {n \rightarrow \infty} ℙ[T\gt c] \cr
    & =ℙ[Z+\delta\gt c] \cr
    & =1-\Phi(c-\delta) \cr
    & =\Phi(\delta-c) \cr
    & \stackrel{\text { def }}{=} \pi(\delta) .
    \end{aligned}
$$

We call $\pi(\delta)$ the **asymptotic local power function**.

**Referenced equations:**

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.17)
$$

**Note (addendum).** Mathematical completion: Along the triangular array $\lbrace ℙ _ {n}\rbrace$ of `Theorem 9.10`, $\pi(\delta) = \lim _ {n \to \infty} ℙ _ {n}[T(\theta _ {0}) \gt c] = \Phi(\delta - c)$ ($c = \Phi^{-1}(1 - \alpha)$, $\alpha \in (0, 1){}$) satisfies $\pi(0) = \alpha$, $\pi^{\prime}(\delta) = \phi(\delta - c) \gt 0$ for all $\delta \in ℝ$, $\lim _ {\delta \to -\infty}\pi(\delta) = 0$, and $\lim _ {\delta \to +\infty}\pi(\delta) = 1$; thus the one-sided asymptotic $t$-test is **asymptotically unbiased** ($\pi(\delta) \gt \alpha$ for all ${\delta \gt 0}$ and $\pi(\delta) \le \alpha$ for all ${\delta \le 0}$; van der Vaart (1998, Chapter 14)).

**Note.** The derivation of (9.18) identifies Z as standard normal and δ as the localizing parameter h divided by the asymptotic standard deviation. Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 965-977; manuscript p. 247.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Result (9.22 standardized local departure)

**Depends on:** Definition (9.22 local alternatives)

**Regime.** Scalar local alternatives with the stated standard-error approximation.

**Delivers.** A standard-error interpretation of the local power parameter.

**Statement.**
The coefficient $\delta$ can be interpreted as the parameter deviation measured as a multiple of the standard error $s(\widehat{\theta})$.

**Proof.**
To see this, recall that $s(\widehat{\theta})=n^{-1 / 2} \sqrt{\widehat{V} _ {\theta}} \simeq n^{-1 / 2} \sqrt{V _ {\theta}}$ and then note that

$$
    \delta=\frac{h}{\sqrt{V _ {\theta}}} \simeq \frac{n^{-1 / 2} h}{s(\widehat{\theta})}=\frac{\theta _ {n}-\theta _ {0}}{s(\widehat{\theta})} .
$$

Thus $\delta$ approximately equals the deviation $\theta _ {n}-\theta _ {0}$ expressed as multiples of the standard error $s(\widehat{\theta})$. Thus as we examine Figure 9.3(a) we can interpret the power function at $\delta=1$ (e.g. 26\% for a 5\% size test) as the power when the parameter $\theta _ {n}$ is one standard error above the hypothesized value.

**Note (addendum).** Mathematical completion: Under the triangular-array conditions of `Theorem 9.10` ($\widehat{V} _ {\theta} \xrightarrow{p} V _ {\theta} \gt 0$ under $ℙ _ {n}$ and $\theta _ {n} - \theta _ {0} = n^{-1/2}h$), the heuristic approximation $\simeq$ is an exact convergence-in-probability identity: $\frac{\theta _ {n} - \theta _ {0}}{s(\widehat{\theta})} = \frac{n^{-1/2}h}{n^{-1/2}\sqrt{\widehat{V} _ {\theta}}} = \frac{h}{\sqrt{\widehat{V} _ {\theta}}} \xrightarrow{p} \frac{h}{\sqrt{V _ {\theta}}} = \delta$ by `Theorem 6.6` (with exact ratio $\frac{(\theta _ {n} - \theta _ {0})/s(\widehat{\theta})}{\delta} = \sqrt{V _ {\theta}/\widehat{V} _ {\theta}} = 1 + o _ {p}(1)$ whenever $h \neq 0$). At $\alpha = 0.05$ ($c = \Phi^{-1}(0.95) \approx 1.64485$) and $\delta = 1$, $\pi(1) = \Phi(1 - 1.64485) \approx 0.25951 \simeq 26{\char"25}$.

**Note.** The paragraph uses the standard-error approximation and local sequence, then interprets a departure of one standard error. Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 987-987; proof lines 988-994; manuscript p. 248.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L2948-L3007)

---

### Theorem 9.10

**Depends on:** Definition (9.22 local alternatives), Definition (9.22 asymptotic local power), Definition (9.2 absolute t-statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4

**Regime.** i.i.d. observations, finite fourth moments, nonsingular regressor moment matrix, differentiable full-rank restriction and positive definite restriction covariance, scalar local alternatives at the inverse-square-root sample-size rate, inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** A shifted standard normal limit and the asymptotic local power of one- and two-sided t-tests.

**Statement.**
**Theorem 9.10** Under Assumptions 7.2, 7.3, 7.4, and $\theta _ {n}=r\left(\beta _ {n}\right)=r _ {0}+n^{-1 / 2} h$, then

$$
    T\left(\theta _ {0}\right)=\frac{\widehat{\theta}-\theta _ {0}}{s(\widehat{\theta})} \underset{d}{\longrightarrow} Z+\delta
$$

where $Z \sim \mathrm{\nobreakspace N}(0,1)$ and $\delta=h / \sqrt{V _ {\theta}}$. For $c$ such that $\Phi(c)=1-\alpha$,

$$
    ℙ\left[T\left(\theta _ {0}\right)\gt c\right] \longrightarrow \Phi(\delta-c) .
$$

Furthermore, for $c$ such that $\Phi(c)=1-\alpha / 2$,

$$
    ℙ\left[\left\vert T\left(\theta _ {0}\right)\right\vert\gt c\right] \longrightarrow \Phi(\delta-c)+\Phi(-\delta-c) .
$$

**Referenced equations:**

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.17)
$$

**Proof.**
To evaluate the asymptotic distribution of the test statistic we start by examining the scaled estimator centered at the hypothesized value $\theta _ {0}$. Breaking it into a term centered at the true value $\theta _ {n}$ and a remainder we find

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right)=\sqrt{n}\left(\widehat{\theta}-\theta _ {n}\right)+\sqrt{n}\left(\theta _ {n}-\theta _ {0}\right)=\sqrt{n}\left(\widehat{\theta}-\theta _ {n}\right)+h
$$

where the second equality is (9.17). The first term is asymptotically normal:

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {n}\right) \underset{d}{\longrightarrow} \sqrt{V _ {\theta}} Z
$$

where $Z \sim \mathrm{\nobreakspace N}(0,1)$. Therefore

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \xrightarrow[d]{ } \sqrt{V _ {\theta}} Z+h \sim \mathrm{\nobreakspace N}\left(h, V _ {\theta}\right) .
$$

This asymptotic distribution depends continuously on the localizing parameter $h$.

Applied to the t statistic we find

$$
    T=\frac{\widehat{\theta}-\theta _ {0}}{s(\widehat{\theta})} \underset{d}{\longrightarrow} \frac{\sqrt{V _ {\theta}} Z+h}{\sqrt{V _ {\theta}}} \sim Z+\delta \qquad (9.18)
$$

where $\delta=h / \sqrt{V _ {\theta}}$. This generalizes Theorem 9.1 (which assumes $ℍ _ {0}$ is true) to allow for local alternatives of the form (9.17).

Consider a t-test of $ℍ _ {0}$ against the one-sided alternative $ℍ _ {1}: \theta\gt\theta _ {0}$ which rejects $ℍ _ {0}$ for $T\gt c$ where $\Phi(c)=1-\alpha$. The **asymptotic local power** of this test is the limit (as the sample size diverges) of the rejection probability under the local alternative (9.17)

$$
    \begin{aligned}
    \lim _ {n \rightarrow \infty} ℙ\left[\text { Reject } ℍ _ {0}\right] & =\lim _ {n \rightarrow \infty} ℙ[T\gt c] \cr
    & =ℙ[Z+\delta\gt c] \cr
    & =1-\Phi(c-\delta) \cr
    & =\Phi(\delta-c) \cr
    & \stackrel{\text { def }}{=} \pi(\delta) .
    \end{aligned}
$$

We call $\pi(\delta)$ the **asymptotic local power function**.

The analysis of a two-sided t test is similar. (9.18) implies that

$$
    T=\left\vert\frac{\widehat{\theta}-\theta _ {0}}{s(\widehat{\theta})}\right\vert \underset{d}{\longrightarrow}\vert Z+\delta\vert
$$

and thus the local power of a two-sided t test is

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\text { Reject } ℍ _ {0}\right]=\lim _ {n \rightarrow \infty} ℙ[T\gt c]=ℙ[\vert Z+\delta\vert\gt c]=\Phi(\delta-c)+\Phi(-\delta-c)
$$

which is monotonically increasing in $\vert\delta\vert$.

**Note (printed slip).** The theorem states the local alternative as θₙ = r(βₙ) = r₀ + n^(−1/2) h; no r₀ is defined, so read θ₀, as in (9.17) and in the statistic T(θ₀).

**Note (addendum).** Mathematical completion (complete triangular-array derivation of `Theorem 9.10` and strict monotonicity of two-sided local power in $\vert\delta\vert$): (1) *Exact triangular-array conditions and proof*: Because $\beta _ {n}$ varies with $n$, single-distribution i.i.d. theorems (`Theorem 7.9`, `Theorem 7.10`) require triangular-array justification: let $\lbrace(Y _ {n,i}, X _ {n,i})\rbrace _ {i=1}^{n} \stackrel{\text{i.i.d.}}{\sim} ℙ _ {n}$ satisfy $Y _ {n,i} = X _ {n,i}^{\prime}\beta _ {n} + e _ {n,i}$ with $𝔼 _ {n}[X _ {n,i}e _ {n,i}] = 𝟎$, $\beta _ {n} = \beta _ {0} + n^{-1/2}d + o(n^{-1/2})$ solving $r(\beta _ {n}) = \theta _ {0} + n^{-1/2}h$ where $r \in C^{1}(U)$ on an open neighborhood $U$ of $\beta _ {0}$ ($r(\beta _ {0}) = \theta _ {0}$, $𝑹 := \nabla r(\beta _ {0}) \neq 𝟎$, so $h = 𝑹^{\prime}d$), uniform fourth-moment integrability $\lim _ {M \to \infty}\sup _ {n}𝔼 _ {n}[(\Vert X _ {n,i}\Vert^{4} + e _ {n,i}^{4})\mathbb{1}\lbrace\Vert X _ {n,i}\Vert + \vert e _ {n,i}\vert \gt M\rbrace] = 0$ (automatic in a constant-design shift model $Y _ {n,i} = X _ {i}^{\prime}\beta _ {n} + e _ {i}$ under `Assumption 7.2`), $𝑸 _ {XX,n} := 𝔼 _ {n}[X _ {n,i}X _ {n,i}^{\prime}] \to 𝑸 _ {XX} \gt 0$, and $\Omega _ {n} := 𝔼 _ {n}[X _ {n,i}X _ {n,i}^{\prime}e _ {n,i}^{2}] \to \Omega$ with $V _ {\theta} := 𝑹^{\prime}𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1}𝑹 \gt 0$. By Cauchy–Schwarz and the triangular-array WLLN and Lindeberg–Feller CLT (`Theorem 6.4`, `hansen_2022_probabilitystatistics :: Theorem 9.1`; the WLLN is `hansen_2022_probabilitystatistics :: Result (9.5 weak law under uniform integrability)` applied row-wise, with `hansen_2022_probabilitystatistics :: Theorem 9.6` for uniform integrability), $\widehat{𝑸} _ {XX,n} \xrightarrow{p} 𝑸 _ {XX}$ and $n^{-1/2}\sum _ {i=1}^{n}X _ {n,i}e _ {n,i} \xrightarrow{d} \mathrm{N}(𝟎, \Omega)$, whence $\sqrt{n}(\widehat{\beta} _ {n} - \beta _ {n}) \xrightarrow{d} Z _ {\beta} \sim \mathrm{N}(𝟎, 𝑽 _ {\beta})$ and $\widehat{𝑽} _ {\beta,n} \xrightarrow{p} 𝑽 _ {\beta}$. Differentiability of $r$ at $\beta _ {0}$ alone already gives $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) = 𝑹^{\prime}\sqrt{n}(\widehat{\beta} _ {n} - \beta _ {n}) + o _ {p}(1)$ (expand $r(\widehat{\beta} _ {n})$ and $r(\beta _ {n})$ about $\beta _ {0}$, both within $O _ {p}(n^{-1/2})$ of it), while $\widehat{𝑹} _ {n} \xrightarrow{p} 𝑹$ uses $\nabla r$ near $\beta _ {0}$ and continuous at $\beta _ {0}$ (`Assumption 7.3`); alternatively, $r \in C^{1}(U)$ and the Mean Value Theorem on $U$ (w.p.a. 1 since $\widehat{\beta} _ {n} - \beta _ {0} = O _ {p}(n^{-1/2}) \xrightarrow{p} 0$) yield $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) = \nabla r(\widetilde{\beta} _ {n})^{\prime}\sqrt{n}(\widehat{\beta} _ {n} - \beta _ {n})$ for $\widetilde{\beta} _ {n}$ between $\widehat{\beta} _ {n}$ and $\beta _ {n}$, so $\nabla r(\widetilde{\beta} _ {n}) \xrightarrow{p} 𝑹$ and $\widehat{𝑹} _ {n} = \nabla r(\widehat{\beta} _ {n}) \xrightarrow{p} 𝑹$ yield $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) \xrightarrow{d} \sqrt{V _ {\theta}}Z$ ($Z \sim \mathrm{N}(0, 1){}$) and $\widehat{V} _ {\theta,n} \xrightarrow{p} V _ {\theta} \gt 0$. Slutsky's theorem (`Theorem 6.7`) gives $T(\theta _ {0}) = \frac{\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) + h}{\sqrt{\widehat{V} _ {\theta,n}}} \xrightarrow{d} Z + \delta$, and Portmanteau continuity at $\pm c$ gives $ℙ _ {n}[T(\theta _ {0}) \gt c] \to 1 - \Phi(c - \delta) = \Phi(\delta - c)$ and $ℙ _ {n}[\vert T(\theta _ {0})\vert \gt c] \to \Phi(\delta - c) + \Phi(-\delta - c)$. (2) *Proof of strict monotonicity in* $\vert\delta\vert$: For $\alpha \in (0, 1)$, $c = \Phi^{-1}(1 - \alpha/2) \gt 0$, and $g(\delta) := \Phi(\delta - c) + \Phi(-\delta - c)$ satisfies $g(-\delta) = g(\delta)$ and $g^{\prime}(\delta) = \phi(\delta - c) - \phi(\delta + c) = (2\pi)^{-1/2}e^{-(\delta^{2}+c^{2})/2}(e^{c\delta} - e^{-c\delta}) \gt 0$ for every ${\delta \gt 0}$ (since $c\delta \gt 0$), proving $g(\delta)$ is strictly increasing in $\vert\delta\vert$ with unique global minimum $g(0) = \alpha$.

**Note.** Section 9.22 derives the normal shift and calculates the one-sided probability while defining local power. The calculation directly above the theorem gives the two-sided probability. Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 1017-1033; proof lines 937-977, 1003-1015; manuscript p. 249.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L3011-L3302). Also: [`theorem_9_10_two_sided_power_strictMono`](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L3304-L3364)

---

### Definition (9.23 vector local alternatives)

**Depends on:** Definition (9.22 local alternatives)

**Statement.**
In this section we extend the local power analysis of the previous section to the case of vector-valued alternatives. We generalize (9.17) to vector-valued $\theta _ {n}$. The local parameterization is

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.19)
$$

where $h$ is $q \times 1$.

**Referenced equations:**

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.17)
$$

**Note (addendum).** Mathematical completion: Under `Assumption 7.3` ($r \in C^{1}(U)$ on an open neighborhood $U \subseteq ℝ^{k}$ of $\beta _ {0} \in B _ {0}$ with $r(\beta _ {0}) = \theta _ {0}$ and full row rank $\mathop{\mathrm{rank}}\nolimits(𝑹(\beta _ {0})^{\prime}) = q \le k$), the derivative $Dr(\beta _ {0}) = 𝑹(\beta _ {0})^{\prime} : ℝ^{k} \to ℝ^{q}$ is surjective with right inverse $𝑹^{+} _ {\beta _ {0}} := 𝑹(\beta _ {0})(𝑹(\beta _ {0})^{\prime}𝑹(\beta _ {0}))^{-1}$; by the Implicit Function Theorem applied to $F(t, u) := r(\beta _ {0} + 𝑹^{+} _ {\beta _ {0}}u) - \theta _ {0} - th$ at $(0, 𝟎) \in ℝ \times ℝ^{q}$ ($\frac{\partial F}{\partial u}(0, 𝟎) = 𝑰 _ {q}$), for every $h \in ℝ^{q}$ and all sufficiently large $n$ there exists $\beta _ {n} = \beta _ {0} + n^{-1/2}d + o(n^{-1/2})$ ($d = 𝑹^{+} _ {\beta _ {0}}h$, so $𝑹(\beta _ {0})^{\prime}d = h$) satisfying $r(\beta _ {n}) = \theta _ {0} + n^{-1/2}h$ exactly.

**Note.** Section 9.23 Asymptotic Local Power, Vector Case. Source passage: Ch_09/Ch_09.md, lines 1037-1043; manuscript p. 249.

---

### Theorem 9.11

**Depends on:** Definition (9.23 vector local alternatives), Definition (9.9 Wald statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4, Theorem 5.3

**Regime.** i.i.d. observations, finite fourth moments, nonsingular regressor moment matrix, differentiable full-rank restriction and positive definite restriction covariance, vector local alternatives at the inverse-square-root sample-size rate, inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** A noncentral chi-square limit for the Wald statistic and the corresponding local rejection probability.

**Statement.**
**Theorem 9.11** Under Assumptions 7.2, 7.3, 7.4, and $\theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h$, then $W \underset{d}{\longrightarrow} \chi _ {q}^{2}(\lambda)$ where $\lambda=h^{\prime} 𝑽 _ {\theta}^{-1} h$. Furthermore, for $c$ such that $ℙ\left[\chi _ {q}^{2}\gt c\right]=$ $\alpha, ℙ[W\gt c] \longrightarrow ℙ\left[\chi _ {q}^{2}(\lambda)\gt c\right]$.

**Referenced equations:**

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.19)
$$

**Proof.**
Under (9.19),

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right)=\sqrt{n}\left(\widehat{\theta}-\theta _ {n}\right)+h \underset{d}{\longrightarrow} Z _ {h} \sim \mathrm{\nobreakspace N}\left(h, 𝑽 _ {\theta}\right),
$$

a normal random vector with mean $h$ and covariance matrix $𝑽 _ {\theta}$.

Applied to the Wald statistic we find

$$
    W=n\left(\widehat{\theta}-\theta _ {0}\right)^{\prime} \widehat{𝑽} _ {\theta}^{-1}\left(\widehat{\theta}-\theta _ {0}\right)\underset{d}{\longrightarrow} Z _ {h}^{\prime} 𝑽 _ {\theta}^{-1} Z _ {h} \sim \chi _ {q}^{2}(\lambda) \qquad (9.20)
$$

where $\lambda=h^{\prime} 𝑽^{-1} h$. $\chi _ {q}^{2}(\lambda)$ is a non-central chi-square random variable with non-centrality parameter $\lambda$. (Theorem 5.3.6.)

The convergence (9.20) shows that under the local alternatives (9.19), $W \xrightarrow[d]{ } \chi _ {q}^{2}(\lambda)$. This generalizes the null asymptotic distribution which obtains as the special case $\lambda=0$. We can use this result to obtain a continuous asymptotic approximation to the power function. For any significance level ${\alpha\gt0}$ set the asymptotic critical value $c$ so that $ℙ\left[\chi _ {q}^{2}\gt c\right]=\alpha$. Then as $n \rightarrow \infty$,

$$
    ℙ[W\gt c] \longrightarrow ℙ\left[\chi _ {q}^{2}(\lambda)\gt c\right] \stackrel{\text { def }}{=} \pi(\lambda) .
$$

The asymptotic local power function $\pi(\lambda)$ depends only on $\alpha, q$, and $\lambda$.

**Note (printed slip).** Just after (9.20) the non-centrality parameter is printed λ = h′V⁻¹h; the matrix is Vθ, as in (9.20) and in the statement of the theorem, so λ = h′Vθ⁻¹h.

**Note (addendum).** Mathematical completion (triangular-array proof, noncentrality convention, Pitman local equivalence of the trinity $W, J^{\ast}, H, S$, and strict monotonicity of $\pi(\lambda){}$): (1) *Triangular-array proof and noncentrality convention*: Under the vector triangular-array conditions of `Theorem 9.10` ($r \in C^{1}(U)$ near $\beta _ {0}$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, $\beta _ {n} = \beta _ {0} + n^{-1/2}d + o(n^{-1/2})$ solving $r(\beta _ {n}) = \theta _ {0} + n^{-1/2}h$ with $h = 𝑹^{\prime}d$, uniform fourth-moment integrability under $ℙ _ {n}$, and $𝑽 _ {\theta} = 𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$ with $\widehat{𝑽} _ {\beta,n} \xrightarrow{p} 𝑽 _ {\beta}$), row-wise MVT around $\beta _ {n}$ and the Lindeberg–Feller CLT (`Theorem 6.4`) yield $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) \xrightarrow{d} \mathrm{N}(𝟎, 𝑽 _ {\theta})$ and $\widehat{𝑽} _ {\theta,n} \xrightarrow{p} 𝑽 _ {\theta} \gt 0$, whence $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {0}) = \sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) + h \xrightarrow{d} Z _ {h} \sim \mathrm{N}(h, 𝑽 _ {\theta})$. Setting $U := 𝑽 _ {\theta}^{-1/2}Z _ {h} \sim \mathrm{N}(𝑽 _ {\theta}^{-1/2}h, 𝑰 _ {q})$, Slutsky's theorem (`Theorem 6.7`) and item 6 of `Theorem 5.3` (which the proof writes with a `.6` sub-item suffix) give $W \xrightarrow{d} Z _ {h}^{\prime}𝑽 _ {\theta}^{-1}Z _ {h} = U^{\prime}U \sim \chi _ {q}^{2}(\lambda)$ with $\lambda = \Vert 𝑽 _ {\theta}^{-1/2}h\Vert^{2} = h^{\prime}𝑽 _ {\theta}^{-1}h = d^{\prime}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}d \ge 0$ (matching `hansen_2022_probabilitystatistics :: Definition (3.19 non-central chi-square distribution)` and `hansen_2022_probabilitystatistics :: Theorem 5.22`, where $\chi _ {q}^{2}(\lambda)$ has $\mathop{\mathrm{Poisson}}\nolimits(\lambda/2)$ mixture weights $w _ {m}(\lambda) = e^{-\lambda/2}\frac{(\lambda/2)^{m}}{m!}$ over $\chi _ {q+2m}^{2}$, `hansen_2022_probabilitystatistics :: Theorem 5.23`; some external texts define the noncentrality parameter as $\lambda/2$). Continuity of the $\chi _ {q}^{2}(\lambda)$ CDF on $(0, \infty)$ gives $ℙ _ {n}[W \gt c] \to ℙ[\chi _ {q}^{2}(\lambda) \gt c] = \pi(\lambda)$ at $c = G _ {q}^{-1}(1 - \alpha) \gt 0$. (2) *Pitman local equivalence of* $W, J^{\ast}, H$ *(and* $W^{0}, J^{0}, q F, S$ *under homoskedasticity)*: When $𝑽 _ {\beta} \gt 0$, under $\beta _ {n} = \beta _ {0} + n^{-1/2}d + o(n^{-1/2})$ feasibility of $\beta _ {0} \in B _ {0}$ yields $J^{\ast}(\widetilde{\beta} _ {\mathrm{emd}}) \le J^{\ast}(\beta _ {0}) = O _ {p}(1)$, so $\widetilde{\beta} _ {\mathrm{emd}} - \beta _ {0} = O _ {p}(n^{-1/2})$; row-wise MVT $0 = r(\widetilde{\beta} _ {\mathrm{emd}}) - \theta _ {0} = 𝑹 _ {n}^{\ast\prime}(\widetilde{\beta} _ {\mathrm{emd}} - \beta _ {0})$ and the Lagrange FOC $\widehat{𝑽} _ {\beta,n}^{-1}(\widehat{\beta} _ {n} - \widetilde{\beta} _ {\mathrm{emd}}) = \widehat{𝑹} _ {\mathrm{md}}\widetilde{\lambda}$ give $\sqrt{n}(\widehat{\beta} _ {n} - \widetilde{\beta} _ {\mathrm{emd}}) = 𝑽 _ {\beta}𝑹𝑽 _ {\theta}^{-1}[𝑹^{\prime}\sqrt{n}(\widehat{\beta} _ {n} - \beta _ {n}) + h] + o _ {p}(1) = 𝑽 _ {\beta}𝑹𝑽 _ {\theta}^{-1}\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {0}) + o _ {p}(1)$, proving $J^{\ast} = W + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}(\lambda)$ and $H = W + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}(\lambda)$ (and under $𝔼 _ {n}[e _ {n,i}^{2} \mid X _ {n,i}] = \sigma^{2} \gt 0$, $W^{0}, J^{0}, q F, S$ likewise equal $W + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}(\lambda)$, sharing identical first-order local power; Newey and McFadden (1994, Theorem 9.2); van der Vaart (1998, Theorem 16.7)). (3) *Strict monotonicity of* $\pi(\lambda)$: Differentiating $\pi(\lambda) = \sum _ {m=0}^{\infty}e^{-\lambda/2}\frac{(\lambda/2)^{m}}{m!}\bar{G} _ {q+2m}(c)$ ($\bar{G} _ {\nu}(c) := ℙ[\chi _ {\nu}^{2} \gt c]$) termwise on $[0, \infty)$ yields $\pi^{\prime}(\lambda) = \frac{1}{2}\sum _ {m=0}^{\infty}e^{-\lambda/2}\frac{(\lambda/2)^{m}}{m!}[\bar{G} _ {q+2m+2}(c) - \bar{G} _ {q+2m}(c)] \gt 0$ since $\chi _ {q+2m+2}^{2} \stackrel{d}{=} \chi _ {q+2m}^{2} + \chi _ {2}^{2}$ strictly dominates $\chi _ {q+2m}^{2}$ at every $c \gt 0$, with $\lim _ {\lambda \to +\infty}\pi(\lambda) = 1$.

**Note.** The preceding paragraphs obtain the mean-shifted normal vector, take its quadratic form and evaluate its upper tail. Section 9.23 Asymptotic Local Power, Vector Case. Source passage: Ch_09/Ch_09.md, lines 1069-1069; proof lines 1045-1067; manuscript p. 250.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L3376-L3608). Also: [`theorem_9_11_local_power_mono`](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L3610-L3618)

---

[Previous part](part_03.md) · End of [`ch09`](../ch09.md)
