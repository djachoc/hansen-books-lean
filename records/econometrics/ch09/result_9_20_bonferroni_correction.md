[Econometrics: records](../README.md) / [`ch09`](README.md)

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
