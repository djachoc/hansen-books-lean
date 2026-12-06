[Econometrics: records](../README.md) / [`ch05`](README.md)

### Theorem 5.13

**Depends on:** Definition (5.5 normal regression model), Definition (5.13 joint exclusion restriction), Result (5.13 equivalent F statistic), Definition (5.12 critical value and significance level), Theorem 5.7

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model). The q joint exclusions hold, with positive numerator and denominator degrees of freedom.

**Delivers.** Exact F null distribution and a size-α upper-tail test.

**Statement.**
**Theorem 5.13** In the normal regression model, if the null hypothesis (5.16) is true, then for $F$ defined in (5.19), $F \sim F _ {q, n-k}$. If $c$ is set so that $ℙ\left[F _ {q, n-k} \geq c\right]=\alpha$ then the test "Reject $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $F\gt c$ " has significance level $\alpha$.

**Referenced equations:**

$$
    ℍ _ {0}: \beta _ {2}=0 . \qquad (5.16)
$$

$$
    \mathrm{F}=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)} . \qquad (5.19)
$$

$$
    \widehat{\sigma}^{2}=n^{-1} \widehat{𝒆}^{\prime} \widehat{𝒆}=n^{-1} 𝒆^{\prime} 𝑴 𝑴 𝒆=n^{-1} 𝒆^{\prime} 𝑴 𝒆 \qquad (3.28)
$$

**Proof.**
To develop an appropriate critical value we need the null distribution of F. Recall from (3.28) that $n \widehat{\sigma}^{2}=𝒆^{\prime} 𝑴 𝒆$ where $𝑴=𝑰 _ {n}-𝑷$ with $𝑷=𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}$. Similarly, under $ℍ _ {0}, n \tilde{\sigma}^{2}=𝒆^{\prime} 𝑴 _ {1} 𝒆$ where $𝑴=$ $𝑰 _ {n}-𝑷 _ {1}$ with $𝑷 _ {1}=𝑿 _ {1}\left(𝑿 _ {1}^{\prime} 𝑿 _ {1}\right)^{-1} 𝑿 _ {1}^{\prime}$. You can calculate that $𝑴 _ {1}-𝑴=𝑷-𝑷 _ {1}$ is idempotent with rank $q$. Furthermore, $\left(𝑴 _ {1}-𝑴\right) 𝑴=0$. It follows that $𝒆^{\prime}\left(𝑴 _ {1}-𝑴\right) 𝒆 \sim \chi _ {q}^{2}$ and is independent of $𝒆^{\prime} 𝑴 𝒆$. Hence

$$
    \mathrm{F}=\frac{𝒆^{\prime}\left(𝑴 _ {1}-𝑴\right) 𝒆 / q}{𝒆^{\prime} 𝑴 𝒆 /(n-k)} \sim \frac{\chi _ {q}^{2} / q}{\chi _ {n-k}^{2} /(n-k)} \sim F _ {q, n-k}
$$

an exact $F$ distribution with degrees of freedom $q$ and $n-k$, respectively. Thus under $ℍ _ {0}$, the $F$ statistic has an exact $F$ distribution.

The critical values are selected from the upper tail of the $F$ distribution. For a given significance level $\alpha$ (typically $\alpha=0.05$ ) we select the critical value $c$ so that $ℙ\left[F _ {q, n-k} \geq c\right]=\alpha$. For example, in MATLAB the expression is `finv(1-α,q,n-k)`. The test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $F\gt c$ and does not reject $ℍ _ {0}$ otherwise. The p-value of the test is $p=1-G _ {q, n-k}(F)$ where $G _ {q, n-k}(u)$ is the $F _ {q, n-k}$ distribution function. In MATLAB, the p-value is computed as `1-fcdf(f,q,n-k)`. It is equivalent to reject $ℍ _ {0}$ if $F\gt c$ or $p\lt\alpha$.

**Note (printed slip).** The derivation prints “where $𝑴=𝑰 _ {n}-𝑷 _ {1}$” for the annihilator of the restricted regression. Read $𝑴 _ {1}=𝑰 _ {n}-𝑷 _ {1}$; the symbol $𝑴$ already denotes $𝑰 _ {n}-𝑷$.

**Note (printed slip).** The derivation prints $\text{“}𝒆^{\prime}\left(𝑴 _ {1}-𝑴\right) 𝒆 \sim \chi _ {q}^{2}$”. With error variance $\sigma^{2}$ this quadratic form is $\sigma^{2}$ times a $\chi _ {q}^{2}$ variable: read $𝒆^{\prime}\left(𝑴 _ {1}-𝑴\right) 𝒆 / \sigma^{2} \sim \chi _ {q}^{2}$. The same factor multiplies $𝒆^{\prime} 𝑴 𝒆$ and cancels in the ratio, so the displayed $\mathrm{F} \sim F _ {q, n-k}$ stands.

**Note (addendum).** Mathematical completion: Assume $\alpha \in (0, 1)$, $n \gt k = k _ {1} + q$ with $q \ge 1$ ($k _ {1} \ge 1$; if $k _ {1} = 0$, set $𝑷 _ {1} = 𝟎$ and $𝑴 _ {1} = 𝑰 _ {n}$), $\sigma^{2} \gt 0$, mutually independent observations in `Definition (5.5 normal regression model)`, $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, and $ℍ _ {0} : \beta _ {2} = 𝟎$ (so $𝒀 = 𝑿 _ {1}\beta _ {1} + 𝒆$ and $𝑴 _ {1}𝒀 = 𝑴 _ {1}𝒆$ since $𝑴 _ {1}𝑿 _ {1} = 𝟎$). Three skipped steps complete the proof both conditionally on $𝑿$ and unconditionally: (1) *Idempotence, rank* $q$*, and orthogonality*: On $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$, $𝑿 _ {1} = 𝑿\bigl[\substack{𝑰 _ {k _ {1}}\cr 𝟎}\bigr]$ implies $𝑷𝑿 _ {1} = 𝑿 _ {1}$, hence $𝑷𝑷 _ {1} = 𝑷 _ {1}$ and $𝑷 _ {1}𝑷 = (𝑷𝑷 _ {1})' = 𝑷 _ {1}$. Therefore $𝑸 _ {\Delta} := 𝑴 _ {1} - 𝑴 = 𝑷 - 𝑷 _ {1}$ is symmetric ($𝑸 _ {\Delta}' = 𝑸 _ {\Delta}$), idempotent ($𝑸 _ {\Delta}^{2} = 𝑷^{2} - 𝑷𝑷 _ {1} - 𝑷 _ {1}𝑷 + 𝑷 _ {1}^{2} = 𝑷 - 𝑷 _ {1} = 𝑸 _ {\Delta}$), of rank $\mathop{\mathrm{rank}}\nolimits(𝑸 _ {\Delta}) = \mathop{\mathrm{tr}}\nolimits(𝑷 - 𝑷 _ {1}) = k - k _ {1} = q$ (`Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)`, `Theorem 3.3`), and satisfies $𝑸 _ {\Delta}𝑴 = (𝑷 - 𝑷 _ {1})(𝑰 _ {n} - 𝑷) = 𝟎$. (2) *Conditional chi-square laws and independence*: Conditional on $𝑿$, $𝒛 := \sigma^{-1}𝒆 \mid 𝑿 \sim \mathrm{N}(𝟎, 𝑰 _ {n})$, so the stacked vector $((𝑸 _ {\Delta}𝒛)', (𝑴𝒛)')'$ is jointly normal (`Theorem 5.2`) with cross-covariance $𝑸 _ {\Delta}𝑰 _ {n}𝑴' = 𝑸 _ {\Delta}𝑴 = 𝟎$. By item 2 of `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.13`), $𝑸 _ {\Delta}𝒛 \perp 𝑴𝒛 \mid 𝑿$, so their squared Euclidean norms $W _ {1} := \Vert 𝑸 _ {\Delta}𝒛\Vert^{2} = \sigma^{-2}𝒆'(𝑴 _ {1} - 𝑴)𝒆$ and $W _ {2} := \Vert 𝑴𝒛\Vert^{2} = \sigma^{-2}𝒆'𝑴𝒆$ are conditionally independent given $𝑿$; spectral diagonalization of symmetric idempotent $𝑸 _ {\Delta}$ (rank $q$) and $𝑴$ (rank $n - k$) as in `Theorem 5.7` gives $W _ {1} \mid 𝑿 \sim \chi _ {q}^{2}$ and $W _ {2} \mid 𝑿 \sim \chi _ {n-k}^{2}$, whence `hansen_2022_probabilitystatistics :: Theorem 5.21` yields $\mathrm{F} = (W _ {1}/q)/(W _ {2}/(n - k)) \mid 𝑿 \sim F _ {q, n-k}$. (3) *Unconditional* $F _ {q,n-k}$ *law and exact size*: Because $F _ {q, n-k}$ does not depend on $𝑿$, the law of iterated expectations $ℙ(\mathrm{F} \le u) = 𝔼[ℙ(\mathrm{F} \le u \mid 𝑿)] = G _ {q, n-k}(u)$ proves $\mathrm{F} \sim F _ {q, n-k}$ **unconditionally** (and $\mathrm{F} \perp 𝑿$) for stochastic $𝑿$, and continuity of $G _ {q, n-k}$ on $(0, \infty)$ gives $ℙ(\mathrm{F} = c) = 0$ and $ℙ(\mathrm{F} \gt c \mid 𝑿) = ℙ(\mathrm{F} \gt c) = \alpha$ at $c = G _ {q, n-k}^{-1}(1 - \alpha)$ (note also that when $q = 1$, $\mathrm{F} = T^{2}$ recovers `Theorem 5.12`).

**Note.** Section 5.13 derives the ratio of independent quadratic forms and selects its upper-tail critical value. Section 5.13 Likelihood Ratio Test. Source passage: Ch_05/Ch_05.md, lines 659-659; proof lines 647-655; manuscript p. 152.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L2072-L2334)
