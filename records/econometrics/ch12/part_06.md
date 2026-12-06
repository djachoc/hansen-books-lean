[Econometrics: records](../README.md) / [`ch12`](../ch12.md) / part 6 of 14

### Theorem 12.6

**Depends on:** Assumption 12.2, Theorem 12.5, Definition (12.21 Wald statistic for 2SLS), Assumption 7.3

**Regime.** i.i.d. under H_0: r(beta) = theta_0; inherited: Assumption 12.2, Assumption 7.3

**Delivers.** asymptotic chi^2_q null distribution of W and asymptotic size alpha of the Wald test

**Statement.**
**Theorem 12.6** Under Assumption 12.2, Assumption 7.3, and $ℍ _ {0}$, then as $n \rightarrow$ $\infty, W \underset{d}{\longrightarrow} \chi _ {q}^{2}$. For $c$ satisfying $\alpha=1-G _ {q}(c), ℙ\left[W\gt c \mid ℍ _ {0}\right] \longrightarrow \alpha$ so the test "Reject $ℍ _ {0}$ if $W\gt c$ " has asymptotic size $\alpha$.

**Proof.**
From Theorem 12.5 we deduce that $W$ is asymptotically chi-square distributed. Let $G _ {q}(u)$ denote the $\chi _ {q}^{2}$ distribution function.

**Note (addendum).** Mathematical completion: Complete proof from `Theorem 12.5`: Under `Assumption 12.2` and `Assumption 7.3`, $𝑽 _ {\beta} \gt 0$ (`Theorem 12.2`) and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$, so $𝑽 _ {\theta} = 𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$ (`Theorem A.4`). Under $ℍ _ {0} : r(\beta) = \theta _ {0}$, `Theorem 12.5` gives $Z _ {n} := \sqrt{n}(\widehat{\theta} _ {2\mathrm{sls}} - \theta _ {0}) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑽 _ {\theta})$ and $\widehat{𝑽} _ {\theta} \xrightarrow{p} 𝑽 _ {\theta}$. Since $\mathrm{GL} _ {q}(ℝ)$ is open and $(z, V) \mapsto z^{\prime}V^{-1}z$ is continuous on $ℝ^{q} \times \mathrm{GL} _ {q}(ℝ)$, $ℙ(\det\widehat{𝑽} _ {\theta} \gt 0) \to 1$ and the joint convergence $(Z _ {n}, \widehat{𝑽} _ {\theta}) \xrightarrow{d} (Z, 𝑽 _ {\theta})$ (`hansen_2022_probabilitystatistics :: Theorem 8.7`) with the Continuous Mapping Theorem (`Theorem 6.7`) yields $W = Z _ {n}^{\prime}\widehat{𝑽} _ {\theta}^{-1}Z _ {n} \xrightarrow{d} Z^{\prime}𝑽 _ {\theta}^{-1}Z$. Writing $𝑽 _ {\theta}^{-1/2}Z \sim \mathrm{N}(0, 𝑰 _ {q})$ (`Definition (A.13 matrix square root)`), `Theorem 5.3` (`hansen_2022_probabilitystatistics :: Theorem 5.19`) gives $Z^{\prime}𝑽 _ {\theta}^{-1}Z = \Vert 𝑽 _ {\theta}^{-1/2}Z\Vert^{2} \sim \chi _ {q}^{2}$. Finally, for any $\alpha \in (0, 1)$, $q \ge 1$ ensures that the $\chi _ {q}^{2}$ distribution function $G _ {q}$ is continuous everywhere on $ℝ$ (having a Lebesgue density on $(0, \infty)$ and $G _ {q}(0) = 0$), so at $c = G _ {q}^{-1}(1 - \alpha) \gt 0$ the Portmanteau / CDF characterization of convergence in distribution (`Definition 6.2`; `hansen_2022_probabilitystatistics :: Definition 8.1`) implies $ℙ(W \le c \mid ℍ _ {0}) \to G _ {q}(c) = 1 - \alpha$, hence $ℙ(W \gt c \mid ℍ _ {0}) \to \alpha$. Counterexample if $\mathop{\mathrm{rank}}\nolimits(𝑹) \lt q$: if $q = 2$ and $r(\beta) = (\beta _ {1}, 2\beta _ {1})^{\prime}$, $\widehat{𝑽} _ {\theta}$ is identically singular of rank ${\le 1}$ in every sample, so $W$ is undefined.

**Note.** The one-sentence deduction from Theorem 12.5 immediately precedes the theorem box. Section 12.21 Hypothesis Tests. Source passage: Ch_12/Ch_12.md, lines 1327-1327; proof lines 1325-1325; manuscript p. 359.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L5796-L5841)

---

### Theorem 12.7

**Depends on:** Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.12 two-stage least squares estimator)

**Regime.** exact finite-sample joint normality of (Y, X, Z)

**Delivers.** necessary and sufficient condition r < ell_2 - k_2 + 1 for finiteness of E&#124;&#124;beta_hat_2sls,2&#124;&#124;^r

**Statement.**
**Theorem 12.7** If $(Y, X, Z)$ are jointly normal, then for any $r, 𝔼\left\Vert\widehat{\beta} _ {2 \mathrm{sls}, 2}\right\Vert^{r}\lt\infty$ if and only if $r\lt\ell _ {2}-k _ {2}+1$.

**Proof.** Not proved in source. The preceding paragraph attributes this finite-sample moment characterization to Kinal (1980).

**Note (addendum).** Mathematical completion (omitted proof of Theorem 12.7): First, state the exact `Mathlib` hypotheses implicit in Kinal (1980, Theorem 1) (extending Mariano (1972, Theorem 1) and Sawa (1969, Theorem 2)): assume $r \ge 0$ (for $r \le -k _ {2}$, $𝔼\Vert\widehat{\beta} _ {2\mathrm{sls},2}\Vert^{r} = \infty$ because the continuous density of $\widehat{\beta} _ {2\mathrm{sls},2}$ on $ℝ^{k _ {2}}$ is strictly positive at ${0}$!), an i.i.d. sample $(Y _ {1i}, Z _ {1i}, Y _ {2i}, Z _ {2i}) _ {i=1}^{n}$ of size $n \ge k _ {1} + \ell _ {2}$ with $\ell _ {2} \ge k _ {2} \ge 1$, jointly normal (allowing a deterministic intercept ${1}$ as the first coordinate of $Z _ {1}$ while all remaining coordinates of $Z = (Z _ {1}^{\prime}, Z _ {2}^{\prime})^{\prime}$ have positive-definite covariance, so $\mathop{\mathrm{rank}}\nolimits(𝒁) = k _ {1} + \ell _ {2}$ $ℙ$-a.s. by Gupta and Nagar (1999, Theorem 3.2.1)), positive-definite conditional first-stage covariance $\Sigma _ {22} := \mathop{\mathrm{Var}}\nolimits(u _ {2} \mid Z) \gt 0$, and strictly positive conditional structural variance $\sigma _ {e \mid u _ {2}}^{2} := \mathop{\mathrm{Var}}\nolimits(e \mid u _ {2}, Z) = \sigma _ {e}^{2} - \Sigma _ {e2}\Sigma _ {22}^{-1}\Sigma _ {2e} \gt 0$ (counterexample if $\sigma _ {e \mid u _ {2}}^{2} = 0$ is dropped: when $e \equiv 0$ $ℙ$-a.s., $\widehat{\beta} _ {2\mathrm{sls},2} = \beta _ {2}$ $ℙ$-a.s. has $𝔼\Vert\widehat{\beta} _ {2\mathrm{sls},2}\Vert^{r} = \Vert\beta _ {2}\Vert^{r} \lt \infty$ for *all* $r \ge 0$ even when $\ell _ {2} = k _ {2}$!). Complete elementary proof for $r \gt 0$ ($r = 0$ is trivial since $0 \lt \ell _ {2} - k _ {2} + 1$): Step 1 (*Conditional orthogonal Gaussian reduction*): By the FWL representation (12.32), $\widehat{\beta} _ {2\mathrm{sls},2} - \beta _ {2} = (𝒀 _ {2}^{\prime}𝑷 _ {2}𝒀 _ {2})^{-1}𝒀 _ {2}^{\prime}𝑷 _ {2}𝒆$ where $𝑷 _ {2} = \widetilde{𝒁} _ {2}(\widetilde{𝒁} _ {2}^{\prime}\widetilde{𝒁} _ {2})^{-1}\widetilde{𝒁} _ {2}^{\prime}$ has rank $\ell _ {2}$ $ℙ$-a.s. Conditional on $𝒁$, choose a measurable $𝑸 \in ℝ^{n \times \ell _ {2}}$ with $𝑸^{\prime}𝑸 = 𝑰 _ {\ell _ {2}}$ and $𝑸𝑸^{\prime} = 𝑷 _ {2}$, and set $𝑽 _ {2} := 𝑸^{\prime}𝒀 _ {2}\Sigma _ {22}^{-1/2} \in ℝ^{\ell _ {2} \times k _ {2}}$. Under joint normality, decompose $𝒆 = (𝒀 _ {2} - 𝒁 _ {1}\Gamma _ {12} - 𝒁 _ {2}\Gamma _ {22})\delta + \sigma _ {e \mid u _ {2}}\boldsymbol{\varepsilon}$ with $\delta := \Sigma _ {22}^{-1}\Sigma _ {2e}$ and $\boldsymbol{\varepsilon} \sim \mathrm{N}(0, 𝑰 _ {n})$ independent of $(𝒀 _ {2}, 𝒁)$. Setting $\boldsymbol{\eta} := 𝑸^{\prime}\boldsymbol{\varepsilon} \sim \mathrm{N}(0, 𝑰 _ {\ell _ {2}})$ independent of $(𝑽 _ {2}, 𝒁)$ and $𝑴(𝒁) := 𝑸^{\prime}𝒁 _ {2}\Gamma _ {22}\Sigma _ {22}^{-1/2}$, $𝑽 _ {2} \mid 𝒁$ has independent $\mathrm{N}(0, 1)$ entries shifted by $𝑴(𝒁)$, and $\widehat{\boldsymbol{\theta}} := \Sigma _ {22}^{1/2}(\widehat{\beta} _ {2\mathrm{sls},2} - \beta _ {2} - \delta) = (𝑽 _ {2}^{\prime}𝑽 _ {2})^{-1}𝑽 _ {2}^{\prime}(-𝒎(𝒁) + \sigma _ {e \mid u _ {2}}\boldsymbol{\eta})$ where $𝒎(𝒁) := 𝑴(𝒁)\Sigma _ {22}^{1/2}\delta$. Since $\Sigma _ {22}^{1/2} \in \mathrm{GL} _ {k _ {2}}(ℝ)$, `Result (Minkowski's Inequality B.34)` (for $r \ge 1$, and $\vert a + b\vert^{r} \le \vert a\vert^{r} + \vert b\vert^{r}$ for $0 \lt r \lt 1$) implies $𝔼\Vert\widehat{\beta} _ {2\mathrm{sls},2}\Vert^{r} \lt \infty \iff 𝔼\Vert\widehat{\boldsymbol{\theta}}\Vert^{r} \lt \infty$. Step 2 (*Necessity:* $𝔼\Vert\widehat{\boldsymbol{\theta}}\Vert^{r} \lt \infty \implies r \lt \ell _ {2} - k _ {2} + 1$): Partition $𝑽 _ {2} = [𝑽 _ {2,-k _ {2}}, 𝒗 _ {k _ {2}}]$ and let $\widetilde{𝒗} := (𝑰 _ {\ell _ {2}} - 𝑷 _ {𝑽 _ {2,-k _ {2}}})𝒗 _ {k _ {2}}$ with $Q _ {k _ {2}} := \Vert\widetilde{𝒗}\Vert^{2} \gt 0$ a.s. By FWL (`Theorem 3.2`), the $k _ {2}$-th coordinate of $\widehat{\boldsymbol{\theta}}$ equals $\widehat{\theta} _ {k _ {2}} = Q _ {k _ {2}}^{-1/2}(-a + \sigma _ {e \mid u _ {2}}\zeta)$ where $a := (\widetilde{𝒗}/\Vert\widetilde{𝒗}\Vert)^{\prime}𝒎(𝒁)$ and $\zeta := (\widetilde{𝒗}/\Vert\widetilde{𝒗}\Vert)^{\prime}\boldsymbol{\eta} \mid (𝑽 _ {2}, 𝒁) \sim \mathrm{N}(0, 1)$. On the conditional $\text{probability-}\Phi(-1)$ event $\lbrace\vert\zeta\vert \ge 1, \mathop{\mathrm{sgn}}\nolimits(\zeta) = -\mathop{\mathrm{sgn}}\nolimits(a)\rbrace$ (taking $\mathop{\mathrm{sgn}}\nolimits(0) = 1$), $\vert-a + \sigma _ {e \mid u _ {2}}\zeta\vert = \vert a\vert + \sigma _ {e \mid u _ {2}}\vert\zeta\vert \ge \sigma _ {e \mid u _ {2}}$, so $𝔼[\Vert\widehat{\boldsymbol{\theta}}\Vert^{r} \mid 𝑽 _ {2}, 𝒁] \ge 𝔼[\vert\widehat{\theta} _ {k _ {2}}\vert^{r} \mid 𝑽 _ {2}, 𝒁] \ge \Phi(-1)\sigma _ {e \mid u _ {2}}^{r}Q _ {k _ {2}}^{-r/2}$. Conditional on $(𝑽 _ {2,-k _ {2}}, 𝒁)$, since $𝑰 _ {\ell _ {2}} - 𝑷 _ {𝑽 _ {2,-k _ {2}}}$ is idempotent of rank $d := \ell _ {2} - (k _ {2} - 1) = \ell _ {2} - k _ {2} + 1 \ge 1$ and $𝒗 _ {k _ {2}}$ is independent of $𝑽 _ {2,-k _ {2}}$ given $𝒁$, we have $Q _ {k _ {2}} \mid (𝑽 _ {2,-k _ {2}}, 𝒁) \sim \chi _ {d}^{2}(\lambda _ {k _ {2}})$ with $\lambda _ {k _ {2}} := \Vert(𝑰 _ {\ell _ {2}} - 𝑷 _ {𝑽 _ {2,-k _ {2}}})𝑴 _ {k _ {2}}(𝒁)\Vert^{2} \lt \infty$ (Gupta and Nagar (1999, Theorem 3.5.1)). Using the Poisson($\lambda _ {k _ {2}}/2$) mixture representation of $\chi _ {d}^{2}(\lambda _ {k _ {2}})$ (`hansen_2022_probabilitystatistics :: Definition (3.19 non-central chi-square distribution)`) and keeping the $m = 0$ central $\chi _ {d}^{2}$ term, $𝔼[Q _ {k _ {2}}^{-r/2} \mid 𝑽 _ {2,-k _ {2}}, 𝒁] \ge e^{-\lambda _ {k _ {2}}/2}\int _ {0}^{\infty}\frac{x^{(d - r)/2 - 1}e^{-x/2}}{2^{d/2}\Gamma(d/2)}\thinspace dx = +\infty$ whenever $r \ge d = \ell _ {2} - k _ {2} + 1$; since $e^{-\lambda _ {k _ {2}}/2} \gt 0$ a.s., Tonelli's theorem forces $𝔼\Vert\widehat{\boldsymbol{\theta}}\Vert^{r} = +\infty$. Step 3 (*Sufficiency:* $0 \lt r \lt \ell _ {2} - k _ {2} + 1 \implies 𝔼\Vert\widehat{\boldsymbol{\theta}}\Vert^{r} \lt \infty$): Let $s _ {\min}(𝑽 _ {2}) \gt 0$ be the smallest singular value of $𝑽 _ {2}$, so $\Vert(𝑽 _ {2}^{\prime}𝑽 _ {2})^{-1}𝑽 _ {2}^{\prime}\Vert _ {2} = s _ {\min}(𝑽 _ {2})^{-1}$. By the Rayleigh-quotient / trace inequality (Horn and Johnson (2012, Theorem 4.2.2)) and partitioned matrix inversion (`Result (A.6 partitioned matrix inverse)`), $s _ {\min}(𝑽 _ {2})^{-2} = \lambda _ {\max}((𝑽 _ {2}^{\prime}𝑽 _ {2})^{-1}) \le \mathop{\mathrm{tr}}\nolimits((𝑽 _ {2}^{\prime}𝑽 _ {2})^{-1}) = \sum _ {j=1}^{k _ {2}}[(𝑽 _ {2}^{\prime}𝑽 _ {2})^{-1}] _ {jj} = \sum _ {j=1}^{k _ {2}}Q _ {j}^{-1}$, where $Q _ {j} := 𝒗 _ {j}^{\prime}(𝑰 _ {\ell _ {2}} - 𝑷 _ {𝑽 _ {2,-j}})𝒗 _ {j} \mid (𝑽 _ {2,-j}, 𝒁) \sim \chi _ {d}^{2}(\lambda _ {j})$ with $d = \ell _ {2} - k _ {2} + 1$. For $0 \lt r \lt d$, $a := (d - r)/2 \gt 0 \lt d/2 =: b$ implies $\frac{\Gamma(a + m)}{\Gamma(b + m)} = \frac{\Gamma(a)}{\Gamma(b)}\prod _ {s=0}^{m-1}\frac{a + s}{b + s} \le \frac{\Gamma(a)}{\Gamma(b)}$ for every $m \ge 0$, so summing the Poisson($\lambda _ {j}/2$) weights yields the *uniform* bound $𝔼[Q _ {j}^{-r/2} \mid 𝒁] \le 2^{-r/2}\frac{\Gamma((d - r)/2)}{\Gamma(d/2)} \lt \infty$ independent of $𝒁$! Hence $𝔼[s _ {\min}(𝑽 _ {2})^{-r} \mid 𝒁] \le k _ {2}^{r/2}\sum _ {j=1}^{k _ {2}}𝔼[Q _ {j}^{-r/2} \mid 𝒁] \le K _ {r} \lt \infty$, and with $C _ {r} := \max(1, 2^{r-1})$ we obtain $𝔼[\Vert\widehat{\boldsymbol{\theta}}\Vert^{r} \mid 𝒁] \le C _ {r}𝔼[s _ {\min}(𝑽 _ {2})^{-r} \mid 𝒁]\big(\Vert 𝒎(𝒁)\Vert^{r} + \sigma _ {e \mid u _ {2}}^{r}𝔼\Vert\boldsymbol{\eta}\Vert^{r}\big) \le C _ {r}K _ {r}\big(\Vert\Gamma _ {22}\delta\Vert _ {2}^{r}\Vert 𝒁 _ {2}\Vert _ {F}^{r} + \sigma _ {e \mid u _ {2}}^{r}𝔼\Vert\boldsymbol{\eta}\Vert^{r}\big)$, whose unconditional expectation is finite because Gaussian $𝒁 _ {2}$ and $\boldsymbol{\eta}$ possess finite moments of all orders $r \gt 0$! In particular, just-identified IV ($\ell _ {2} = k _ {2}$) has *no finite mean* ($r = 1 \not\lt 1$), and $\ell _ {2} - k _ {2} = 1$ has a finite mean ($r = 1 \lt 2$) but *infinite variance* ($r = 2 \not\lt 2$).

**Note.** Here $\widehat{\beta} _ {2\mathrm{sls},2}$ denotes the 2SLS subvector on the $k _ 2$ endogenous regressors and $\ell _ 2$ is the number of excluded instruments, so $\ell _ 2 - k _ 2$ is the degree of overidentification. Section 12.22 Finite Sample Theory. Source passage: Ch_12/Ch_12.md, lines 1343-1343; manuscript p. 359.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Kinal, Terrence W. (1980): “The existence of moments of k-class estimators,” *Econometrica*, 48, 241-249. · [DOI 10.2307/1912027](https://doi.org/10.2307/1912027) (5) Mariano, Roberto S. (1972): “The existence of moments of the ordinary least squares and two-stage least squares estimators,” *Econometrica*, 40, 643-652. · [DOI 10.2307/1912959](https://doi.org/10.2307/1912959) (6) Sawa, Takamitsu (1969): “The exact sampling distribution of ordinary least squares and two-stage least squares estimators,” *Journal of the American Statistical Association*, 64, 923-937. · [DOI 10.1080/01621459.1969.10501024](https://doi.org/10.1080/01621459.1969.10501024)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L9423-L9598)

---

### Definition (12.22 Fuller modified LIML estimator)

**Depends on:** Definition (12.13 limited information maximum likelihood estimator), Definition (12.13 k-class estimator and IV representation of LIML)

**Statement.**
The LIML estimator has a more severe moment problem as it has no finite integer moments (Mariano, 1982) regardless of the number of over-identifying restrictions. Due to this lack of moments Fuller (1977) proposed the following modification of LIML. His estimator is

$$
    \begin{aligned}
    \widehat{\beta} _ {\text {Fuller }} & =\left(𝑿^{\prime}\left(𝑰 _ {n}-K 𝑴 _ {𝒁}\right) 𝑿\right)^{-1}\left(𝑿^{\prime}\left(𝑰 _ {n}-K 𝑴 _ {𝒁}\right) 𝒀 _ {1}\right) \cr
    K & =\widehat{\kappa}-\frac{C}{n-k}
    \end{aligned}
$$

for some $C \geq 1$. Fuller showed that his estimator has all moments finite under suitable conditions.

**Note (addendum).** Mathematical completion: An elementary Loewner-order bound explains why LIML has *no* finite positive integer moments for any degree of overidentification (Mariano (1982, Section 3); Phillips (1984, Theorem 3.1)) whereas Fuller's (1977) modification $K = \widehat{\kappa} - \alpha _ {n}$ with $\alpha _ {n} := C/(n - k) \gt 0$ ($C \gt 0$, $n \gt \max(k, \ell + k _ {2} - 1)$; note Fuller (1977, Theorem 1) uses degrees of freedom $n - \ell$, which is asymptotically identical for fixed $\ell$ and preferable when $\ell/n \to \alpha \in (0, 1){}$) restores finite moments: From the definition of $\widehat{\kappa}$ in (12.36), $\overrightarrow{𝒀}^{\prime}(𝑴 _ {1} - \widehat{\kappa}𝑴 _ {𝒁})\overrightarrow{𝒀} \ge 0$ for *every* sample realization, so its trailing $k _ {2} \times k _ {2}$ principal block satisfies $𝒀 _ {2}^{\prime}(𝑴 _ {1} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {2} \ge 0$ (`Theorem A.4`), which hits singularity whenever $\widehat{\gamma} _ {1} = 0$ (producing heavy Cauchy-like tails of $\widehat{\beta} _ {\mathrm{liml}}$). Subtracting $\alpha _ {n} \gt 0$ shifts the Schur complement of $𝒁 _ {1}^{\prime}𝒁 _ {1} \gt 0$ in $𝑿^{\prime}(𝑰 _ {n} - K𝑴 _ {𝒁})𝑿$ to $𝑺 _ {\mathrm{Fuller}} := 𝒀 _ {2}^{\prime}(𝑴 _ {1} - K𝑴 _ {𝒁})𝒀 _ {2} = 𝒀 _ {2}^{\prime}(𝑴 _ {1} - \widehat{\kappa}𝑴 _ {𝒁})𝒀 _ {2} + \alpha _ {n}𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2} \ge \alpha _ {n}𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2}$! By Loewner inversion (Horn and Johnson (2012, Corollary 7.7.4)), $\Vert 𝑺 _ {\mathrm{Fuller}}^{-1}\Vert _ {2} \le \alpha _ {n}^{-1}\Vert(𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2})^{-1}\Vert _ {2}$. Under joint normality (where $𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2} \mid 𝒁 \sim W _ {k _ {2}}(n - \ell, \Sigma _ {22})$ by Gupta and Nagar (1999, Theorem 3.2.5)), the exact same $\text{trace/noncentral-}\chi^{2}$ argument as in `Theorem 12.7` shows $\Vert(𝒀 _ {2}^{\prime}𝑴 _ {𝒁}𝒀 _ {2})^{-1}\Vert _ {2}^{r/2}$ has finite expectation for all $0 \lt r \lt n - \ell - k _ {2} + 1$ (growing linearly with $n$!), and under bounded sub-Gaussian/sub-exponential error assumptions Fuller (1977, Theorem 1) proves finite moments with $C = 1$ eliminating $O(n^{-1})$ bias and $C = 4$ minimizing second-order $O(n^{-2})$ mean squared error.

**Note.** Defines Fuller's (1977) k-class modification with $K = \widehat{\kappa} - C/(n - k)$ for $C \geq 1$, which restores finite moments. Section 12.22 Finite Sample Theory. Source passage: Ch_12/Ch_12.md, lines 1347-1356; manuscript p. 360.

**Note (references).** (1) Fuller, Wayne A. (1977): “Some properties of a modification of the limited information estimator,” *Econometrica*, 45, 939-953. · [DOI 10.2307/1912683](https://doi.org/10.2307/1912683) (2) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5 (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Mariano, Robert S. (1982): “Analytical small-sample distribution theory in econometrics: the simultaneous equations case,” *International Economic Review*, 23, 503-534. · [DOI 10.2307/2526371](https://doi.org/10.2307/2526371) (5) Phillips, Peter C. B. (1984): “The exact distribution of LIML: I,” *International Economic Review*, 25, 249-261. · [DOI 10.2307/2648878](https://doi.org/10.2307/2648878)

---

### Procedure (12.23 pairs bootstrap for 2SLS)

**Depends on:** Definition (12.12 two-stage least squares estimator)

**Statement.**
The standard bootstrap algorithm for IV, 2SLS, and GMM generates bootstrap samples by sampling the triplets ( $Y _ {1 i}^{\ast}, X _ {i}^{\ast}, Z _ {i}^{\ast}$ ) independently and with replacement from the original sample $\left\lbrace\left(Y _ {1 i}, X _ {i}, Z _ {i}\right): i=\right.$ $1, \ldots, n\rbrace$. Sampling $n$ such observations and stacking into observation matrices $\left(𝒀 _ {1}^{\ast}, 𝑿^{\ast}, 𝒁^{\ast}\right)$, the bootstrap 2SLS estimator is

$$
    \widehat{\beta} _ {2 \mathrm{sls}}^{\ast}=\left(𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} 𝒁^{\ast \prime} 𝑿^{\ast}\right)^{-1} 𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} 𝒁^{\ast \prime} 𝒀 _ {1}^{\ast} .
$$

This is repeated $B$ times to create a sample of $B$ bootstrap draws. Given these draws bootstrap statistics can be calculated. This includes the bootstrap estimate of variance, standard errors, and confidence intervals, including percentile, BC percentile, $\mathrm{BC} _ {a}$ and percentile-t.

**Note (addendum).** Mathematical completion: Two formal points govern Lean 4 implementation of the pairs bootstrap: (1) *Singular bootstrap resamples*: Even when the original sample satisfies $𝒁^{\prime}𝒁 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, a discrete with-replacement resample $(𝒀 _ {1}^{\ast}, 𝑿^{\ast}, 𝒁^{\ast})$ has strictly positive conditional probability $ℙ^{\ast}(\det(𝒁^{\ast\prime}𝒁^{\ast}) = 0 \text{ or } \mathop{\mathrm{rank}}\nolimits(𝒁^{\ast\prime}𝑿^{\ast}) \lt k) \ge n^{-(n-1)} \gt 0$ (e.g., drawing observation ${1}$ all $n$ times when $k \ge 2$). Formally, one defines $\widehat{\beta} _ {2\mathrm{sls}}^{\ast}$ via Moore–Penrose pseudoinverses (`Definition (A.6 Moore-Penrose generalized inverse)`) or sets a measurable fallback on singular draws; because $ℙ^{\ast}(\text{singular}) \xrightarrow{p} 0$ under `Assumption 12.1` (by the bootstrap WLLN in `Theorem 12.8`), asymptotic conditional distributions (`Theorem 12.8`) and bootstrap quantiles are unaffected, whereas exact conditional bootstrap moments $𝔼^{\ast}\Vert\widehat{\beta} _ {2\mathrm{sls}}^{\ast}\Vert^{2}$ are ill-posed (`Result (12.24 failure of bootstrap 2SLS standard errors under fewer than two overidentifying restrictions)`). (2) *First-order validity versus second-order Edgeworth refinement*: In overidentified models ($\ell \gt k$), uncentered $\text{percentile-}t$ intervals based on $T^{\ast}$ in `Procedure (12.23 pairs bootstrap for 2SLS)` are first-order asymptotically valid (`Theorem 12.8`, Hahn (1996, Theorem 1)) but *fail* to achieve $O(n^{-1})$ Edgeworth coverage refinements because $𝔼^{\ast}[Z _ {i}^{\ast}e _ {i}^{\ast}] = n^{-1}𝒁^{\prime}\widehat{𝒆} = O _ {p}(n^{-1/2}) \neq 0$, requiring the Hall and Horowitz (1996, Theorem 2) recentering in `Definition (12.23 Hall-Horowitz recentered bootstrap 2SLS estimator)`.

**Note.** Describes i.i.d. resampling with replacement of triplets $(Y _ {1i}^\ast, X _ i^\ast, Z _ i^\ast)$ to form $B$ bootstrap 2SLS draws $\widehat{\beta} _ {2\mathrm{sls}}^\ast$. Section 12.23 Bootstrap for 2SLS. Source passage: Ch_12/Ch_12.md, lines 1362-1368; manuscript p. 360.

**Note (references).** (1) Hahn, Jinyong (1996): “A note on bootstrapping generalized method of moments estimators,” *Econometric Theory*, 12, 187-197. · [DOI 10.1017/s0266466600006496](https://doi.org/10.1017/s0266466600006496) (2) Hall, Peter and Joel L. Horowitz (1996): “Bootstrap critical values for tests based on generalized-method-of-moments estimation,” *Econometrica*, 64, 891-916. · [DOI 10.2307/2171849](https://doi.org/10.2307/2171849)

---

### Theorem 12.8

**Depends on:** Assumption 12.2, Theorem 12.2, Procedure (12.23 pairs bootstrap for 2SLS), Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators)

**Regime.** i.i.d. sample with pairs bootstrap resampling; inherited: Assumption 12.2

**Delivers.** conditional bootstrap convergence in distribution sqrt(n)(beta_hat*\_2sls - beta_hat_2sls) ->\_d* N(0, V_beta) and studentized T* ->\_d* N(0, 1)

**Statement.**
**Theorem 12.8** Under Assumption 12.2, as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\beta} _ {2 \mathrm{sls}}^{\ast}-\widehat{\beta} _ {2 \mathrm{sls}}\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\beta}\right)
$$

where $𝑽 _ {\beta}$ is the 2SLS asymptotic variance from Theorem 12.2. Furthermore,

$$
    T^{\ast}=\frac{\sqrt{n}\left(\widehat{\beta} _ {2 \mathrm{sls}}^{\ast}-\widehat{\beta} _ {2 \mathrm{sls}}\right)}{s\left(\widehat{\beta} _ {2 \mathrm{sls}}^{\ast}\right)} \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}(0,1) .
$$

**Proof.**
We now show that the bootstrap estimator has the same asymptotic distribution as the sample estimator. For overidentified cases this demonstration requires a bit of extra care. This was first shown by Hahn (1996).

The sample observations satisfy the model $Y _ {1}=X^{\prime} \beta+e$ with $𝔼[Z e]=0$. The true value of $\beta$ in the population can be written as

$$
    \beta=\left(𝔼\left[X Z^{\prime}\right] 𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z X^{\prime}\right]\right)^{-1} 𝔼\left[X Z^{\prime}\right] 𝔼\left[Z Z^{\prime}\right]^{-1} 𝔼\left[Z Y _ {1}\right] .
$$

The true value in the bootstrap universe is obtained by replacing the population moments by the sample moments, which equals the 2SLS estimator

$$
    \begin{aligned}
    & \left(𝔼^{\ast}\left[X^{\ast} Z^{\ast \prime}\right] 𝔼^{\ast}\left[Z^{\ast} Z^{\ast \prime}\right]^{-1} 𝔼^{\ast}\left[Z^{\ast} X^{\ast \prime}\right]\right)^{-1} 𝔼^{\ast}\left[X^{\ast} Z^{\ast \prime}\right] 𝔼^{\ast}\left[Z^{\ast} Z^{\ast \prime}\right]^{-1} 𝔼^{\ast}\left[Z^{\ast} Y _ {1}^{\ast}\right] \cr
    & =\left(\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right)\left(\frac{1}{n} 𝒁^{\prime} 𝒁\right)^{-1}\left[\frac{1}{n} 𝒁^{\prime} 𝒀 _ {1}\right] \cr
    & =\widehat{\beta} _ {2 \text { sls }} .
    \end{aligned}
$$

The bootstrap observations thus satisfy the equation $Y _ {1 i}^{\ast}=X _ {i}^{\ast \prime} \widehat{\beta} _ {2 \mathrm{sls}}+e _ {i}^{\ast}$. In matrix notation for the sample this is

$$
    𝒀 _ {1}^{\ast}=𝑿^{\ast \prime} \widehat{\beta} _ {2 \mathrm{sls}}+𝒆^{\ast} . \qquad (12.43)
$$

Given a bootstrap triple $\left(Y _ {1 i}^{\ast}, X _ {i}^{\ast}, Z _ {i}^{\ast}\right)=\left(Y _ {1 j}, X _ {j}, Z _ {j}\right)$ for some observation $j$ the true bootstrap error is

$$
    e _ {i}^{\ast}=Y _ {1 j}-X _ {j}^{\prime} \widehat{\beta} _ {2 \mathrm{sls}}=\widehat{e} _ {j} .
$$

It follows that

$$
    𝔼^{\ast}\left[Z^{\ast} e^{\ast}\right]=n^{-1} 𝒁^{\prime} \widehat{𝒆} . \qquad (12.44)
$$

This is generally not equal to zero in the over-identified case.

This an an important complication. In over-identified models the true observations satisfy the population condition $𝔼[Z e]=0$ but in the bootstrap sample $𝔼^{\ast}\left[Z^{\ast} e^{\ast}\right] \neq 0$. This means that to apply the central limit theorem to the bootstrap estimator we first have to recenter the moment condition. That is, (12.44) and the bootstrap CLT imply

$$
    \frac{1}{\sqrt{n}}\left(𝒁^{\ast \prime} 𝒆^{\ast}-𝒁^{\prime} \widehat{𝒆}\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(Z _ {i}^{\ast} \mkern0mu e _ {i}^{\ast}-𝔼^{\ast}\left[Z^{\ast} e^{\ast}\right]\right) \underset{d^{\ast}}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega) \qquad (12.45)
$$

where

$$
    \Omega=𝔼\left[Z Z^{\prime} e^{2}\right] .
$$

Using (12.43) we can normalize the bootstrap estimator as

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\boldsymbol{\beta}} _ {2 \mathrm{sls}}^{\ast}-\widehat{\boldsymbol{\beta}} _ {2 \mathrm{sls}}\right) & =\sqrt{n}\left(𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} 𝒁^{\ast \prime} 𝑿^{\ast}\right)^{-1} 𝑿^{\ast \prime} 𝒁^{\ast}\left(𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} 𝒁^{\ast \prime} 𝒆^{\ast} \cr
    & =\left(\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\right)\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(\frac{1}{n} 𝒁^{\ast \prime} 𝑿^{\ast}\right)\right)^{-1} \cr
    & \times\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\right)\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1} \frac{1}{\sqrt{n}}\left(𝒁^{\ast \prime} 𝒆^{\ast}-𝒁^{\prime} \widehat{𝒆}\right)  \qquad (12.46)\cr
    & +\left(\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\right)\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(\frac{1}{n} 𝒁^{\ast \prime} 𝑿^{\ast}\right)\right)^{-1}
    \end{aligned}
$$

$$
    \begin{aligned}
    & \times\left(\frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}\right)\left(\frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}\right)^{-1}\left(\frac{1}{\sqrt{n}} 𝒁^{\prime} \widehat{𝒆}\right) \qquad (12.47)
    \end{aligned}
$$

Using the bootstrap WLLN,

$$
    \begin{aligned}
    & \frac{1}{n} 𝑿^{\ast \prime} 𝒁^{\ast}=\frac{1}{n} 𝑿^{\prime} 𝒁+o _ {p}(1) \cr
    & \frac{1}{n} 𝒁^{\ast \prime} 𝒁^{\ast}=\frac{1}{n} 𝒁^{\prime} 𝒁+o _ {p}(1) .
    \end{aligned}
$$

This implies (12.47) is equal to

$$
    \sqrt{n}\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}+o _ {p}(1)=0+o _ {p}(1) .
$$

The equality holds because the 2SLS first-order condition implies $𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} \widehat{𝒆}=0$. Also, combined with (12.45) we see that (12.46) converges in bootstrap distribution to

$$
    \left(𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} 𝑸 _ {Z X}\right)^{-1} 𝑸 _ {X Z} 𝑸 _ {Z Z}^{-1} \mathrm{\nobreakspace N}(0, \Omega)=\mathrm{N}\left(0, 𝑽 _ {\beta}\right)
$$

where $𝑽 _ {\beta}$ is the 2SLS asymptotic variance from Theorem 12.2. This is the asymptotic distribution of $\sqrt{n}\left(\widehat{\beta} _ {2 \text { sls }}^{\ast}-\widehat{\beta} _ {2 \text { sls }}\right)$.

By standard calculations we can also show that bootstrap t-ratios are asymptotically normal.

**Note (printed slip).** In the proof, equation (12.43) prints $𝒀 _ 1^\ast = 𝑿^{\ast\prime}\widehat{\beta} _ {2\mathrm{sls}} + 𝒆^\ast$ with an extraneous transpose prime on the $n \times k$ matrix $𝑿^\ast$; read $𝒀 _ 1^\ast = 𝑿^\ast\widehat{\beta} _ {2\mathrm{sls}} + 𝒆^\ast$.

**Note (addendum).** Mathematical completion: In the theorem statement, for vector $\beta \in ℝ^{k}$, read the studentized bootstrap $t$-ratio coordinatewise as $T _ {j}^{\ast} = (\widehat{\beta} _ {2\mathrm{sls},j}^{\ast} - \widehat{\beta} _ {2\mathrm{sls},j})/s(\widehat{\beta} _ {2\mathrm{sls},j}^{\ast}) = \sqrt{n}(\widehat{\beta} _ {2\mathrm{sls},j}^{\ast} - \widehat{\beta} _ {2\mathrm{sls},j})/([\widehat{𝑽} _ {\beta}^{\ast}] _ {jj})^{1/2}$ for each $j = 1, \dots, k$ (noting $s(\widehat{\beta} _ {2\mathrm{sls},j}) := (n^{-1}[\widehat{𝑽} _ {\beta}] _ {jj})^{1/2}$ in `Definition (12.18 homoskedastic and heteroskedasticity-robust 2SLS covariance matrix estimators)` already contains $n^{-1/2}$, so writing $\sqrt{n}$ in the numerator of $T^{\ast}$ means $s(\widehat{\beta} _ {2\mathrm{sls},j}^{\ast})$ there denotes $([\widehat{𝑽} _ {\beta}^{\ast}] _ {jj})^{1/2}$!). Formally, $\xrightarrow{d^{\ast}}$ denotes conditional weak convergence in $ℙ$-probability (cf. van der Vaart (1998, Theorem 23.4)), i.e., $\sup _ {t \in ℝ^{k}}\vert ℙ^{\ast}(\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}}^{\ast} - \widehat{\beta} _ {2\mathrm{sls}}) \le t) - \Phi _ {𝑽 _ {\beta}}(t)\vert \xrightarrow{p} 0$, and $o _ {p}(1)$ in the bootstrap WLLN displays denotes $o _ {p^{\ast}}(1)$ in $ℙ$-probability ($ℙ^{\ast}(\Vert\cdot\Vert \gt \varepsilon) \xrightarrow{p} 0$ for all ${\varepsilon \gt 0}$). Complete proof of the three steps skipped in the text (Hahn (1996, Theorem 1)): (1) *Bootstrap WLLN in* $ℙ$*-probability*: Conditional on the sample $ℱ _ {n}$, the resampled rows are i.i.d. uniform over $\lbrace1, \dots, n\rbrace$, so $𝔼^{\ast}[\Vert n^{-1}𝒁^{\ast\prime}𝒁^{\ast} - \widehat{𝑸} _ {ZZ}\Vert _ {F}^{2}] = n^{-2}\sum _ {j=1}^{n}\Vert Z _ {j}Z _ {j}^{\prime} - \widehat{𝑸} _ {ZZ}\Vert _ {F}^{2} \le n^{-1}(n^{-1}\sum _ {j=1}^{n}\Vert Z _ {j}\Vert^{4}) = O _ {p}(n^{-1}) \xrightarrow{p} 0$ under `Assumption 12.2` (`Theorem 6.1`), and similarly $𝔼^{\ast}[\Vert n^{-1}𝑿^{\ast\prime}𝒁^{\ast} - \widehat{𝑸} _ {XZ}\Vert _ {F}^{2}] \le n^{-1}(n^{-1}\sum _ {j=1}^{n}\Vert X _ {j}\Vert^{2}\Vert Z _ {j}\Vert^{2}) = O _ {p}(n^{-1}) \xrightarrow{p} 0$; Markov's inequality (`Result (Markov's Inequality (standard form) B.36)`) yields $n^{-1}𝒁^{\ast\prime}𝒁^{\ast} = \widehat{𝑸} _ {ZZ} + o _ {p^{\ast}}(1) = 𝑸 _ {ZZ} + o _ {p^{\ast}}(1)$ and $n^{-1}𝑿^{\ast\prime}𝒁^{\ast} = \widehat{𝑸} _ {XZ} + o _ {p^{\ast}}(1) = 𝑸 _ {XZ} + o _ {p^{\ast}}(1)$. (2) *Conditional Lindeberg–Feller CLT for (12.45)*: Set $\xi _ {ni}^{\ast} := Z _ {i}^{\ast}e _ {i}^{\ast} - \bar{m} _ {n}$ where $\bar{m} _ {n} := n^{-1}𝒁^{\prime}\widehat{𝒆} = 𝔼^{\ast}[Z _ {i}^{\ast}e _ {i}^{\ast}] = n^{-1}𝒁^{\prime}𝒆 - \widehat{𝑸} _ {ZX}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) = O _ {p}(n^{-1/2}) = o _ {p}(1)$. Then $\mathop{\mathrm{Var}}\nolimits^{\ast}(\xi _ {ni}^{\ast}) = \widehat{\Omega} - \bar{m} _ {n}\bar{m} _ {n}^{\prime} \xrightarrow{p} \Omega$ by `Theorem 12.3`. For the Lindeberg condition (`hansen_2022_probabilitystatistics :: Theorem 9.3`, applied conditionally on the sample), fix ${\varepsilon \gt 0}$: using $\Vert Z _ {j}\widehat{e} _ {j}\Vert \le \Vert Z _ {j}e _ {j}\Vert + \Vert Z _ {j}\Vert\Vert X _ {j}\Vert\Vert\widehat{\beta} _ {2\mathrm{sls}} - \beta\Vert$, we bound $ℙ(\max _ {1 \le j \le n}\Vert Z _ {j}\Vert\Vert X _ {j}\Vert \gt \eta n^{1/2}) \le \sum _ {j=1}^{n}ℙ(\Vert Z _ {j}\Vert^{2}\Vert X _ {j}\Vert^{2} \gt \eta^{2}n) = nℙ(\Vert Z _ {1}\Vert^{2}\Vert X _ {1}\Vert^{2} \gt \eta^{2}n) \le \eta^{-2}𝔼[\Vert Z _ {1}\Vert^{2}\Vert X _ {1}\Vert^{2}\mathbb{1}\lbrace\Vert Z _ {1}\Vert^{2}\Vert X _ {1}\Vert^{2} \gt \eta^{2}n\rbrace] \to 0$ for every ${\eta \gt 0}$ because $𝔼[\Vert Z _ {1}\Vert^{2}\Vert X _ {1}\Vert^{2}] \le (𝔼\Vert Z _ {1}\Vert^{4})^{1/2}(𝔼\Vert X _ {1}\Vert^{4})^{1/2} \lt \infty$! Since $\Vert\widehat{\beta} _ {2\mathrm{sls}} - \beta\Vert = O _ {p}(n^{-1/2})$ and $\Vert\bar{m} _ {n}\Vert = o _ {p}(1)$, $\max _ {1 \le j \le n}\Vert Z _ {j}\widehat{e} _ {j} - Z _ {j}e _ {j} - \bar{m} _ {n}\Vert/\sqrt{n} \xrightarrow{p} 0$, reducing $𝔼^{\ast}[\Vert\xi _ {n1}^{\ast}\Vert^{2}\mathbb{1}\lbrace\Vert\xi _ {n1}^{\ast}\Vert \gt \varepsilon\sqrt{n}\rbrace]$ to $O _ {p}(1)\cdot n^{-1}\sum _ {j=1}^{n}\Vert Z _ {j}e _ {j}\Vert^{2}\mathbb{1}\lbrace\Vert Z _ {j}e _ {j}\Vert \gt (\varepsilon/3)\sqrt{n}\rbrace + o _ {p}(1) \xrightarrow{p} 0$ by dominated convergence and Khinchin's WLLN since $𝔼\Vert Z _ {1}e _ {1}\Vert^{2} \lt \infty$! (3) *Cancellation of (12.47) and studentization*: Writing $\widehat{𝑮} _ {n}^{\ast} := (n^{-1}𝑿^{\ast\prime}𝑷 _ {𝒁^{\ast}}𝑿^{\ast})^{-1}(n^{-1}𝑿^{\ast\prime}𝒁^{\ast})(n^{-1}𝒁^{\ast\prime}𝒁^{\ast})^{-1}$ and $\widehat{𝑮} _ {n} := (n^{-1}𝑿^{\prime}𝑷 _ {𝒁}𝑿)^{-1}(n^{-1}𝑿^{\prime}𝒁)(n^{-1}𝒁^{\prime}𝒁)^{-1}$, notice $n^{-1/2}𝒁^{\prime}\widehat{𝒆} = O _ {p}(1)$, so (12.47) equals $\widehat{𝑮} _ {n}(n^{-1/2}𝒁^{\prime}\widehat{𝒆}) + (\widehat{𝑮} _ {n}^{\ast} - \widehat{𝑮} _ {n})(n^{-1/2}𝒁^{\prime}\widehat{𝒆}) = 0 + o _ {p^{\ast}}(1)\cdot O _ {p}(1) = o _ {p^{\ast}}(1)$ because $𝑿^{\prime}𝑷 _ {𝒁}\widehat{𝒆} = 0$ identically! Finally, expanding $\widehat{e} _ {i}^{\ast} = e _ {i}^{\ast} - X _ {i}^{\ast\prime}(\widehat{\beta} _ {2\mathrm{sls}}^{\ast} - \widehat{\beta} _ {2\mathrm{sls}})$ exactly as in `Theorem 12.3` gives $\widehat{\Omega}^{\ast} = n^{-1}\sum _ {i=1}^{n}Z _ {i}^{\ast}Z _ {i}^{\ast\prime}e _ {i}^{\ast2} + o _ {p^{\ast}}(1) = \widehat{\Omega} + o _ {p^{\ast}}(1) \xrightarrow{p^{\ast}} \Omega$, so $\widehat{𝑽} _ {\beta}^{\ast} \xrightarrow{p^{\ast}} 𝑽 _ {\beta} \gt 0$ and $T _ {j}^{\ast} \xrightarrow{d^{\ast}} \mathrm{N}(0, 1)$ by conditional Slutsky.

**Note.** The Hahn (1996) derivation recentering the overidentified bootstrap moment condition and expanding $\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}}^\ast - \widehat{\beta} _ {2\mathrm{sls}})$ precedes the theorem box in Section 12.23. Section 12.23 Bootstrap for 2SLS. Source passage: Ch_12/Ch_12.md, lines 1462-1472; proof lines 1370-1460; manuscript p. 362.

**Note (references).** (1) Hahn, Jinyong (1996): “A note on bootstrapping generalized method of moments estimators,” *Econometric Theory*, 12, 187-197. · [DOI 10.1017/s0266466600006496](https://doi.org/10.1017/s0266466600006496) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/TwoSLSAndAsymptotics.lean#L13262-L13329)

---

[Previous part](part_05.md) · [Next part](part_07.md)
