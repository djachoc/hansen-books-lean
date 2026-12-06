[Econometrics: records](../README.md) / [`ch13`](../ch13.md) / part 5 of 6

### Theorem 13.14

**Depends on:** Definition (13.21 GMM overidentification statistic), Exercise 13.13, Assumption 12.2

**Regime.** i.i.d. overidentified linear IV observations (l > k) under Assumption 12.2 and null hypothesis H_0: E[Ze] = 0, evaluated with an efficient weight matrix estimator, inherited: Assumption 12.2

**Delivers.** Asymptotic chi-square distribution with l - k degrees of freedom and asymptotic size alpha for the Hansen J overidentification test.

**Statement.**
**Theorem 13.14** Under Assumption 12.2 then as $n \rightarrow \infty, J=J\left(\widehat{\beta} _ {\mathrm{gmm}}\right) \underset{d}{\longrightarrow} \chi _ {\ell-k}^{2}$. For $c$ satisfying $\alpha=1-G _ {\ell-k}(c), ℙ\left[J\gt c \mid ℍ _ {0}\right] \longrightarrow \alpha$ so the test "Reject $ℍ _ {0}$ if $J\gt c$ " has asymptotic size $\alpha$.

**Proof.** Not proved in source. The book says: "The proof of the theorem is left to Exercise 13.13."

**Note (addendum).** Mathematical completion (omitted proof of Hansen's overidentification $J$-test): Assume `Assumption 12.2` (which includes $ℍ _ {0} : 𝔼[Z e] = 0$, $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$, and $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$), strict overidentification $\ell \gt k$ (so $\ell - k \ge 1$ and $G _ {\ell - k}$ is continuous on $ℝ$), an efficient GMM estimator $\widehat{\beta} _ {\mathrm{gmm}}$ computed with $\widehat{𝑾} = \widetilde{\Omega}^{-1} \xrightarrow{p} \Omega^{-1}$, criterion covariance $\widehat{\Omega} \xrightarrow{p} \Omega$ (two-step or iterated, centered or uncentered, by `Theorem 13.7`), and $\alpha \in (0, 1)$. *Proof* (Hansen (1982, Lemma 4.2); Newey and McFadden (1994, Result (the chi-square limit of the overidentification test statistic))): (1) *Orthogonal-projector expansion of* $\sqrt{n}\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})$: On the w.p.a. 1 event $\lbrace\widetilde{\Omega} \gt 0,\thinspace \widehat{\Omega} \gt 0,\thinspace \mathop{\mathrm{rank}}\nolimits(\widehat{𝑸}) = k\rbrace$ ($\widehat{𝑸} = n^{-1}𝒁^{\prime}𝑿$), substituting $\widehat{\beta} _ {\mathrm{gmm}} - \beta = (\widehat{𝑸}^{\prime}\widetilde{\Omega}^{-1}\widehat{𝑸})^{-1}\widehat{𝑸}^{\prime}\widetilde{\Omega}^{-1}\bar{g} _ {n}(\beta)$ into $\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = \bar{g} _ {n}(\beta) - \widehat{𝑸}(\widehat{\beta} _ {\mathrm{gmm}} - \beta)$ gives $\sqrt{n}\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = \bigl(𝑰 _ {\ell} - \widehat{𝑸}(\widehat{𝑸}^{\prime}\widetilde{\Omega}^{-1}\widehat{𝑸})^{-1}\widehat{𝑸}^{\prime}\widetilde{\Omega}^{-1}\bigr)\sqrt{n}\bar{g} _ {n}(\beta)$. Premultiplying by the symmetric positive definite inverse square root $\Omega^{-1/2}$ (`Theorem A.4`) and setting $U _ {n} := \Omega^{-1/2}\sqrt{n}\bar{g} _ {n}(\beta) = \Omega^{-1/2}(n^{-1/2}𝒁^{\prime}𝒆) \xrightarrow{d} U \sim \mathrm{N}(0, 𝑰 _ {\ell})$ (`Theorem 6.3` and `Theorem 5.2`), `Theorem 6.6` and `Theorem 6.7` yield $\Omega^{-1/2}\sqrt{n}\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}}) = (𝑰 _ {\ell} - 𝑷)U _ {n} + o _ {p}(1)$, where $𝑷 := \Omega^{-1/2}𝑸(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}𝑸^{\prime}\Omega^{-1/2} = 𝑯(𝑯^{\prime}𝑯)^{-1}𝑯^{\prime}$ for $𝑯 := \Omega^{-1/2}𝑸 \in ℝ^{\ell \times k}$ ($\mathop{\mathrm{rank}}\nolimits(𝑯) = k$). (2) *Idempotence and rank* $\ell - k$: Direct algebra gives $𝑷^{\prime} = 𝑷$, $𝑷^{2} = 𝑯(𝑯^{\prime}𝑯)^{-1}(𝑯^{\prime}𝑯)(𝑯^{\prime}𝑯)^{-1}𝑯^{\prime} = 𝑷$, and $\mathop{\mathrm{tr}}\nolimits(𝑷) = \mathop{\mathrm{tr}}\nolimits((𝑯^{\prime}𝑯)^{-1}𝑯^{\prime}𝑯) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {k}) = k$ (`Result (A.5 trace of a matrix product)`). Hence $𝑴 := 𝑰 _ {\ell} - 𝑷$ is symmetric idempotent ($𝑴^{\prime} = 𝑴$, $𝑴^{2} = 𝑴$) with $\mathop{\mathrm{rank}}\nolimits(𝑴) = \mathop{\mathrm{tr}}\nolimits(𝑴) = \ell - k \ge 1$. (3) $\chi _ {\ell - k}^{2}$ *limit and size* $\alpha$: Since $\Omega^{1/2}\widehat{\Omega}^{-1}\Omega^{1/2} \xrightarrow{p} 𝑰 _ {\ell}$, $J = [\Omega^{-1/2}\sqrt{n}\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})]^{\prime}(\Omega^{1/2}\widehat{\Omega}^{-1}\Omega^{1/2})[\Omega^{-1/2}\sqrt{n}\bar{g} _ {n}(\widehat{\beta} _ {\mathrm{gmm}})] = U _ {n}^{\prime}𝑴U _ {n} + o _ {p}(1) \xrightarrow{d} U^{\prime}𝑴U$ (`Theorem 6.7`). By `Theorem A.3`, $𝑴 = 𝑽\mathop{\mathrm{diag}}\nolimits(𝑰 _ {\ell - k}, 0)𝑽^{\prime}$ for orthogonal $𝑽 \in ℝ^{\ell \times \ell}$, so $𝑽^{\prime}U \sim \mathrm{N}(0, 𝑰 _ {\ell})$ (`Theorem 5.2`) and $U^{\prime}𝑴U = \sum _ {j=1}^{\ell - k}(𝑽^{\prime}U) _ {j}^{2} \sim \chi _ {\ell - k}^{2}$ (`Theorem 5.3`, item 4; `hansen_2022_probabilitystatistics :: Theorem 5.23`). Continuity of $G _ {\ell - k}$ at $c = G _ {\ell - k}^{-1}(1 - \alpha)$ yields $ℙ[J \gt c \mid ℍ _ {0}] \to 1 - G _ {\ell - k}(c) = \alpha$.

**Note.** The book defers the proof to Exercise 13.13, which is marked UNVERIFIED (an exercise posed without a solution). Section 13.21 OverIdentification Test. Source passage: Ch_13/Ch_13.md, lines 653-653; manuscript p. 429.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Hansen, Lars Peter (1982): “Large sample properties of generalized method of moments estimators,” *Econometrica*, 50, 1029-1054. · [DOI 10.2307/1912775](https://doi.org/10.2307/1912775) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L1711-L1742)

---

### Definition (13.22 GMM subset overidentification statistic)

**Depends on:** Definition (13.21 GMM overidentification statistic)

**Statement.**
Recall, subset overidentification tests are used when it is desired to focus attention on a subset of instruments whose validity is questioned. Partition $Z=\left(Z _ {a}, Z _ {b}\right)$ with dimensions $\ell _ {a}$ and $\ell _ {b}$, respectively, where $Z _ {a}$ contains the instruments which are believed to be uncorrelated with $e$ and $Z _ {b}$ contains the instruments which may be correlated with $e$. It is necessary to select this partition so that $\ell _ {a}\gt k$, so that the instruments $Z _ {a}$ alone identify the parameters.

Given this partition the maintained hypothesis is $𝔼\left[Z _ {a} e\right]=0$. The null and alternative hypotheses are $ℍ _ {0}: 𝔼\left[Z _ {b} e\right]=0$ and $ℍ _ {1}: 𝔼\left[Z _ {b} e\right] \neq 0$. The GMM test is constructed as follows. First, estimate the model by efficient GMM with only the smaller set $Z _ {a}$ of instruments. Let $\widetilde{J}$ denote the resulting GMM criterion. Second, estimate the model by efficient GMM with the full set $Z=\left(Z _ {a}, Z _ {b}\right)$ of instruments. Let $\widehat{J}$ denote the resulting GMM criterion. The test statistic is the difference in the criterion functions: $C=\widehat{J}-\widetilde{J}$. This is similar to the GMM distance statistic presented in Section 13.19. The difference is that the distance statistic compares models which differ based on the parameter restrictions while the $C$ statistic compares models based on different instrument sets.

Typically $C \geq 0$. However, this is not necessary and $C\lt0$ can arise. If this occurs it leads to a nonrejection of $ℍ _ {0}$.

If the smaller instrument set $Z _ {a}$ is just-identified so that $\ell _ {a}=k$ then $\widetilde{J}=0$ so $C=\widehat{J}$ is simply the standard overidentification test. This is why we have restricted attention to the case $\ell _ {a}\gt k$.

**Note (addendum).** Mathematical completion: Introduced by Eichenbaum, Hansen, and Singleton (1988, Appendix C), the $C = \widehat{J} - \widetilde{J}$ statistic also remains valid when $\ell _ {a} = k$ (where $\widetilde{J} = 0$ w.p.a. 1 so $C = \widehat{J} \xrightarrow{d} \chi _ {\ell - k}^{2} = \chi _ {\ell _ {b}}^{2}$ by `Theorem 13.14`). Finite-sample negativity $C \lt 0$ can occur only when $\widetilde{J}$ and $\widehat{J}$ use separately estimated covariance matrices $\widetilde{\Omega} _ {a}$ and $\widehat{\Omega}$; if instead $\widetilde{J}$ weights the $Z _ {a}$-moments by $(\widehat{\Omega} _ {aa})^{-1}$ where $\widehat{\Omega} _ {aa}$ is the leading $\ell _ {a} \times \ell _ {a}$ block of the full-model covariance estimate $\widehat{\Omega} \gt 0$ partitioned into blocks $(\widehat{\Omega} _ {aa}, \widehat{\Omega} _ {ab}; \widehat{\Omega} _ {ba}, \widehat{\Omega} _ {bb})$, the Schur-complement identity $g^{\prime}\widehat{\Omega}^{-1}g - g _ {a}^{\prime}\widehat{\Omega} _ {aa}^{-1}g _ {a} = (g _ {b} - \widehat{\Omega} _ {ba}\widehat{\Omega} _ {aa}^{-1}g _ {a})^{\prime}\widehat{\Omega} _ {bb\cdot a}^{-1}(g _ {b} - \widehat{\Omega} _ {ba}\widehat{\Omega} _ {aa}^{-1}g _ {a}) \ge 0$ (`Result (A.6 partitioned matrix inverse)`, `Result (A.6 alternative partitioned inverse expressions)`; Horn and Johnson (2012, Result (Eq. 7.7.5))) implies $\widehat{J}(\widehat{\beta}) \ge n\bar{g} _ {na}(\widehat{\beta})^{\prime}\widehat{\Omega} _ {aa}^{-1}\bar{g} _ {na}(\widehat{\beta}) \ge \min _ {\beta} n\bar{g} _ {na}(\beta)^{\prime}\widehat{\Omega} _ {aa}^{-1}\bar{g} _ {na}(\beta) = \widetilde{J}(\widetilde{\beta})$, guaranteeing $C \ge 0$ in every finite sample!

**Note.** Section 13.22 Subset OverIdentification Tests. Source passage: Ch_13/Ch_13.md, lines 665-671; manuscript p. 430.

**Note (references).** (1) Eichenbaum, Martin S., Lars Peter Hansen, and Kenneth J. Singleton (1988): “A time series analysis of representative agent models of consumption and leisure choice,” *The Quarterly Journal of Economics*, 103, 51-78. · [DOI 10.2307/1882642](https://doi.org/10.2307/1882642) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Theorem 13.15

**Depends on:** Definition (13.22 GMM subset overidentification statistic), Definition (13.7 linear GMM population matrices), Assumption 12.2

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with full-rank baseline cross-moment rank(E[Z_a X']) = k, l_a > k, maintained validity E[Z_a e] = 0, and null hypothesis H_0: E[Z_b e] = 0, inherited: Assumption 12.2

**Delivers.** Asymptotic chi-square distribution with l_b degrees of freedom and asymptotic size alpha for the GMM subset overidentification C test.

**Statement.**
**Theorem 13.15** Under Assumption 12.2 and $𝔼\left[Z _ {a} X^{\prime}\right]$ has full rank $k$, then as $n \rightarrow \infty, C \xrightarrow[d]{ } \chi _ {\ell _ {b}}^{2}$. For $c$ satisfying $\alpha=1-G _ {\ell _ {b}}(c), ℙ\left[C\gt c \mid ℍ _ {0}\right] \longrightarrow \alpha$. The test "Reject $ℍ _ {0}$ if $C\gt c$ " has asymptotic size $\alpha$.

**Proof.**
Let $\widetilde{\beta}$ denote the GMM estimator obtained with the instrument set $Z _ {a}$ and let $\widehat{\beta}$ denote the GMM estimator obtained with the instrument set $Z$. Set $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta}, \widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}$,

$$
    \begin{aligned}
    & \widetilde{\Omega}=n^{-1} \sum _ {i=1}^{n} Z _ {a i} Z _ {a i}^{\prime} \widetilde{e} _ {i}^{2} \cr
    & \widehat{\Omega}=n^{-1} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime} \widehat{e} _ {i}^{2} .
    \end{aligned}
$$

Let $𝑹$ be the $\ell \times \ell _ {a}$ selector matrix so that $Z _ {a}=𝑹^{\prime} Z$. Note that

$$
    \widetilde{\Omega}=𝑹^{\prime} n^{-1} \sum _ {i=1}^{n} Z _ {i} Z _ {i}^{\prime} \widetilde{e} _ {i}^{2} 𝑹 .
$$

By standard covariance matrix analysis, $\widehat{\Omega} \underset{p}{\longrightarrow} \Omega$ and $\widetilde{\Omega} \xrightarrow[p]{ } 𝑹^{\prime} \Omega 𝑹$. Also, $\frac{1}{n} 𝒁^{\prime} 𝑿 \underset{p}{\longrightarrow} 𝑸$, say. By the CLT, $n^{-1 / 2} 𝒁^{\prime} 𝒆 \xrightarrow[d]{ } Z$ where $Z \sim \mathrm{\nobreakspace N}(0, \Omega)$. Then

$$
    \begin{aligned}
    n^{-1 / 2} 𝒁^{\prime} \widehat{𝒆} & =\left(𝑰 _ {\ell}-\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\left(\frac{1}{n} 𝑿^{\prime} 𝒁 \widehat{\Omega}^{-1} \frac{1}{n} 𝒁^{\prime} 𝑿\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) \widehat{\Omega}^{-1}\right) n^{-1 / 2} 𝒁^{\prime} 𝒆 \cr
    & \xrightarrow[d]{ }\left(𝑰 _ {\ell}-𝑸\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1} 𝑸^{\prime} \Omega^{-1}\right) Z
    \end{aligned}
$$

and

$$
    \begin{aligned}
    n^{-1 / 2} 𝒁 _ {a}^{\prime} \widetilde{𝒆}= & 𝑹^{\prime}\left(𝑰 _ {\ell}-\left(\frac{1}{n} 𝒁^{\prime} 𝑿\right)\left(\frac{1}{n} 𝑿^{\prime} 𝒁 𝑹 \widetilde{\Omega}^{-1} 𝑹^{\prime} \frac{1}{n} 𝒁^{\prime} 𝑿\right)^{-1}\left(\frac{1}{n} 𝑿^{\prime} 𝒁\right) 𝑹 \widetilde{\Omega}^{-1} 𝑹^{\prime}\right) n^{-1 / 2} 𝒁^{\prime} 𝒆 \cr
    & \underset{d}{\longrightarrow} 𝑹^{\prime}\left(𝑰 _ {\ell}-𝑸\left(𝑸^{\prime} 𝑹\left(𝑹^{\prime} \Omega 𝑹\right)^{-1} 𝑹^{\prime} 𝑸\right)^{-1} 𝑸^{\prime} 𝑹\left(𝑹^{\prime} \Omega 𝑹\right)^{-1} 𝑹^{\prime}\right) Z
    \end{aligned}
$$

jointly.

By linear rotations of $Z$ and $𝑹$ we can set $\Omega=𝑰 _ {\ell}$ to simplify the notation. Thus setting $𝑷 _ {𝑸}=𝑸\left(𝑸^{\prime} 𝑸\right)^{-1} 𝑸^{\prime}$, $𝑷 _ {𝑹}=𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime}$ and $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {\ell}\right)$ we have

$$
    \widehat{J} \underset{d}{\longrightarrow} \mathrm{Z}^{\prime}\left(𝑰 _ {\ell}-𝑷 _ {𝑸}\right) Z
$$

and

$$
    \tilde{J} \underset{d}{\longrightarrow} Z^{\prime}\left(𝑷 _ {𝑹}-𝑷 _ {𝑹} 𝑸\left(𝑸^{\prime} 𝑷 _ {𝑹} 𝑸\right)^{-1} 𝑸^{\prime} 𝑷 _ {𝑹}\right) Z .
$$

It follows that

$$
    C=\widehat{J}-\widetilde{J} \xrightarrow[d]{ } \mathrm{Z}^{\prime} 𝑨 \mathrm{Z}
$$

where

$$
    𝑨=\left(𝑰 _ {\ell}-𝑷 _ {𝑸}-𝑷 _ {𝑹}+𝑷 _ {𝑹} 𝑸\left(𝑸^{\prime} 𝑷 _ {𝑹} 𝑸\right)^{-1} 𝑸^{\prime} 𝑷 _ {𝑹}\right) .
$$

This is a quadratic form in a standard normal vector and the matrix $𝑨$ is idempotent (this is straightforward to check). $Z^{\prime} 𝑨 Z$ is thus distributed $\chi _ {d}^{2}$ with degrees of freedom $d$ equal to

$$
    \begin{aligned}
    \mathop{\mathrm{rank}}\nolimits(𝑨) & =\mathop{\mathrm{tr}}\nolimits\left(𝑰 _ {\ell}-𝑷 _ {𝑸}-𝑷 _ {𝑹}+𝑷 _ {𝑹} 𝑸\left(𝑸^{\prime} 𝑷 _ {𝑹} 𝑸\right)^{-1} 𝑸^{\prime} 𝑷 _ {𝑹}\right) \cr
    & =\ell-k-\ell _ {a}+k=\ell _ {b} .
    \end{aligned}
$$

Thus the asymptotic distribution of $C$ is $\chi _ {\ell _ {b}}^{2}$ as claimed.

**Note (addendum).** Mathematical completion (exact whitening rotation and algebraic proof of $𝑨^{2} = 𝑨$ in Section 13.28): Under `Assumption 12.2` on the full instrument vector $Z = (Z _ {a}^{\prime}, Z _ {b}^{\prime})^{\prime} \in ℝ^{\ell}$ ($\ell = \ell _ {a} + \ell _ {b}$, $\ell _ {b} \ge 1$), $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k$ ($\ell _ {a} \ge k$, which is strictly stronger than full-model $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$ and is indispensable so the subset estimator $\widetilde{\beta}$ is identified; if $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) \lt k$, $𝑸^{\prime}𝑹(𝑹^{\prime}\Omega 𝑹)^{-1}𝑹^{\prime}𝑸$ is singular), $ℍ _ {0} : 𝔼[Z e] = 0$, and $\alpha \in (0, 1)$, two skipped steps in the printed proof require explicit verification: (1) *Exact opposite-exponent whitening rotation*: Because ${\Omega \gt 0}$, define $𝑸 _ {\ast} := \Omega^{-1/2}𝑸 \in ℝ^{\ell \times k}$, $𝑹 _ {\ast} := \Omega^{+1/2}𝑹 \in ℝ^{\ell \times \ell _ {a}}$ (note the *opposite* square-root powers so that $𝑹 _ {\ast}^{\prime}𝑸 _ {\ast} = 𝑹^{\prime}𝑸 = 𝔼[Z _ {a}X^{\prime}]$ of rank $k$ and $𝑹 _ {\ast}^{\prime}𝑹 _ {\ast} = 𝑹^{\prime}\Omega 𝑹 \gt 0$ are preserved simultaneously!), and $U := \Omega^{-1/2}Z _ {\mathrm{lim}} \sim \mathrm{N}(0, 𝑰 _ {\ell})$ where $n^{-1/2}𝒁^{\prime}𝒆 \xrightarrow{d} Z _ {\mathrm{lim}} \sim \mathrm{N}(0, \Omega)$. By the Cramér–Wold / joint Continuous Mapping Theorem (`Theorem 6.7`) applied to the single sequence $n^{-1/2}𝒁^{\prime}𝒆$ together with $\widehat{\Omega} \xrightarrow{p} \Omega$, $\widetilde{\Omega} \xrightarrow{p} 𝑹^{\prime}\Omega 𝑹 \gt 0$, and $n^{-1}𝒁^{\prime}𝑿 \xrightarrow{p} 𝑸$, $(\widehat{J}, \widetilde{J}) \xrightarrow{d} (U^{\prime}𝑴 _ {1}U, U^{\prime}𝑴 _ {2}U)$ *jointly*, where $𝑴 _ {1} := 𝑰 _ {\ell} - 𝑷 _ {𝑸 _ {\ast}}$ ($𝑷 _ {𝑸 _ {\ast}} := 𝑸 _ {\ast}(𝑸 _ {\ast}^{\prime}𝑸 _ {\ast})^{-1}𝑸 _ {\ast}^{\prime}$) and $𝑴 _ {2} := 𝑷 _ {𝑹 _ {\ast}} - 𝑷 _ {𝑹 _ {\ast}𝑸 _ {\ast}}$ ($𝑷 _ {𝑹 _ {\ast}} := 𝑹 _ {\ast}(𝑹 _ {\ast}^{\prime}𝑹 _ {\ast})^{-1}𝑹 _ {\ast}^{\prime}$, $𝑷 _ {𝑹 _ {\ast}𝑸 _ {\ast}} := 𝑷 _ {𝑹 _ {\ast}}𝑸 _ {\ast}(𝑸 _ {\ast}^{\prime}𝑷 _ {𝑹 _ {\ast}}𝑸 _ {\ast})^{-1}𝑸 _ {\ast}^{\prime}𝑷 _ {𝑹 _ {\ast}}$). (2) *Proof that* $𝑨 = 𝑴 _ {1} - 𝑴 _ {2}$ *is symmetric idempotent of rank* $\ell _ {b}$: Both $𝑴 _ {1}$ and $𝑴 _ {2}$ are symmetric idempotent ($𝑷 _ {𝑹 _ {\ast}}𝑷 _ {𝑹 _ {\ast}𝑸 _ {\ast}} = 𝑷 _ {𝑹 _ {\ast}𝑸 _ {\ast}} = 𝑷 _ {𝑹 _ {\ast}𝑸 _ {\ast}}𝑷 _ {𝑹 _ {\ast}}$ implies $𝑴 _ {2}^{2} = 𝑴 _ {2}$). Crucially, even though $𝑷 _ {𝑸 _ {\ast}}$ and $𝑷 _ {𝑹 _ {\ast}}$ do not commute in general, premultiplying $𝑴 _ {2}$ by $𝑸 _ {\ast}^{\prime}$ gives $𝑸 _ {\ast}^{\prime}𝑴 _ {2} = 𝑸 _ {\ast}^{\prime}𝑷 _ {𝑹 _ {\ast}} - (𝑸 _ {\ast}^{\prime}𝑷 _ {𝑹 _ {\ast}}𝑸 _ {\ast})(𝑸 _ {\ast}^{\prime}𝑷 _ {𝑹 _ {\ast}}𝑸 _ {\ast})^{-1}𝑸 _ {\ast}^{\prime}𝑷 _ {𝑹 _ {\ast}} = 0$, whence $𝑷 _ {𝑸 _ {\ast}}𝑴 _ {2} = 0$ and $𝑴 _ {1}𝑴 _ {2} = (𝑰 _ {\ell} - 𝑷 _ {𝑸 _ {\ast}})𝑴 _ {2} = 𝑴 _ {2} = 𝑴 _ {2}𝑴 _ {1}$! Therefore $𝑨^{\prime} = 𝑨$ and $𝑨^{2} = 𝑴 _ {1}^{2} - 𝑴 _ {1}𝑴 _ {2} - 𝑴 _ {2}𝑴 _ {1} + 𝑴 _ {2}^{2} = 𝑴 _ {1} - 𝑴 _ {2} = 𝑨$, with $\mathop{\mathrm{rank}}\nolimits(𝑨) = \mathop{\mathrm{tr}}\nolimits(𝑨) = (\ell - k) - (\ell _ {a} - k) = \ell _ {b} \ge 1$, so $C = \widehat{J} - \widetilde{J} \xrightarrow{d} U^{\prime}𝑨U \sim \chi _ {\ell _ {b}}^{2}$ (`Theorem A.3`, `Theorem 5.3` item 4; Eichenbaum, Hansen, and Singleton (1988, Appendix C)) and $ℙ[C \gt c \mid ℍ _ {0}] \to \alpha$.

**Note.** Section 13.22 Subset OverIdentification Tests. Source passage: Ch_13/Ch_13.md, lines 675-675; proof lines 935-1003; manuscript p. 430.

**Note (references).** (1) Eichenbaum, Martin S., Lars Peter Hansen, and Kenneth J. Singleton (1988): “A time series analysis of representative agent models of consumption and leisure choice,” *The Quarterly Journal of Economics*, 103, 51-78. · [DOI 10.2307/1882642](https://doi.org/10.2307/1882642)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L2175-L2224)

---

### Definition (13.23 GMM endogeneity test statistic)

**Depends on:** Definition (13.22 GMM subset overidentification statistic)

**Statement.**
In Section 12.29 we introduced tests for endogeneity in the context of 2SLS estimation. Endogeneity tests are simple to implement in the GMM framework as a subset overidentification test. The model is $Y=Z _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+e$ where the maintained assumption is that the regressors $Z _ {1}$ and excluded instruments $Z _ {2}$ are exogenous so that $𝔼\left[Z _ {1} e\right]=0$ and $𝔼\left[Z _ {2} e\right]=0$. The question is whether or not $Y _ {2}$ is endogenous. The null hypothesis is $ℍ _ {0}: 𝔼\left[Y _ {2} e\right]=0$ with the alternative $ℍ _ {1}: 𝔼\left[Y _ {2} e\right] \neq 0$.

The GMM test is constructed as follows. First, estimate the model by efficient GMM using $\left(Z _ {1}, Z _ {2}\right)$ as instruments for $\left(Z _ {1}, Y _ {2}\right)$. Let $\widetilde{J}$ denote the resulting GMM criterion. Second, estimate the model by efficient $\text{GMM}{ }^{2}$ using $\left(Z _ {1}, Z _ {2}, Y _ {2}\right)$ as instruments for $\left(Z _ {1}, Y _ {2}\right)$. Let $\widehat{J}$ denote the resulting GMM criterion. The test statistic is the difference in the criterion functions: $C=\widehat{J}-\widetilde{J}$.

**Note (addendum).** Mathematical completion: Partitioning $X = (Z _ {1}^{\prime}, Y _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + k _ {2}}$ ($k = k _ {1} + k _ {2}$), this construction specializes `Definition (13.22 GMM subset overidentification statistic)` to maintained instruments $Z _ {a} = (Z _ {1}^{\prime}, Z _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2}}$ ($\ell _ {a} = k _ {1} + \ell _ {2}$, requiring $\ell _ {2} \ge k _ {2}$) and tested instruments $Z _ {b} = Y _ {2} \in ℝ^{k _ {2}}$ ($\ell _ {b} = k _ {2}$), with augmented instrument vector $Z _ {\mathrm{full}} = (Z _ {1}^{\prime}, Z _ {2}^{\prime}, Y _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2} + k _ {2}}$. Well-posedness of $\widehat{J}$ requires $\widehat{\Omega} _ {\mathrm{full}} \gt 0$ (ruling out $Y _ {2}$ being an exact linear combination of $(Z _ {1}, Z _ {2}){}$). Footnote 2 follows algebraically because $\mathop{\mathrm{col}}\nolimits(𝑿) \subseteq \mathop{\mathrm{col}}\nolimits(𝒁 _ {\mathrm{full}})$ gives $𝑷 _ {𝒁 _ {\mathrm{full}}}𝑿 = 𝑿$, so homoskedastic weighting $\widehat{𝑾} _ {\mathrm{full}} = (𝒁 _ {\mathrm{full}}^{\prime}𝒁 _ {\mathrm{full}})^{-1}$ collapses $(𝑿^{\prime}𝑷 _ {𝒁 _ {\mathrm{full}}}𝑿)^{-1}𝑿^{\prime}𝑷 _ {𝒁 _ {\mathrm{full}}}𝒀$ to $(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀 = \widehat{\beta} _ {\mathrm{ols}}$, whereas heteroskedastic $\widehat{\Omega} _ {\mathrm{full}}^{-1}$ with $\ell _ {2} \ge 1$ retains $\ell _ {2}$ overidentifying restrictions ($k _ {1} + \ell _ {2} + k _ {2} \gt k _ {1} + k _ {2}$).

**Note.** Footnote 2 notes that under $ℍ _ {0}$ with instrument vector $(Z _ {1}, Z _ {2}, Y _ {2})$, using a homoskedastic weight matrix reduces the estimator to OLS, whereas an efficient heteroskedasticity-robust weight matrix differs from OLS when the model is overidentified. Section 13.23 Endogeneity Test. Source passage: Ch_13/Ch_13.md, lines 683-685; manuscript p. 431.

---

### Theorem 13.16

**Depends on:** Definition (13.23 GMM endogeneity test statistic), Theorem 13.15, Assumption 12.2

**Regime.** i.i.d. linear IV observations Y = Z_1' beta_1 + Y_2' beta_2 + e under Assumption 12.2 with exogenous (Z_1, Z_2), rank(E[Z_2 Y_2']) = k_2, and null hypothesis H_0: E[Y_2 e] = 0, inherited: Assumption 12.2

**Delivers.** Asymptotic chi-square distribution with k_2 degrees of freedom and asymptotic size alpha for the GMM endogeneity C test.

**Statement.**
**Theorem 13.16** Under Assumption 12.2 and $𝔼\left[Z _ {2} Y _ {2}^{\prime}\right]$ has full rank $k _ {2}$, then as $n \rightarrow \infty, C \underset{d}{\longrightarrow} \chi _ {k _ {2}}^{2}$. For $c$ satisfying $\alpha=1-G _ {k _ {2}}(c), ℙ\left[C\gt c \mid ℍ _ {0}\right] \rightarrow \alpha$. The test "Reject $ℍ _ {0}$ if $C\gt c$ " has asymptotic size $\alpha$.

**Proof.**
The distribution theory for the test is a special case of overidentification testing.

**Note (addendum).** Mathematical completion (complete reduction to `Theorem 13.15` and partialed-out rank clarification): Let $X = (Z _ {1}^{\prime}, Y _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + k _ {2}}$, $Z _ {a} = (Z _ {1}^{\prime}, Z _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2}}$ ($\ell _ {2} \ge k _ {2} \ge 1$), and $Z _ {\mathrm{full}} = (Z _ {1}^{\prime}, Z _ {2}^{\prime}, Y _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2} + k _ {2}}$. Two implicit regularity conditions are needed when invoking `Theorem 13.15` (or `Theorem 13.14` when $\ell _ {2} = k _ {2}$, where $\widetilde{J} = 0$ and $C = \widehat{J}$ has $(k _ {1} + k _ {2} + k _ {2}) - (k _ {1} + k _ {2}) = k _ {2}$ degrees of freedom): (1) *Augmented moment covariance positivity*: While `Assumption 12.2` on $(Y, X, Z _ {a})$ already supplies $𝔼\Vert Y _ {2}\Vert^{4} \le 𝔼\Vert X\Vert^{4} \lt \infty$ (hence $𝔼\Vert Z _ {\mathrm{full}}\Vert^{4} \lt \infty$) and $ℍ _ {0} : 𝔼[Y _ {2}e] = 0$ supplies $𝔼[Z _ {\mathrm{full}}e] = 0$, one must additionally assume $\Omega _ {\mathrm{full}} := 𝔼[Z _ {\mathrm{full}}Z _ {\mathrm{full}}^{\prime}e^{2}] \gt 0$ (counterexample: if $Y _ {2} = \Gamma _ {12}^{\prime}Z _ {1} + \Gamma _ {22}^{\prime}Z _ {2}$ a.s. with zero first-stage residual $u _ {2} \equiv 0$, $Z _ {\mathrm{full}}$ is collinear and $\Omega _ {\mathrm{full}}$ is singular). (2) *Partialed-out vs unpartialed cross-moment rank*: By Gaussian block elimination using $𝔼[Z _ {1}Z _ {1}^{\prime}] \gt 0$ to clear the $(2, 1)$ block $𝔼[Z _ {2}Z _ {1}^{\prime}]$ of $𝔼[Z _ {a}X^{\prime}]$, $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k _ {1} + \mathop{\mathrm{rank}}\nolimits(𝔼[\widetilde{Z} _ {2}Y _ {2}^{\prime}])$, where $\widetilde{Z} _ {2} := Z _ {2} - 𝔼[Z _ {2}Z _ {1}^{\prime}] (𝔼[Z _ {1}Z _ {1}^{\prime}])^{-1}Z _ {1}$. Thus `Theorem 13.15`'s identification premise $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k _ {1} + k _ {2}$ (already part of `Assumption 12.1` inside `Assumption 12.2` on $(Y, X, Z _ {a}){}$) is equivalent to $\mathop{\mathrm{rank}}\nolimits(𝔼[\widetilde{Z} _ {2}Y _ {2}^{\prime}]) = k _ {2}$, whereas the printed condition $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {2}Y _ {2}^{\prime}]) = k _ {2}$ suffices alone only when $𝔼[Z _ {2}Z _ {1}^{\prime}] = 0$ (counterexample when correlated: for scalar $Z _ {1}, v, u _ {2} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1)$ with $Z _ {2} = Z _ {1} + v$ and $Y _ {2} = Z _ {1} + u _ {2}$, $𝔼[Z _ {2}Y _ {2}^{\prime}] = 1 \ne 0$ has full rank ${1}$, yet $𝔼[\widetilde{Z} _ {2}Y _ {2}^{\prime}] = 𝔼[v(Z _ {1} + u _ {2})] = 0$ so $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = 1 \lt 2$!). Under `Assumption 12.2` on $(Y, X, Z _ {a})$, $\Omega _ {\mathrm{full}} \gt 0$, and $ℍ _ {0}$, `Theorem 13.15` (for $\ell _ {2} \gt k _ {2}$) and `Theorem 13.14` (for $\ell _ {2} = k _ {2}$) yield $C \xrightarrow{d} \chi _ {k _ {2}}^{2}$ and $ℙ[C \gt c \mid ℍ _ {0}] \to \alpha$.

**Note.** Section 13.23 identifies the endogeneity test as a special case of subset overidentification testing (Theorem 13.15) immediately before the theorem. Section 13.23 Endogeneity Test. Source passage: Ch_13/Ch_13.md, lines 689-689; proof lines 687-687; manuscript p. 431.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L2575-L2687)

---

### Definition (13.24 GMM subset endogeneity test statistic)

**Depends on:** Definition (13.22 GMM subset overidentification statistic), Definition (13.23 GMM endogeneity test statistic)

**Statement.**
In Section 12.30 we introduced subset endogeneity tests for 2SLS estimation. GMM tests are simple to implement as subset overidentification tests. The model is $Y=Z _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+Y _ {3}^{\prime} \beta _ {3}+e$ with $𝔼[Z e]=0$ where the instrument vector is $Z=\left(Z _ {1}, Z _ {2}\right)$. The $k _ {3} \times 1$ variables $Y _ {3}$ are treated as endogenous and the $k _ {2} \times 1$ variables $Y _ {2}$ are treated as potentially endogenous. The hypothesis to test is that $Y _ {2}$ is exogenous, or $ℍ _ {0}: 𝔼\left[Y _ {2} e\right]=0$ against $ℍ _ {1}: 𝔼\left[Y _ {2} e\right] \neq 0$. The test requires that $\ell _ {2} \geq\left(k _ {2}+k _ {3}\right)$ so that the model can be estimated under $ℍ _ {1}$.

The GMM test is constructed as follows. First, estimate the model by efficient GMM using $\left(Z _ {1}, Z _ {2}\right)$ as instruments for $\left(Z _ {1}, Y _ {2}, Y _ {3}\right)$. Let $\widetilde{J}$ denote the resulting GMM criterion. Second, estimate the model by efficient GMM using $\left(Z _ {1}, Z _ {2}, Y _ {2}\right)$ as instruments for $\left(Z _ {1}, Y _ {2}, Y _ {3}\right)$. Let $\widehat{J}$ denote the resulting GMM criterion. The test statistic is the difference in the criterion functions: $C=\widehat{J}-\widetilde{J}$.

**Note (addendum).** Mathematical completion: With $X = (Z _ {1}^{\prime}, Y _ {2}^{\prime}, Y _ {3}^{\prime})^{\prime} \in ℝ^{k _ {1} + k _ {2} + k _ {3}}$ ($k = k _ {1} + k _ {2} + k _ {3}$), this statistic specializes `Definition (13.22 GMM subset overidentification statistic)` to maintained instruments $Z _ {a} = (Z _ {1}^{\prime}, Z _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2}}$ ($\ell _ {a} = k _ {1} + \ell _ {2}$, with $\ell _ {2} \ge k _ {2} + k _ {3}$) and tested instruments $Z _ {b} = Y _ {2} \in ℝ^{k _ {2}}$ ($\ell _ {b} = k _ {2}$), forming augmented instruments $Z _ {\mathrm{full}} = (Z _ {1}^{\prime}, Z _ {2}^{\prime}, Y _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2} + k _ {2}}$ while keeping $Y _ {3}$ instrumented rather than included in $Z _ {\mathrm{full}}$. When $\ell _ {2} = k _ {2} + k _ {3}$, $\ell _ {a} = k$ gives $\widetilde{J} = 0$ w.p.a. 1 so $C = \widehat{J}$; when $\ell _ {2} \gt k _ {2} + k _ {3}$, computing $\widetilde{J}$ with the submatrix $(\widehat{\Omega} _ {\mathrm{full}, aa})^{-1}$ guarantees $C \ge 0$ in finite samples.

**Note.** Section 13.24 Subset Endogeneity Test. Source passage: Ch_13/Ch_13.md, lines 695-697; manuscript p. 431.

---

### Theorem 13.17

**Depends on:** Definition (13.24 GMM subset endogeneity test statistic), Theorem 13.15, Assumption 12.2

**Regime.** i.i.d. linear IV observations Y = Z_1' beta_1 + Y_2' beta_2 + Y_3' beta_3 + e under Assumption 12.2 with exogenous (Z_1, Z_2), l_2 >= k_2 + k_3, rank(E[Z_2 (Y_2', Y_3')]) = k_2 + k_3, and null hypothesis H_0: E[Y_2 e] = 0, inherited: Assumption 12.2

**Delivers.** Asymptotic chi-square distribution with k_2 degrees of freedom and asymptotic size alpha for the GMM subset endogeneity C test.

**Statement.**
**Theorem 13.17** Under Assumption 12.2 and $𝔼\left[Z _ {2}\left(Y _ {2}^{\prime}, Y _ {3}^{\prime}\right)\right]$ has full rank $k _ {2}+k _ {3}$, then as $n \rightarrow \infty, C \xrightarrow[d]{ } \chi _ {k _ {2}}^{2}$. For $c$ satisfying $\alpha=1-G _ {k _ {2}}(c), ℙ\left[C\gt c \mid ℍ _ {0}\right] \longrightarrow \alpha$. The test "Reject $ℍ _ {0}$ if $C\gt c$ " has asymptotic size $\alpha$.

**Proof.**
The distribution theory for the test is a special case of the theory of overidentification testing.

**Note (addendum).** Mathematical completion (complete reduction to `Theorem 13.15` and partialed-out rank condition): Set $X = (Z _ {1}^{\prime}, Y _ {2}^{\prime}, Y _ {3}^{\prime})^{\prime} \in ℝ^{k}$ ($k = k _ {1} + k _ {2} + k _ {3}$, $k _ {2} \ge 1$), $Z _ {a} = (Z _ {1}^{\prime}, Z _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2}}$ ($\ell _ {2} \ge k _ {2} + k _ {3}$), and $Z _ {\mathrm{full}} = (Z _ {1}^{\prime}, Z _ {2}^{\prime}, Y _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2} + k _ {2}}$. As in `Theorem 13.16`, two explicit conditions complete the reduction: (1) Alongside `Assumption 12.2` on $(Y, X, Z _ {a})$ (which implies $𝔼\Vert Z _ {\mathrm{full}}\Vert^{4} \lt \infty$) and $ℍ _ {0} : 𝔼[Y _ {2}e] = 0$ (which implies $𝔼[Z _ {\mathrm{full}}e] = 0$), assume the augmented moment covariance $\Omega _ {\mathrm{full}} := 𝔼[Z _ {\mathrm{full}}Z _ {\mathrm{full}}^{\prime}e^{2}] \gt 0$ is nonsingular (ruling out $Y _ {2}$ lying a.s. in the linear span of $(Z _ {1}, Z _ {2}){}$). (2) By block elimination on $𝔼[Z _ {1}Z _ {1}^{\prime}] \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k _ {1} + \mathop{\mathrm{rank}}\nolimits(𝔼[\widetilde{Z} _ {2}(Y _ {2}^{\prime}, Y _ {3}^{\prime})])$ where $\widetilde{Z} _ {2} := Z _ {2} - 𝔼[Z _ {2}Z _ {1}^{\prime}] (𝔼[Z _ {1}Z _ {1}^{\prime}])^{-1}Z _ {1}$, so baseline identification requires $\mathop{\mathrm{rank}}\nolimits(𝔼[\widetilde{Z} _ {2}(Y _ {2}^{\prime}, Y _ {3}^{\prime})]) = k _ {2} + k _ {3}$ (already inherited from `Assumption 12.1` inside `Assumption 12.2` on $(Y, X, Z _ {a})$, whereas unpartialed $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {2}(Y _ {2}^{\prime}, Y _ {3}^{\prime})]) = k _ {2} + k _ {3}$ suffices alone only when $𝔼[Z _ {2}Z _ {1}^{\prime}] = 0$). Applying `Theorem 13.15` with $\ell _ {b} = k _ {2}$ when $\ell _ {2} \gt k _ {2} + k _ {3}$ (or `Theorem 13.14` when $\ell _ {2} = k _ {2} + k _ {3}$, where $\widetilde{J} = 0$ and $\widehat{J}$ has $(k _ {1} + k _ {2} + k _ {3} + k _ {2}) - (k _ {1} + k _ {2} + k _ {3}) = k _ {2}$ degrees of freedom) yields $C \xrightarrow{d} \chi _ {k _ {2}}^{2}$ and $ℙ[C \gt c \mid ℍ _ {0}] \to \alpha$ (Newey and West (1987a)).

**Note.** Section 13.24 identifies the subset endogeneity test as a special case of subset overidentification testing (Theorem 13.15) immediately before the theorem. Section 13.24 Subset Endogeneity Test. Source passage: Ch_13/Ch_13.md, lines 701-701; proof lines 699-699; manuscript p. 431.

**Note (references).** (1) Newey, Whitney K. and Kenneth D. West (1987a): “Hypothesis testing with efficient method of moments estimation,” *International Economic Review*, 28, 777-787. · [DOI 10.2307/2526578](https://doi.org/10.2307/2526578)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L2691-L2810)

---

[Previous part](part_04.md) · [Next part](part_06.md)
