[Econometrics: records](../README.md) / [`ch13`](README.md)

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
