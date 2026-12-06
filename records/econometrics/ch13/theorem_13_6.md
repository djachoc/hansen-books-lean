[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.6

**Depends on:** Theorem 13.2, Theorem 13.4, Definition (13.8 efficient GMM estimator), Assumption 12.2

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with conditional homoskedasticity E[e^2 &#124; Z] = sigma^2, inherited: Assumption 12.2

**Delivers.** Asymptotic efficiency of the 2SLS estimator as an efficient GMM estimator under conditional homoskedasticity.

**Statement.**
**Theorem 13.6** Under Assumption 12.2 and $𝔼\left[e^{2} \mid Z\right]=\sigma^{2}, \widehat{\beta} _ {2 \text { sls }}$ is efficient GMM.

**Proof.**
To answer this question recall that 2SLS is GMM given the weight matrix $\widehat{𝑾}=\left(𝒁^{\prime} 𝒁\right)^{-1}$ or equivalently $\widehat{𝑾}=\left(n^{-1} 𝒁^{\prime} 𝒁\right)^{-1}$ since scaling doesn't matter. Since $\widehat{𝑾} \xrightarrow[p]{ }\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1}$ this is asymptotically equivalent to the weight matrix $𝑾=\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1}$. In contrast, the efficient weight matrix takes the form $\left(𝔼\left[Z Z^{\prime} e^{2}\right]\right)^{-1}$. Now suppose that the structural equation error $e$ is conditionally homoskedastic in the sense that $𝔼\left[e^{2} \mid Z\right]=\sigma^{2}$. Then the efficient weight matrix equals $𝑾=\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1} \sigma^{-2}$ or equivalently $𝑾=\left(𝔼\left[Z Z^{\prime}\right]\right)^{-1}$ since scaling doesn't matter. The latter weight matrix is the same as the 2SLS asymptotic weight matrix. This shows that the 2SLS weight matrix is the efficient weight matrix under conditional homoskedasticity.

**Note (addendum).** Mathematical completion: Under `Assumption 12.2` and conditional homoskedasticity $𝔼[e^{2} \mid Z] = \sigma^{2}$ a.s., the Law of Iterated Expectations (`Theorem 2.1`) and the Conditioning Theorem (`Theorem 2.3`) give $\Omega = 𝔼[ZZ^{\prime}𝔼[e^{2} \mid Z]] = \sigma^{2}𝔼[ZZ^{\prime}]$; since ${\Omega \gt 0}$ (`Assumption 12.2`) and $𝔼[ZZ^{\prime}] \gt 0$ (`Assumption 12.1`), this automatically forces $\sigma^{2} \gt 0$. By `Theorem 6.2`, $n^{-1}𝒁^{\prime}𝒁 \xrightarrow{p} 𝔼[ZZ^{\prime}] \gt 0$, so $ℙ(\det(𝒁^{\prime}𝒁) \gt 0) \to 1$; on this event `Theorem 13.2` identifies $\widehat{\beta} _ {2\mathrm{sls}}$ with linear GMM using $\widehat{𝑾} = (𝒁^{\prime}𝒁)^{-1}$, and rescaling by $c _ {n} = n \gt 0$ gives $n\widehat{𝑾} = (n^{-1}𝒁^{\prime}𝒁)^{-1} \xrightarrow{p} (𝔼[ZZ^{\prime}])^{-1} = \sigma^{2}\Omega^{-1} \gt 0$ (`Theorem 6.6`). By `Theorem 13.3` and `Theorem 13.4`, $\sqrt{n}(\widehat{\beta} _ {2\mathrm{sls}} - \beta) \xrightarrow{d} \mathrm{N}(0, (𝑸^{\prime}\Omega^{-1}𝑸)^{-1}) = \mathrm{N}(0, \sigma^{2}(𝑸^{\prime}(𝔼[ZZ^{\prime}])^{-1}𝑸)^{-1})$, achieving the `Theorem 13.5` bound for the fixed instrument vector $Z$ (efficiency over *all* nonlinear functions of $Z$ under $𝔼[e \mid Z] = 0$ additionally requires linear conditional expectation $𝔼[X \mid Z] = \Gamma^{\prime}Z$; Newey and McFadden (1994, Section 5.4)).

**Note.** Section 13.9 shows immediately before the theorem that under $𝔼[e^{2} \mid Z] = \sigma^{2}$ the probability limit of the scaled 2SLS weight matrix $(n^{-1}𝒁^{\prime}𝒁)^{-1}$ matches $\Omega^{-1}$ up to the scalar factor $\sigma^{-2}$. Section 13.9 Efficient GMM versus 2SLS. Source passage: Ch_13/Ch_13.md, lines 259-259; proof lines 257-257; manuscript p. 420.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L1284-L1357)
