[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.4

**Depends on:** Theorem 13.3, Definition (13.8 efficient GMM estimator), Definition (13.7 linear GMM population matrices), Assumption 12.2

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with efficient weight matrix W = Omega^{-1} (or consistent estimator converging in probability to Omega^{-1}), inherited: Assumption 12.2

**Delivers.** Asymptotic normality of the efficient linear GMM estimator with covariance matrix (Q' Omega^{-1} Q)^{-1}.

**Statement.**
**Theorem 13.4 Asymptotic Distribution of GMM with Efficient Weight Matrix**. Under Assumption 12.2 and $𝑾=\Omega^{-1}$, as $n \rightarrow \infty, \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) \xrightarrow[d]{ }$ $\mathrm{N}\left(0, 𝑽 _ {\beta}\right)$ where $𝑽 _ {\beta}=\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1}$.

**Referenced equations:**

$$
    𝑽 _ {\boldsymbol{\beta}}=\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}\left(𝑸^{\prime} 𝑾 \Omega 𝑾 𝑸\right)\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} . \qquad (13.7)
$$

**Proof.**
Its asymptotic distribution takes a simpler form than in Theorem 13.3. By substituting $𝑾=𝑾 _ {0}=\Omega^{-1}$ into (13.7) we find

$$
    𝑽 _ {\beta}=\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1}\left(𝑸^{\prime} \Omega^{-1} \Omega \Omega^{-1} 𝑸\right)\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1}=\left(𝑸^{\prime} \Omega^{-1} 𝑸\right)^{-1} .
$$

This is the asymptotic variance of the efficient GMM estimator.

**Note (addendum).** Mathematical completion: Under `Assumption 12.2`, $\Omega = 𝔼[ZZ^{\prime}e^{2}] \gt 0$ ensures $𝑾 _ {0} = \Omega^{-1} \gt 0$ is symmetric positive definite (`Theorem A.4`), and $\mathop{\mathrm{rank}}\nolimits(𝑸) = k$ implies $𝑸^{\prime}\Omega^{-1}𝑸 = (\Omega^{-1/2}𝑸)^{\prime}(\Omega^{-1/2}𝑸) \gt 0$ is symmetric positive definite and invertible. Applying `Theorem 13.3` with $𝑾 = \Omega^{-1}$ (or any symmetric random weight matrix $\widehat{𝑾}$ satisfying $c _ {n}\widehat{𝑾} \xrightarrow{p} c\Omega^{-1}$ for $c \gt 0$) yields $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, (𝑸^{\prime}\Omega^{-1}𝑸)^{-1})$. Furthermore, Chamberlain (1987, Proposition 2) proves that $(𝑸^{\prime}\Omega^{-1}𝑸)^{-1}$ is the semiparametric efficiency bound across *all* regular estimators when the sole maintained restriction on the data distribution is the unconditional moment condition $𝔼[Z _ {i}(Y _ {i} - X _ {i}^{\prime}\beta)] = 0$.

**Note.** Section 13.8 substitutes $𝑾 = \Omega^{-1}$ into (13.7) of Theorem 13.3 immediately before the theorem. Section 13.8 Efficient GMM. Source passage: Ch_13/Ch_13.md, lines 229-229; proof lines 221-227; manuscript p. 419.

**Note (references).** (1) Chamberlain, Gary (1987): “Asymptotic efficiency in estimation with conditional moment restrictions,” *Journal of Econometrics*, 34, 305-334. · [DOI 10.1016/0304-4076(87)90015-7](https://doi.org/10.1016/0304-4076%2887%2990015-7)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L904-L941)
