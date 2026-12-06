[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.9

**Depends on:** Definition (13.15 linearly constrained GMM estimator), Result (13.15 closed-form linearly constrained GMM estimator), Theorem 13.3, Definition (13.7 linear GMM population matrices), Exercise 13.8, Assumption 12.2, Assumption 8.3

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with true full-rank linear restriction R' beta = c under Assumption 8.3 and positive definite weight matrix W, inherited: Assumption 12.2, Assumption 8.3

**Delivers.** Asymptotic normality and covariance matrix (13.18) of the linearly constrained GMM estimator (13.16).

**Statement.**
**Theorem 13.9** Under Assumptions 12.2 and 8.3, for the constrained GMM estimator (13.16), $\sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\mathrm{cgmm}}\right)$ as $n \rightarrow \infty$, where

$$
    \begin{aligned}
    𝑽 _ {\mathrm{cgmm}} & =𝑽 _ {\beta}-\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta}  \qquad (13.18)\cr
    & -𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} \cr
    & +\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} 𝑹\left(𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} .
    \end{aligned}
$$

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) . \qquad (13.16)
$$

$$
    \sqrt{n}\left(\widehat{\beta} _ {\mathrm{cgmm}}-\beta\right)=\left(𝑰 _ {k}-\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝒁 𝑾 𝒁^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\right) \sqrt{n}\left(\widehat{\beta} _ {\mathrm{gmm}}-\beta\right) . \qquad (13.17)
$$

$$
    𝑽 _ {\boldsymbol{\beta}}=\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1}\left(𝑸^{\prime} 𝑾 \Omega 𝑾 𝑸\right)\left(𝑸^{\prime} 𝑾 𝑸\right)^{-1} . \qquad (13.7)
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 13.8."

**Note (addendum).** Mathematical completion (omitted proof of constrained GMM asymptotic normality): Assume `Assumption 12.2`, symmetric $𝑾 \gt 0$ (or random symmetric $\widehat{𝑾}$ with $c _ {n}\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$), and `Assumption 8.3` specialized to $r(\beta) = 𝑹^{\prime}\beta - 𝒄$ (so $𝑹^{\prime}\beta = 𝒄$ holds at the true $\beta$ and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ with $1 \le q \le k$). Set $\widehat{𝑴} _ {n} := \widehat{𝑸}^{\prime}(c _ {n}\widehat{𝑾})\widehat{𝑸} = c _ {n}n^{-2}𝑿^{\prime}𝒁\widehat{𝑾}𝒁^{\prime}𝑿$ and $𝑴 := 𝑸^{\prime}𝑾𝑸 \gt 0$. By `Theorem 13.3`, $ℙ(\widehat{𝑴} _ {n} \gt 0) \to 1$, $\widehat{𝑴} _ {n} \xrightarrow{p} 𝑴$, and $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$. On $\lbrace\widehat{𝑴} _ {n} \gt 0\rbrace$, substituting $𝒄 = 𝑹^{\prime}\beta$ into (13.16) (`Result (13.15 closed-form linearly constrained GMM estimator)`) cancels the scalar factor $c _ {n}^{-1}n^{2}$ and yields (13.17): $\sqrt{n}(\widehat{\beta} _ {\mathrm{cgmm}} - \beta) = \widehat{𝑨} _ {n}\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta)$ where $\widehat{𝑨} _ {n} := 𝑰 _ {k} - \widehat{𝑴} _ {n}^{-1}𝑹(𝑹^{\prime}\widehat{𝑴} _ {n}^{-1}𝑹)^{-1}𝑹^{\prime}$. Because $𝑴 \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ imply $𝑹^{\prime}𝑴^{-1}𝑹 \gt 0$ (`Theorem A.4`), `Theorem 6.6` gives $\widehat{𝑨} _ {n} \xrightarrow{p} 𝑨 := 𝑰 _ {k} - 𝑴^{-1}𝑹(𝑹^{\prime}𝑴^{-1}𝑹)^{-1}𝑹^{\prime}$, an oblique projector onto $\ker(𝑹^{\prime})$ of rank $k - q$. By `Theorem 6.7` (Slutsky/CMT) and `Theorem 5.2`, $\sqrt{n}(\widehat{\beta} _ {\mathrm{cgmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑨𝑽 _ {\beta}𝑨^{\prime})$; expanding $(𝑰 _ {k} - 𝑴^{-1}𝑹(𝑹^{\prime}𝑴^{-1}𝑹)^{-1}𝑹^{\prime})𝑽 _ {\beta}(𝑰 _ {k} - 𝑹(𝑹^{\prime}𝑴^{-1}𝑹)^{-1}𝑹^{\prime}𝑴^{-1})$ into its four bilinear pieces yields (13.18), a singular Gaussian covariance of rank $k - q$ ($𝑹^{\prime}𝑽 _ {\mathrm{cgmm}}𝑹 = 0$; note that when $𝑾 \ne c\Omega^{-1}$, $𝑽 _ {\beta} - 𝑽 _ {\mathrm{cgmm}}$ need not be positive semidefinite).

**Note.** Under $𝒄 = 𝑹^{\prime}\beta$, substituting into (13.16) gives the centered linear representation (13.17). The book defers the proof to Exercise 13.8, and the estimator formula (13.16) depends on Exercise 13.6; both Exercise 13.6 and Exercise 13.8 are marked UNVERIFIED (exercises posed without solutions). Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 419-427; manuscript p. 424.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L2314-L2497)
