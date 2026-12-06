[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.10

**Depends on:** Result (13.15 efficient linearly constrained GMM estimator), Theorem 13.4, Theorem 13.9, Exercise 13.9, Assumption 12.2, Assumption 8.3

**Regime.** i.i.d. linear IV observations under Assumption 12.2 with true full-rank linear restriction R' beta = c under Assumption 8.3 and efficient weight matrix W = Omega_hat^{-1}, inherited: Assumption 12.2, Assumption 8.3

**Delivers.** Asymptotic normality and simplified covariance matrix (13.20) of the efficient linearly constrained GMM estimator (13.19).

**Statement.**
**Theorem 13.10** Under Assumptions 12.2 and 8.3, for the efficient constrained GMM estimator (13.19), $\sqrt{n}\left(\widehat{\beta} _ {\text {cgmm }}-\beta\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\text {cgmm }}\right)$ as $n \rightarrow \infty$, where

$$
    𝑽 _ {\mathrm{cgmm}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (13.20)
$$

**Referenced equations:**

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\widehat{\beta} _ {\mathrm{gmm}}-\widehat{𝑽} _ {\beta} 𝑹\left(𝑹^{\prime} \widehat{𝑽} _ {\boldsymbol{\beta}} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{gmm}}-𝒄\right) \qquad (13.19)
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 13.9."

**Note (addendum).** Mathematical completion (omitted proof of constrained efficient variance and efficiency gain): Assume `Assumption 12.2` (including ${\Omega \gt 0}$), `Assumption 8.3` ($𝑹^{\prime}\beta = 𝒄$ and $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ with $1 \le q \le k$), and $\widehat{\Omega} \xrightarrow{p} \Omega$ (as holds for two-step or iterated GMM by `Theorem 13.7`). Then $\widehat{𝑽} _ {\beta} = (\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1} \xrightarrow{p} 𝑽 _ {\beta} = (𝑸^{\prime}\Omega^{-1}𝑸)^{-1} \gt 0$, $𝑹^{\prime}𝑽 _ {\beta}𝑹 \gt 0$, and $\sqrt{n}(\widehat{\beta} _ {\mathrm{gmm}} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽 _ {\beta})$ by `Theorem 13.7`. Specializing `Theorem 13.9` to $𝑾 = \Omega^{-1}$ replaces $(𝑸^{\prime}𝑾𝑸)^{-1}$ by $𝑽 _ {\beta}$ throughout (13.18), so the second, third, and fourth terms become $-𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} - 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} + 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}(𝑹^{\prime}𝑽 _ {\beta}𝑹)(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} = -𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}$, yielding $𝑽 _ {\mathrm{cgmm}} = 𝑽 _ {\beta} - 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta}$ in (13.20) (Newey and McFadden (1994, Section 9.1)). Moreover, $𝑽 _ {\beta} - 𝑽 _ {\mathrm{cgmm}} = 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}𝑹^{\prime}𝑽 _ {\beta} \ge 0$ is positive semidefinite of rank $q$, proving that imposing valid linear restrictions weakly reduces the efficient GMM asymptotic variance in the Loewner order.

**Note.** The book defers the proof to Exercise 13.9, while (13.19) and Theorem 13.9 rely on Exercise 13.6, Exercise 13.7, and Exercise 13.8; Exercise 13.6, Exercise 13.7, Exercise 13.8, and Exercise 13.9 are marked UNVERIFIED (exercises posed without solutions). Section 13.15 Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 440-444; manuscript p. 425.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/LinearAndConstrainedGMM.lean#L2590-L2666)
