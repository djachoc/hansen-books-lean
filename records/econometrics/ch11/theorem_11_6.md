[Econometrics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.6

**Depends on:** Theorem 11.4, Definition (11.7 SUR covariance matrix estimator), Exercise 11.13, Assumption 7.2

**Regime.** i.i.d. observations under Assumption 7.2 and conditional homoskedasticity (11.8); inherited: Assumption 7.2.

**Delivers.** Consistency in probability of the scaled SUR variance estimator n V_hat\_{beta_hat}.

**Statement.**
**Theorem 11.6** Under Assumption 7.2 and (11.8) $n \widehat{𝑽} _ {\widehat{\beta}} \underset{p}{\longrightarrow} 𝑽 _ {\beta}$.

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 11.13."

**Note (printed slip).** The probability limit is printed as $𝑽 _ {\beta}$; read $𝑽 _ {\beta}^{\ast}=\left(𝔼\left[\bar{X}^{\prime}\Sigma^{-1}\bar{X}\right]\right)^{-1}$, the asymptotic variance of $\widehat{\beta} _ {\text{sur}}$ in Theorem 11.4 (since $n\widehat{𝑽} _ {\widehat{\beta}}=\left(\frac{1}{n}\sum _ {i=1}^{n}\mkern0mu \bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i}\right)^{-1}$).

**Note (addendum).** Mathematical completion (omitted proof of $n\widehat{𝑽} _ {\widehat{\beta}} \xrightarrow{p} 𝑽 _ {\beta}^{\ast}$): Assume the $m$-equation `Assumption 7.2` of `Theorem 11.1` together with $\Sigma = 𝔼[e _ {i}e _ {i}^{\prime}] \gt 0$ (which already suffices for the probability limit $n\widehat{𝑽} _ {\widehat{\beta}} \xrightarrow{p} 𝑽 _ {\beta}^{\ast} = (𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}])^{-1}$, correcting the printed $𝑽 _ {\beta}$, while $𝔼[e _ {i} \mid X _ {i}] = 0$ and (11.8) identify $𝑽 _ {\beta}^{\ast}$ as $\mathop{\mathrm{avar}}\nolimits(\sqrt{n}(\widehat{\beta} _ {\mathrm{sur}} - \beta))$ via `Theorem 11.4`). *Proof*: By step (1) of the proof of `Theorem 11.3`, $\widehat{\Sigma} \xrightarrow{p} \Sigma \gt 0$, so $ℙ(\widehat{\Sigma} \gt 0) \to 1$ and $\widehat{\Sigma}^{-1} \xrightarrow{p} \Sigma^{-1}$ by `Theorem 6.6`. By sub-multiplicativity (`Result (A.23 triangle inequality and sub-multiplicativity of induced matrix norms)`), $\Vert\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}(\widehat{\Sigma}^{-1} - \Sigma^{-1})\bar{X} _ {i}\Vert \le \Vert\widehat{\Sigma}^{-1} - \Sigma^{-1}\Vert\bigl(\frac{1}{n}\sum _ {i=1}^{n}\Vert\bar{X} _ {i}\Vert^{2}\bigr) = o _ {p}(1)O _ {p}(1) = o _ {p}(1)$, and `Theorem 6.2` gives $\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i} \xrightarrow{p} 𝔼[\bar{X} _ {i}^{\prime}\Sigma^{-1}\bar{X} _ {i}] \ge \lambda _ {\max}(\Sigma)^{-1}𝑸 \gt 0$. Hence $\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i} \xrightarrow{p} (𝑽 _ {\beta}^{\ast})^{-1} \gt 0$, and `Theorem 6.6` yields $n\widehat{𝑽} _ {\widehat{\beta}} = \bigl(\frac{1}{n}\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\widehat{\Sigma}^{-1}\bar{X} _ {i}\bigr)^{-1} \xrightarrow{p} 𝑽 _ {\beta}^{\ast}$ (the same proof applies when $\widehat{\Sigma}$ is recomputed from consistent iterated-SUR residuals under `Theorem 11.4`).

**Note.** The book defers the proof to Exercise 11.13, and Theorem 11.4 defers its proof to Exercise 11.11; both Exercise 11.11 and Exercise 11.13 are marked UNVERIFIED (exercises posed without solutions). Section 11.7 Seemingly Unrelated Regression. Source passage: Ch_11/Ch_11.md, lines 538-538; manuscript p. 315.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L2924-L3042)
