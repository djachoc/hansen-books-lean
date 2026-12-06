[Econometrics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.2

**Depends on:** Theorem 11.1, Definition (11.5 plug-in estimator of cross-equation parameter function), Exercise 11.7, Assumption 7.2, Assumption 7.3

**Regime.** i.i.d. observations; finite fourth moments, positive definite regressor second-moment blocks, and continuously differentiable parameter transformation r(beta); inherited: Assumption 7.2, Assumption 7.3.

**Delivers.** Delta-method asymptotic normality sqrt(n)(theta_hat - theta) ->\_d N(0, R' V_beta R) for functions of coefficients across multiple equations.

**Statement.**
**Theorem 11.2** Under Assumptions 7.2 and 7.3, $\sqrt{n}(\widehat{\theta}-\theta) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\theta}\right)$ where $𝑽 _ {\theta}=𝑹^{\prime} 𝑽 _ {\beta} 𝑹$ and $𝑹=\frac{\partial}{\partial \beta} r(\beta)^{\prime}$.

**Proof.** Not proved in source. The book says: "For a proof, see Exercise 11.7."

**Note (addendum).** Mathematical completion (omitted proof and rank clarification): Assume the $m$-equation `Assumption 7.2` of `Theorem 11.1` and `Assumption 7.3` on $ℝ^{\bar{k}}$, meaning $r : U \to ℝ^{q}$ is continuously differentiable on an open neighborhood $U \subseteq ℝ^{\bar{k}}$ of $\beta$ with $\bar{k} \times q$ transposed Jacobian $𝑹(b) := \frac{\partial}{\partial b}r(b)^{\prime}$ and $𝑹 := 𝑹(\beta)$ (differentiability at $\beta$ is indispensable: for $r(b) = \vert b _ {1} - b _ {2}\vert$ when $\beta _ {1} = \beta _ {2}$ and $\mathop{\mathrm{var}}\nolimits(\widehat{\beta} _ {1} - \widehat{\beta} _ {2}) \gt 0$, $\sqrt{n}(\widehat{\theta} - \theta)$ converges to a folded normal $\vert\mathrm{N}(0, \sigma^{2})\vert$ rather than $\mathrm{N}(0, 𝑽 _ {\theta})$; note also that the distributional limit $\mathrm{N}(0, 𝑹^{\prime}𝑽 _ {\beta}𝑹)$ holds without requiring $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$, whereas $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ together with ${\Omega \gt 0}$ ensures $𝑽 _ {\theta} \gt 0$ for Wald inference). *Proof* (cf. van der Vaart (1998, Theorem 3.1)): By `Theorem 11.1`, $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} Z \sim \mathrm{N}(0, 𝑽 _ {\beta})$, so $\Vert\widehat{\beta} - \beta\Vert = O _ {p}(n^{-1/2}) = o _ {p}(1)$. Fix a convex open ball $B(\beta, \delta) \subseteq U$, so $ℙ(\widehat{\beta} \in B(\beta, \delta)) \to 1$. On $\lbrace\widehat{\beta} \in B(\beta, \delta)\rbrace$, applying the scalar Mean Value Theorem to each coordinate $r _ {\ell}$ ($\ell = 1, \dots, q$) gives $r _ {\ell}(\widehat{\beta}) - r _ {\ell}(\beta) = \nabla r _ {\ell}(\widetilde{\beta} _ {n,\ell})^{\prime}(\widehat{\beta} - \beta)$ for $\widetilde{\beta} _ {n,\ell}$ on the line segment between $\beta$ and $\widehat{\beta}$. Since $\Vert\widetilde{\beta} _ {n,\ell} - \beta\Vert \le \Vert\widehat{\beta} - \beta\Vert \xrightarrow{p} 0$ and $\nabla r _ {\ell}$ is continuous at $\beta$, stacking $\widetilde{𝑹} _ {n} := [\nabla r _ {1}(\widetilde{\beta} _ {n,1}), \dots, \nabla r _ {q}(\widetilde{\beta} _ {n,q})]$ yields $\widetilde{𝑹} _ {n} \xrightarrow{p} 𝑹$ by `Theorem 6.6` and $\sqrt{n}(\widehat{\theta} - \theta) = \widetilde{𝑹} _ {n}^{\prime}\sqrt{n}(\widehat{\beta} - \beta) + o _ {p}(1) \xrightarrow{d} 𝑹^{\prime}Z \sim \mathrm{N}(0, 𝑹^{\prime}𝑽 _ {\beta}𝑹)$ by `Theorem 6.7` and `Theorem 5.2` (equivalently via `Theorem 6.8`).

**Note.** The book defers the proof to Exercise 11.7, and Theorem 11.1 (which supplies V_beta) defers its proof to Exercise 11.4; both Exercise 11.4 and Exercise 11.7 are marked UNVERIFIED (exercises posed without solutions). Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 382-382; manuscript p. 312.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L2080-L2203)
