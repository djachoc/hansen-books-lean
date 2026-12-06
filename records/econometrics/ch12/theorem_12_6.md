[Econometrics: records](../README.md) / [`ch12`](README.md)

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
