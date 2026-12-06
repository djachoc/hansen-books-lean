[Econometrics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.6

**Depends on:** Assumption 8.1, Assumption 8.2, Definition (8.5 minimum distance estimator), Exercise 8.11, Assumption 7.1

**Regime.** i.i.d. observations, finite second moments of outcome and regressors, positive definite regressor second moment and limiting weight, valid full-rank restrictions, inherited: Assumptions 7.1, 8.1, 8.2

**Delivers.** Consistency of the minimum distance estimator for the population coefficient.

**Statement.**
**Theorem 8.6 Consistency**
Under Assumptions 7.1, 8.1, and 8.2, $\widetilde{\beta} _ {\mathrm{md}} \xrightarrow[p]{ } \beta$ as $n \rightarrow \infty$.

**Proof.** Not proved in source. The book says: "For a proof see Exercise 8.11."

**Note (addendum).** Mathematical completion (omitted proof of `Theorem 8.6` and necessity of $𝑾 \gt 0$): Assume `Assumption 7.1`, `Assumption 8.1`, and `Assumption 8.2` (with symmetric $\widehat{𝑾}$). Both `Assumption 8.1` and strict positive definiteness $𝑾 \gt 0$ are essential: if $𝑹^{\prime}\beta = 𝒄^{\ast} \ne 𝒄$, $\widetilde{\beta} _ {\mathrm{md}}$ converges to $\beta _ {\mathrm{md}}^{\ast} \ne \beta$ in (8.38); and if $𝑾 \gt 0$ is weakened to $𝑾 \ge 0$, even when $\widehat{𝑾} _ {n} \gt 0$ holds for every finite $n$ and $𝑹^{\prime}\beta = 𝒄$ is true, consistency can fail—for $k = 2, q = 1$, $𝑹 = (1, 0)^{\prime}$ ($\beta _ {1} = c$), and $\widehat{𝑾} _ {n} = \bigl[\substack{1\cr n^{-3/4}}\mkern4mu \substack{n^{-3/4}\cr 2n^{-3/2}}\bigr] \gt 0$ ($\det\widehat{𝑾} _ {n} = n^{-3/2} \gt 0$, $\widehat{𝑾} _ {n} \to \mathop{\mathrm{diag}}\nolimits(1, 0) \ge 0$), (8.23) gives $\widetilde{\beta} _ {\mathrm{md},2} - \beta _ {2} = (\widehat{\beta} _ {2} - \beta _ {2}) + \frac{1}{2}n^{3/4}(\widehat{\beta} _ {1} - \beta _ {1})$, which diverges in probability whenever $\mathop{\mathrm{avar}}\nolimits[\widehat{\beta} _ {1}] \gt 0$. *Proof*: By `Theorem 7.1`, `Assumption 7.1` implies $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) \to 1$ and $\widehat{\beta} \xrightarrow{p} \beta$. By `Assumption 8.2` ($\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$) and `Assumption 8.1` ($\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$), $𝑾^{-1} \gt 0$ and $𝑹^{\prime}𝑾^{-1}𝑹 \gt 0$ are invertible (`Theorem A.4`), so $g(𝑴, b) := b - 𝑴^{-1}𝑹(𝑹^{\prime}𝑴^{-1}𝑹)^{-1}(𝑹^{\prime}b - 𝒄)$ is defined and continuous on the open set $\lbrace 𝑴 = 𝑴^{\prime} \gt 0\rbrace \times ℝ^{k}$ containing $(𝑾, \beta)$. Applying the Continuous Mapping Theorem (`Theorem 6.6`) to (8.23) and using $𝑹^{\prime}\beta - 𝒄 = 0$ yields $\widetilde{\beta} _ {\mathrm{md}} = g(\widehat{𝑾}, \widehat{\beta}) \xrightarrow{p} g(𝑾, \beta) = \beta - 𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}(0) = \beta$.

**Note.** The book defers the proof to Exercise 8.11, which is marked UNVERIFIED (an exercise posed without a solution). Section 8.6 Asymptotic Distribution. Source passage: Ch_08/Ch_08.md, lines 400-401; manuscript p. 204.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L493-L509)
