[Econometrics: records](../README.md) / [`ch08`](README.md)

### Assumption 8.2

**Depends on:** Definition (8.5 minimum distance estimator)

**Statement.**
**Assumption 8.2** $\widehat{𝑾} \underset{p}{\longrightarrow} 𝑾\gt0$.

**Note (addendum).** Mathematical completion: Formally, $\widehat{𝑾} = \widehat{𝑾} _ {n} \in ℝ^{k \times k}$ is a sequence of Borel-measurable symmetric random matrices converging entrywise in probability (`Definition 6.1`) to a deterministic symmetric positive definite matrix $𝑾 \gt 0$ ($\lambda _ {\min}(𝑾) \gt 0$). By Weyl's eigenvalue perturbation inequality $\vert\lambda _ {\min}(\widehat{𝑾} _ {n}) - \lambda _ {\min}(𝑾)\vert \le \Vert\widehat{𝑾} _ {n} - 𝑾\Vert _ {\mathrm{op}}$, the positive definite cone is open in the space of symmetric $k \times k$ matrices, so `Assumption 8.2` automatically implies $ℙ(\widehat{𝑾} _ {n} \gt 0) \to 1$ (permitting $\widehat{𝑾} _ {n}$ to be singular on an event of probability $o(1)$, where $\widetilde{\beta} _ {\mathrm{md}}$ may be completed measurably without affecting asymptotic limits) and $\widehat{𝑾} _ {n}^{-1} \xrightarrow{p} 𝑾^{-1} \gt 0$ by `Theorem 6.6`.

**Note.** Section 8.6 Asymptotic Distribution. Source passage: Ch_08/Ch_08.md, lines 398-398; manuscript p. 204.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L71-L80)
