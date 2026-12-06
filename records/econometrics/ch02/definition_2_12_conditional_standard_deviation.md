[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.12 conditional standard deviation)

**Depends on:** Definition 2.1

**Statement.**
The variance of $Y$ is in a different unit of measurement than $Y$. To convert the variance to the same unit of measure we define the **conditional standard deviation** as its square root $\sigma(x)=\sqrt{\sigma^{2}(x)}$.

**Note (addendum).** Mathematical completion: Because $\sigma^{2}(x) = 𝔼[e^{2} \mid X = x]$ is determined only $ℙ _ {X}$-almost everywhere (`Theorem 2.13`), select a nonnegative Borel representative $\tilde{\sigma}^{2}(x) := \max(\sigma^{2}(x), 0) \ge 0$ on $ℝ^{k}$ (agreeing with $\sigma^{2}(x)$ $ℙ _ {X}$-a.e. since $ℙ[\sigma^{2}(X) \lt 0] = 0$) so that $\sigma(x) = \sqrt{\tilde{\sigma}^{2}(x)} \in [0, \infty)$ is real-valued and Borel-measurable everywhere on $ℝ^{k}$, with $\sigma(X) \in L^{2}(ℙ)$.

**Note.** Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 576-576; manuscript p. 26.
