[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.10 double exponential moments)

**Depends on:** Definition (3.10 double exponential distribution)

**Regime.** One double exponential variable with ${\lambda\gt0}$.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{aligned}
    𝔼[X] & =0 \cr
    \mathop{\mathrm{var}}\nolimits[X] & =2 \lambda^{2} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of double exponential moments and MGF): For ${\lambda \gt 0}$ and real $p \gt -1$, evenness of $\vert x\vert^{p}f(x \mid \lambda)$ and `Result (3.9 exponential moments)` give $𝔼[\vert X\vert^{p}] = 2\int _ {0}^{\infty} x^{p}\frac{1}{2\lambda}e^{-x/\lambda}\thinspace dx = \int _ {0}^{\infty} x^{p}\lambda^{-1}e^{-x/\lambda}\thinspace dx = \lambda^{p}\Gamma(p+1) \lt \infty$ ($k!\thinspace\lambda^{k}$ for integers $k \ge 0$). Because $𝔼\vert X\vert = \lambda \lt \infty$ and $f(\cdot \mid \lambda)$ is symmetric about ${0}$, Theorem 2.16 gives $𝔼[X] = 0$; taking $k = 2$ and $k = 4$ gives $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[X^{2}] = 2!\thinspace\lambda^{2} = 2\lambda^{2}$ and kurtosis $𝔼[X^{4}]/(\mathop{\mathrm{var}}\nolimits[X])^{2} = 24\lambda^{4}/(4\lambda^{4}) = 6$ (excess kurtosis ${3}$). By Definition 2.21, splitting $M _ {X}(t) = \frac{1}{2\lambda}\int _ {-\infty}^{0} e^{x(t + 1/\lambda)}\thinspace dx + \frac{1}{2\lambda}\int _ {0}^{\infty} e^{-x(1/\lambda - t)}\thinspace dx$ shows that both half-line integrals converge simultaneously if and only if $t + 1/\lambda \gt 0$ and $1/\lambda - t \gt 0$, i.e., $\vert t\vert \lt 1/\lambda$, yielding $M _ {X}(t) = \frac{1}{2(1 + \lambda t)} + \frac{1}{2(1 - \lambda t)} = \frac{1}{1 - \lambda^{2}t^{2}}$ for $\vert t\vert \lt 1/\lambda$ and $M _ {X}(t) = +\infty$ for $\vert t\vert \ge 1/\lambda$ (while Definition 2.22 gives $C _ {X}(t) = (1 + \lambda^{2}t^{2})^{-1}$ for all $t \in ℝ$).

**Note.** Section 3.10 Double Exponential Distribution. Source passage: Ch_03/Ch_03.md, lines 236-241; manuscript p. 60.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L292-L374). Also: [`result_3_10_double_exponential_moments_hasLaw`](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L376-L384)
