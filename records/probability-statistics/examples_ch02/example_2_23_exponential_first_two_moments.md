[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.23 exponential first two moments)

**Depends on:** Example (2.23 exponential MGF), Theorem 2.17

**Statement.**
**Example**: Exponential Distribution. The MGF is $M(t)=(1-\lambda t)^{-1}$. The first moment is

$$
    𝔼[X]=\left.\frac{d}{d t} \frac{1}{1-\lambda t}\right\vert _ {t=0}=\left.\frac{\lambda}{(1-\lambda t)^{2}}\right\vert _ {t=0}=\lambda .
$$

The second moment is

$$
    𝔼\left[X^{2}\right]=\left.\frac{d^{2}}{d t^{2}} \frac{1}{1-\lambda t}\right\vert _ {t=0}=\left.\frac{2 \lambda^{2}}{(1-\lambda t)^{3}}\right\vert _ {t=0}=2 \lambda^{2} .
$$

**Note (addendum).** Mathematical completion: Assumes ${\lambda \gt 0}$, so $M(t) = (1 - \lambda t)^{-1}$ is finite on $(-\infty, 1/\lambda)$ containing the open neighborhood $(-1/\lambda, 1/\lambda)$ of ${0}$ required by Theorem 2.17; more generally, $M^{(m)}(t) = m!\lambda^{m}(1 - \lambda t)^{-(m+1)}$ gives $𝔼[X^{m}] = M^{(m)}(0) = m!\lambda^{m}$ for all integers $m \ge 1$, and Theorem 2.6 recovers $\mathop{\mathrm{var}}\nolimits[X] = 2\lambda^{2} - \lambda^{2} = \lambda^{2}$.

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1205-1215; manuscript p. 49.
