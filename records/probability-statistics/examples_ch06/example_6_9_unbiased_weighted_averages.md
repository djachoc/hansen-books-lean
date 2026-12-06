[Probability and Statistics: records](../README.md) / [`examples_ch06`](README.md)

### Example (6.9 unbiased weighted averages)

**Depends on:** Definition 6.9, Definition (6.9 population mean and variance)

**Statement.**
The sample mean is not the only unbiased estimator. For example, $X _ {1}$ (the first observation) satisfies $𝔼\left[X _ {1}\right]=\mu$ so it is also unbiased.
In general, any weighted average

$$
    \frac{\sum _ {i=1}^{n} w _ {i} X _ {i}}{\sum _ {i=1}^{n} w _ {i}}
$$

with $w _ {i} \geq 0$ is unbiased for $\mu$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$, $𝔼\vert X\vert \lt \infty$, deterministic constants $w _ {1}, \dots, w _ {n} \in ℝ$ (not random data-dependent weights), and $\sum _ {i=1}^{n}w _ {i} \ne 0$ so the denominator is nonzero (the stated condition $w _ {i} \ge 0$ alone fails when $w _ {1} = \dots = w _ {n} = 0$, giving ${0}/0$; conversely, signed deterministic weights also yield an unbiased estimator whenever $\sum _ {i=1}^{n}w _ {i} \ne 0$).

**Note.** Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 307-314; manuscript p. 136.
