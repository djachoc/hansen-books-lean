[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.18 simulated estimation errors)

**Depends on:** Procedure (9.18 Monte Carlo simulation)

**Statement.**
Suppose we are interested in the bias, mean-squared error (MSE), and/or variance of the distribution of $\widehat{\theta}-\theta$. We then set $T=\widehat{\theta}-\theta$, run the above experiment, and calculate

$$
    \begin{aligned}
    \widehat{\mathop{\mathrm{bias}}\nolimits}[\widehat{\theta}] & =\frac{1}{B} \sum _ {b=1}^{B} T _ {b}=\frac{1}{B} \sum _ {b=1}^{B} \widehat{\theta} _ {b}-\theta \cr
    \widehat{\mathop{\mathrm{mse}}\nolimits}[\widehat{\theta}] & =\frac{1}{B} \sum _ {b=1}^{B}\left(T _ {b}\right)^{2}=\frac{1}{B} \sum _ {b=1}^{B}\left(\widehat{\theta} _ {b}-\theta\right)^{2} \cr
    \widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\theta}] & =\widehat{\mathop{\mathrm{mse}}\nolimits}[\widehat{\theta}]-(\widehat{\mathop{\mathrm{bias}}\nolimits}[\hat{\theta}])^{2}
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $𝔼 _ {F}[\widehat{\theta}^{2}] \lt \infty$ so $\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}]$, $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]$, and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$ are finite, i.i.d. replication draws $T _ {1}, \dots, T _ {B}$ give exact unbiasedness $𝔼[\widehat{\mathop{\mathrm{bias}}\nolimits}[\widehat{\theta}]] = \mathop{\mathrm{bias}}\nolimits[\widehat{\theta}]$ and $𝔼[\widehat{\mathop{\mathrm{mse}}\nolimits}[\widehat{\theta}]] = \mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]$, whereas the plug-in variance $\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\theta}] = \frac{1}{B}\sum _ {b=1}^{B}(\widehat{\theta} _ {b} - \bar{\theta} _ {B})^{2} \ge 0$ satisfies $𝔼[\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\theta}]] = \frac{B - 1}{B}\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$ (`hansen_2022_probabilitystatistics :: Theorem 6.8`), so multiplying by $\frac{B}{B - 1}$ ($B \ge 2$) yields the unbiased variance estimator (`hansen_2022_probabilitystatistics :: Theorem 6.9`).

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 772-780; manuscript p. 242.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
