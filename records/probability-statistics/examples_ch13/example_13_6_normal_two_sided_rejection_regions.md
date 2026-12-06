[Probability and Statistics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.6 normal two-sided rejection regions)

**Depends on:** Result (13.6 two-sided critical value), Definition 13.7

**Statement.**
When $G _ {0}(x)=\Phi(x / \sigma)$ the two-sided critical value (13.4) equals $c=\sigma Z _ {1-\alpha / 2}$. For $\alpha=0.05$ this implies $Z _ {1-\alpha / 2}=1.96$. The test accepts $ℍ _ {0}$ if $\vert T\vert \leq c$ and rejects $ℍ _ {0}$ if $\vert T\vert\gt c$.

*[Figure 13.8: image not reproduced; see manuscript p. 281.]*

Figure 13.8: Null Sampling Distribution for a Two-Sided Test

Figure 13.8 illustrates a null sampling distribution and critical region for a two-sided test with 5\% size. The critical region is the union of the two tails of the sampling distribution. Each of the sub-rejection regions has 2.5\% of the probability mass.

Figure 13.9 illustrates the sampling distribution under the alternative. The alternative shown has $\theta _ {1}\gt\theta _ {0}$ so the sampling density is shifted to the right. This means that the distribution under the alternative has very little probability mass for the left rejection region $T\lt-c$ but instead has all probability mass in the right tail. In this case the power of the test is 26\%.

*[Figure 13.9: image not reproduced; see manuscript p. 282.]*

Figure 13.9: Sampling Distribution Under Alternative for a Two-Sided Test

**Referenced equations:**

$$
    c=G _ {0}^{-1}(1-\alpha) . \qquad (13.4)
$$

**Note (printed slip).** The example cites (13.4) for the two-sided critical value. The two-sided quantile is in the unnumbered display immediately preceding the example, and (13.4) gives the one-sided quantile.

**Note (printed slip).** Figures 13.8 and 13.9 label both cutoffs c. The left cutoff in both figures represents −c.

**Note (addendum).** Mathematical completion: Under $T \sim \mathrm{N}(\theta - \theta _ {0}, \sigma^{2})$ with ${\sigma \gt 0}$ and $\alpha \in (0, 1)$, setting $\delta := (\theta - \theta _ {0})/\sigma$, the exact two-sided power function is $\pi _ {2}(\delta) = ℙ[\vert T\vert \gt \sigma Z _ {1-\alpha/2}] = 1 - \Phi(Z _ {1-\alpha/2} - \delta) + \Phi(-Z _ {1-\alpha/2} - \delta)$ (at $\alpha = 0.05$, $Z _ {0.975} \approx 1.95996$, and at ${\delta \approx 1.3130}$ from `Example (13.5 normal power function)` where one-sided power was $37{\char"25}$, two-sided power drops to $1 - \Phi(0.6470) + \Phi(-3.2730) \approx 0.2594 \approx 26{\char"25}$ as in Figure 13.9; compare `hansen_2022_econometrics :: Theorem 9.10`). Notice that $\pi _ {2}$ is even ($\pi _ {2}(-\delta) = \pi _ {2}(\delta){}$) and strictly increasing on $[0, \infty)$ because $\pi _ {2}^{\prime}(\delta) = \phi(Z _ {1-\alpha/2} - \delta) - \phi(Z _ {1-\alpha/2} + \delta) \gt 0$ for all ${\delta \gt 0}$ (since $Z _ {1-\alpha/2} \gt 0$ implies $\vert Z _ {1-\alpha/2} - \delta\vert \lt \vert Z _ {1-\alpha/2} + \delta\vert$), so $\pi _ {2}(\delta) \gt \alpha$ for all ${\delta \ne 0}$ (strict unbiasedness; Lehmann and Romano (2005, Theorem 5.1.1)); moreover, for every ${\delta \gt 0}$, $\pi _ {2}(\delta) \lt 1 - \Phi(Z _ {1-\alpha} - \delta)$ strictly by $\mu$-a.e. uniqueness in `Theorem 13.5`.

**Note.** Section 13.6 Two-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 257-269; manuscript p. 281-282.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X)
