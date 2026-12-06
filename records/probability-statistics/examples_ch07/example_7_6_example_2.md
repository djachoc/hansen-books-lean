[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.6 Example 2)

**Depends on:** none

**Statement.**
**Example 2:** Assume the observations are independent but have different variances. Suppose that $\mathop{\mathrm{var}}\nolimits\left[X _ {i}\right]=$ 1 for $i \leq n / 2$ and $\mathop{\mathrm{var}}\nolimits\left[X _ {i}\right]=n$ for $i\gt n / 2$. (Thus half of the observations have a much larger variance than the other half.) Then $\mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {n}\right]=\left(n / 2+n^{2} / 2\right) / n^{2} \rightarrow 1 / 2$ does not converge to zero. $\bar{X} _ {n}$ does not converge in probability.

This example shows the importance of the "identical distribution" assumption. With sufficient heterogeneity the WLLN can fail.

**Note (addendum).** The example concludes that the sample mean “does not converge in probability” from the fact that its variance tends to 1/2. A variance that does not vanish shows that the variance criterion (Theorem 7.2) cannot be applied; by itself it does not rule out convergence in probability.

**Note (addendum).** Mathematical completion: Because the cutoff $i \le n / 2$ depends on $n$, the specification defines a triangular array $(X _ {n,i}) _ {1 \le i \le n}$ of row-wise independent random variables with $\mathop{\mathrm{var}}\nolimits[X _ {n,i}] = 1$ for $1 \le i \le \lfloor n / 2 \rfloor$ and $\mathop{\mathrm{var}}\nolimits[X _ {n,i}] = n$ for $\lfloor n / 2 \rfloor \lt i \le n$, giving $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = (\lfloor n / 2 \rfloor + n\lceil n / 2 \rceil) / n^{2} \to 1 / 2$ for both even and odd $n$ (violating the uncorrelated $L^{2}$-WLLN variance condition $n^{-2}\sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits[X _ {n,i}] \to 0$ of Davidson (1994, Theorem 19.1)). To exhibit genuine non-convergence under this variance schedule, take independent $X _ {n,i} \sim \mathrm{N}(0, 1)$ for $i \le \lfloor n / 2 \rfloor$ and $X _ {n,i} \sim \mathrm{N}(0, n)$ for $i \gt \lfloor n / 2 \rfloor$: then $\bar{X} _ {n} \sim \mathrm{N}(0, v _ {n})$ with $v _ {n} \to 1 / 2$, so $\limsup _ {n \to \infty} ℙ[\vert\bar{X} _ {n} - c\vert \le \delta] \le ℙ[\vert\mathrm{N}(0, 1/2)\vert \le \delta] \lt 1$ for every $c \in ℝ$ and ${\delta \gt 0}$ (likewise for the single sequence $X _ {i} \sim \mathrm{N}(0, 2i)$ independently, where $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = 1 + 1/n \to 1$). Conversely, to confirm that $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] \to 1 / 2$ alone does not preclude convergence in probability, keep $ℙ[X _ {n,i} = \pm 1] = 1/2$ for $i \le \lfloor n / 2 \rfloor$ and set $ℙ[X _ {n,i} = \pm n^{3/2}] = 1 / (2n^{2})$, $ℙ[X _ {n,i} = 0] = 1 - 1 / n^{2}$ for $i \gt \lfloor n / 2 \rfloor$: then $𝔼[X _ {n,i}] = 0$ and $\mathop{\mathrm{var}}\nolimits[X _ {n,i}] = n$, yet $ℙ[\exists i \gt \lfloor n / 2 \rfloor : X _ {n,i} \ne 0] \le \lceil n / 2 \rceil / n^{2} \to 0$, so $\bar{X} _ {n} \xrightarrow{p} 0$ despite $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] \to 1 / 2$.

**Note.** Section 7.6 Counter-Examples. Source passage: Ch_07/Ch_07.md, lines 177-179; manuscript p. 153.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
