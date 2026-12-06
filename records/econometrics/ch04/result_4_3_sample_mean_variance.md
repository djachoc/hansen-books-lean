[Econometrics: records](../README.md) / [`ch04`](README.md)

### Result (4.3 sample mean variance)

**Depends on:** Assumption 4.1, Definition (4.3 intercept-only regression)

**Regime.** i.i.d. observations with common variance in the intercept-only model; inherited: Assumption 4.1.

**Delivers.** Variance of the sample mean equals the population variance divided by sample size.

**Statement.**
We have shown that $\mathop{\mathrm{var}}\nolimits[\bar{Y}]=\frac{1}{n} \sigma^{2}$. This is the familiar formula for the variance of the sample mean.

**Proof.**
We next calculate the variance of the estimator $\bar{Y}$ under Assumption 4.1. Making the substitution $Y _ {i}=\mu+e _ {i}$ we find

$$
    \bar{Y}-\mu=\frac{1}{n} \sum _ {i=1}^{n} e _ {i} .
$$

Then

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[\bar{Y}] & =𝔼\left[(\bar{Y}-\mu)^{2}\right] \cr
    & =𝔼\left[\left(\frac{1}{n} \sum _ {i=1}^{n} e _ {i}\right)\left(\frac{1}{n} \sum _ {j=1}^{n} e _ {j}\right)\right] \cr
    & =\frac{1}{n^{2}} \sum _ {i=1}^{n} \sum _ {j=1}^{n} 𝔼\left[e _ {i} e _ {j}\right] \cr
    & =\frac{1}{n^{2}} \sum _ {i=1}^{n} \sigma^{2} \cr
    & =\frac{1}{n} \sigma^{2} .
    \end{aligned}
$$

The second-to-last inequality is because $𝔼\left[e _ {i} e _ {j}\right]=\sigma^{2}$ for $i=j$ yet $𝔼\left[e _ {i} e _ {j}\right]=0$ for $i \neq j$ due to independence.

**Note (printed slip).** The sentence after the variance calculation refers to “the second-to-last inequality”. The display contains only equalities; the step meant is the second-to-last equality, where the double sum of E[e_i e_j] reduces to the single sum of σ².

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and $Y _ {1}, \dots, Y _ {n} \in L^{2}(ℙ)$ ($𝔼[Y _ {i}^{2}] \lt \infty$, so $\mu = 𝔼[Y _ {i}] \in ℝ$, $\sigma^{2} := 𝔼[e _ {i}^{2}] = \mathop{\mathrm{var}}\nolimits[Y _ {i}] \lt \infty$, and $\vert e _ {i}e _ {j}\vert \le \frac{1}{2}(e _ {i}^{2} + e _ {j}^{2}) \in L^{1}(ℙ){}$) with pairwise uncorrelated centered errors $𝔼[e _ {i}e _ {j}] = 0$ for all $i \ne j$ (`hansen_2022_probabilitystatistics :: Theorem 6.3`). Under `Assumption 4.1`, mutual independence of $Y _ {i}$ and $Y _ {j}$ ($i \ne j$) implies independence of $e _ {i} = Y _ {i} - \mu$ and $e _ {j} = Y _ {j} - \mu$, whence $𝔼[e _ {i}e _ {j}] = 𝔼[e _ {i}]𝔼[e _ {j}] = 0 \cdot 0 = 0$. Neither hypothesis can be dropped: if $Y _ {i} \stackrel{\mathrm{i.i.d.}}{\sim} t _ {2}$ ($𝔼[Y _ {i}] = 0$ but $𝔼[Y _ {i}^{2}] = +\infty$), then $\mathop{\mathrm{var}}\nolimits[\bar{Y}] = +\infty$; if $Y _ {1} = \dots = Y _ {n}$ with $\sigma^{2} \gt 0$ ($n \ge 2$), then $\mathop{\mathrm{var}}\nolimits[\bar{Y}] = \sigma^{2} \ne \sigma^{2}/n$.

**Note.** The calculation before the concluding paragraph expands the centered mean into a double sum. Section 4.3 Sample Mean. Source passage: Ch_04/Ch_04.md, lines 69-69; proof lines 49-67; manuscript p. 99.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L319-L333). Also: [`result_4_3_sample_mean_variance_uncorrelated`](../../../lean/Hansen_METRICS/Ch04/FiniteSampleAndGaussMarkov.lean#L335-L349)
