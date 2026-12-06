[Econometrics: records](../README.md) / [`examples_ch05`](README.md)

### Example (5.12 interpreting and computing p-values)

**Depends on:** Definition (5.12 p-value), Definition (5.12 two-sided t test), Theorem 5.8

**Statement.**
Thus a p-value of 0.07 might be interpreted as "nearly significant", 0.05 as "borderline significant", and 0.001 as "highly significant".
In the context of the normal regression model the p-value of a t-statistic $\vert T\vert$ is $p=2\left(1-F _ {n-k}(\vert T\vert)\right)$ where $F _ {n-k}$ is the $t _ {n-k}$ CDF. For example, in MATLAB the calculation is `2*(1-tcdf(abs(t),n-k))`. In Stata, the default is that for any estimated regression, t-statistics for each estimated coefficient are reported along with their p-values calculated using this same formula. These t-statistics test the hypotheses that each coefficient is zero.

**Note (addendum).** Mathematical completion: To verify that $p = 2(1 - F _ {n-k}(\vert T\vert))$ instantiates `Definition (5.12 p-value)` ($p = 1 - G(S)$ for rejection rule $S \gt c$), set $S = \vert T\vert \ge 0$; under $ℍ _ {0}$ (`Theorem 5.8`, assuming $n \gt k \ge 1$, $\sigma^{2} \gt 0$, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$), $T \sim t _ {n-k}$ has continuous symmetric CDF $F _ {n-k}(-u) = 1 - F _ {n-k}(u)$, so for every $u \ge 0$ the null CDF of $S = \vert T\vert$ is $G(u) = ℙ _ {ℍ _ {0}}(-u \le T \le u) = F _ {n-k}(u) - F _ {n-k}(-u) = 2F _ {n-k}(u) - 1$, whence $p = 1 - G(\vert T\vert) = 2(1 - F _ {n-k}(\vert T\vert)) = 2F _ {n-k}(-\vert T\vert) \sim \mathrm{Uniform}(0, 1)$ under $ℍ _ {0}$.

**Note.** Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 580-581; manuscript p. 151.
