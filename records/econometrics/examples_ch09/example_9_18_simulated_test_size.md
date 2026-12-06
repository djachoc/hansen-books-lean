[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.18 simulated test size)

**Depends on:** Procedure (9.18 Monte Carlo simulation), Definition (9.2 absolute t-statistic), Definition (9.3 asymptotic size)

**Statement.**
Suppose we are interested in the Type I error associated with an asymptotic 5\% two-sided t-test. We would then set $T=\vert\widehat{\theta}-\theta\vert / s(\widehat{\theta})$ and calculate

$$
    \widehat{P}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace, \qquad (9.15)
$$

the percentage of the simulated t-ratios which exceed the asymptotic 5\% critical value.

**Note (addendum).** Mathematical completion: When the finite-sample distribution of $T$ under $F$ has no atom at ${1.96}$, $ℙ _ {F}[T _ {b} \ge 1.96] = ℙ _ {F}[T _ {b} \gt 1.96]$, and using ${1.96}$ in place of $\Phi^{-1}(0.975) \approx 1.959964$ changes the normal limit by only $-4.2 \times 10^{-6}$; if $T$ is discrete with positive mass at the critical value $c$, the indicator in (9.15) should use strict inequality $\mathbb{1}\lbrace T _ {b} \gt c\rbrace$ to match `Definition (9.2 test statistic and critical value)`.

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 782-788; manuscript p. 242.
