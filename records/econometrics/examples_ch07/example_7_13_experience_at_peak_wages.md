[Econometrics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.13 experience at peak wages)

**Depends on:** Example (7.11 log wage transformations), Definition (7.13 conventional asymptotic confidence interval)

**Statement.**
Experience level which maximizes expected log wages. An 80\% asymptotic confidence interval is $35 \pm 1.28 \times 7=[26,44]$. This is rather imprecise, indicating that the estimates are not very informative regarding this parameter.

**Note (addendum).** Mathematical completion: At nominal level $1 - \alpha = 0.80$ ($\alpha = 0.20$), $c = \Phi^{-1}(0.90) \approx 1.28155$ gives $35.2 \pm 1.28155 \times 7.0 = [26.2, 44.2]$ (reported as $[26, 44]$ from unrounded inputs). Because $\theta _ {3} = -50\beta _ {2}/\beta _ {3}$ is a nonlinear ratio whose denominator has modest $t$-ratio $\vert\widehat{\beta} _ {3}\vert/s(\widehat{\beta} _ {3}) \approx 0.022/0.012 \approx 1.83$, the symmetric delta-method interval can differ substantially in finite samples from Fieller's exact linear-combination inversion set $\lbrace\theta \in ℝ : \vert50\widehat{\beta} _ {2} + \theta\widehat{\beta} _ {3}\vert \le c\thinspace s(50\widehat{\beta} _ {2} + \theta\widehat{\beta} _ {3})\rbrace$ (Fieller (1954)), which avoids dividing by $\widehat{\beta} _ {3}$ and becomes unbounded whenever $\vert\widehat{\beta} _ {3}\vert/s(\widehat{\beta} _ {3}) \le c$.

**Note.** This is the third interval from the log wage regression for married Black women introduced in Section 7.11. Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 990-990; manuscript p. 182.

**Note (references).** (1) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x)
