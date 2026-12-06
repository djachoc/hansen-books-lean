[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Result (14.8 inversion of t-statistics)

**Depends on:** Definition (14.8 test inversion), Definition (14.3 normal-based interval), Definition (14.3 Student-based interval)

**Regime.** A t-ratio formed from the estimator and its standard error with a normal or Student critical value. No moment condition.

**Delivers.** The claimed correspondence between the simple two-sided intervals and test inversion.

**Statement.**
Thus the conventional “simple” confidence intervals correspond to inversion of t-statistics.

**Referenced equations:**

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.2)
$$

$$
    C=\left[\widehat{\theta}-q _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+q _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.3)
$$

$$
    C=\lbrace\theta \in \Theta: T(\theta) \leq c\rbrace . \qquad (14.4)
$$

**Proof.**
We can now see that the intervals (14.2) and (14.3) are identical to (14.4) for the t-statistic

$$
    T(\theta)=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})}
$$

with critical value $c=Z _ {1-\alpha / 2}$ for (14.2) and $c=q _ {1-\alpha / 2}$ (14.3).

**Note (addendum).** The t-statistic is printed without an absolute value, $T(\theta)=(\widehat{\theta}-\theta)/s(\widehat{\theta})$. With this signed statistic the rule $T(\theta)\leq c$ in (14.4) gives only the one-sided set $\theta\geq\widehat{\theta}-c\thinspace s(\widehat{\theta})$. Read $T(\theta)=\vert\widehat{\theta}-\theta\vert/s(\widehat{\theta})$, for which (14.4) gives the two-sided intervals (14.2) and (14.3).

**Note (addendum).** Mathematical completion: Complementing the absolute-value correction $T(\theta) = \vert\widehat{\theta} - \theta\vert/s(\widehat{\theta})$ in the existing addendum (`hansen_2022_econometrics :: Definition (5.10 symmetric coefficient interval)`; `hansen_2022_econometrics :: Definition (7.13 conventional asymptotic confidence interval)`), exact samplewise set equality between the inverted test set $C = \lbrace\theta \in \Theta : \vert\widehat{\theta} - \theta\vert/s(\widehat{\theta}) \le c\rbrace$ in (14.4) and the closed intervals $[\widehat{\theta} - c\thinspace s(\widehat{\theta}), \thinspace \widehat{\theta} + c\thinspace s(\widehat{\theta})]$ in (14.2) and (14.3) additionally requires: (i) strict positivity $s(\widehat{\theta}) \gt 0$ (on $\lbrace s(\widehat{\theta}) = 0\rbrace$, $\vert\widehat{\theta} - \theta\vert/0$ is undefined whereas (14.2) and (14.3) equal $\lbrace\widehat{\theta}\rbrace$, which matches the cleared-denominator form $\lbrace\theta \in \Theta : \vert\widehat{\theta} - \theta\vert \le c\thinspace s(\widehat{\theta})\rbrace$); (ii) a finite real critical value $c$, which $\alpha \in (0, 1)$ (and $r \gt 0$ in (14.3)) delivers with $c \in (0, \infty)$, although no sign condition on $c$ is needed (for $c \lt 0$ both sets are empty, and for $c = 0$ both equal $\lbrace\widehat{\theta}\rbrace$); and (iii) $\Theta = ℝ$ (or $[\widehat{\theta} - c\thinspace s(\widehat{\theta}), \thinspace \widehat{\theta} + c\thinspace s(\widehat{\theta})] \subseteq \Theta$). Notice two consequences when these structural assumptions change: first, if $\Theta \subsetneq ℝ$ (such as $\Theta = [0, \infty)$ for a variance or $\Theta = [0, 1]$ for a probability, cf. `Exercise 14.5`), (14.4) produces the parameter-space intersection $\Theta \cap [\widehat{\theta} - c\thinspace s(\widehat{\theta}), \thinspace \widehat{\theta} + c\thinspace s(\widehat{\theta})]$ (though intersecting at a true boundary point $\theta _ {0} = 0$ leaves coverage unchanged while non-regular estimators at boundaries require boundary-adapted critical values); second, if the standard error $s(\theta)$ is evaluated *under the null* $\theta$ (for example, score/Lagrange-multiplier $t$-ratio $\vert\widehat{p} - p\vert/\sqrt{p(1 - p)/n} \le c$ in Bernoulli sampling—producing Wilson's (1927) quadratic-root interval contained strictly inside $[0, 1]$—or Fieller's linear-form $t$-ratio in `hansen_2022_econometrics :: Example (9.19 confidence set for a ratio)`), solving $T(\theta) \le c$ in $\theta$ yields an asymmetric or quadratic sublevel set rather than $\widehat{\theta} \pm c\thinspace s(\widehat{\theta})$.

**Note.** The preceding lines identify the statistic and each of the two critical values. Section 14.8 Confidence Intervals by Test Inversion. Source passage: Ch_14/Ch_14.md, lines 265-265; proof lines 257-263; manuscript p. 300.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Wilson, Edwin B. (1927): “Probable inference, the law of succession, and statistical inference,” *Journal of the American Statistical Association*, 22, 209-212. · [DOI 10.1080/01621459.1927.10502953](https://doi.org/10.1080/01621459.1927.10502953)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L294-L301). Also: [`result_14_8_inversion_t_statistics_any_c`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L312-L326), [`result_14_8_inversion_t_statistics_on`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L303-L310)
