[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Result (14.10 uniform Student interval under normal sampling)

**Depends on:** Definition 14.7, Result (14.4 exact interval for a normal mean)

**Regime.** Normal sampling over the class of normal distributions. The Student interval is the sample-mean interval with n minus one degrees of freedom.

**Delivers.** Uniform nominal coverage of the Student interval over the normal sampling model.

**Statement.**
Thus (14.3) is a uniform confidence interval.

**Referenced equations:**

$$
    C=\left[\widehat{\theta}-q _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+q _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.3)
$$

**Proof.**
In the case of the normal sampling model the coverage probability of the student interval (14.3) is exact for all distributions.

**Note (addendum).** Mathematical completion: Requires sample size $n \ge 2$, degrees of freedom $r = n - 1$ in (14.3), $\alpha \in (0, 1)$, and the non-degenerate i.i.d. normal model class $ℱ = \lbrace\mathrm{N}(\mu, \sigma^{2}) : \mu \in ℝ, \thinspace \sigma^{2} \gt 0\rbrace$ (`hansen_2022_econometrics :: Theorem 5.9`). Because $T = \sqrt{n}(\bar{X} _ {n} - \mu)/s = [\sqrt{n}(\bar{X} _ {n} - \mu)/\sigma]/[s/\sigma]$ is invariant to affine location-scale transformations $X _ {i} = \mu + \sigma Z _ {i}$ ($Z _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, ${\sigma \gt 0}$), $T \sim t _ {n-1}$ (`Theorem 6.13`) is an exact distribution-free pivot across $(\mu, \sigma^{2}) \in ℝ \times (0, \infty)$, so `Result (14.4 exact interval for a normal mean)` gives $ℙ _ {F}^{(n)}[\mu \in C] = 1 - \alpha$ identically for every $F \in ℱ$ and hence $\inf _ {F \in ℱ} ℙ _ {F}^{(n)}[\mu \in C] = 1 - \alpha$ at every finite $n \ge 2$ (`Definition 14.7`, and therefore also `Definition 14.9`). (If degenerate point-mass laws $\sigma^{2} = 0$ are adjoined to $ℱ$, the proof's claim of exact coverage $1 - \alpha$ at *every* distribution fails at $\sigma^{2} = 0$ because $C = [\mu, \mu]$ covers $\mu$ with probability $1 \gt 1 - \alpha$, although the uniform coverage infimum $\min(1 - \alpha, 1) = 1 - \alpha$ remains unchanged.)

**Note.** The preceding sentence gives the reason for uniformity. The exact coverage calculation in Section 14.4 holds throughout the normal model. Section 14.10 Uniform Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 322-322; proof lines 321-321; manuscript p. 302.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L382-L409). Also: [`result_14_10_uniform_student_interval_normal`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L328-L380)
