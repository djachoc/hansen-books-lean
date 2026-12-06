[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.4 ratio of means)

**Depends on:** Result (11.4 smooth function inference), Example (11.2 wage and education means)

**Statement.**
**Example**: Ratio of Means. Take a pair of random variables $(Y, X)$ with means $\left(\mu _ {Y}, \mu _ {X}\right)$. If $\mu _ {X}\gt0$ the ratio of their means is

$$
    \beta=\frac{\mu _ {Y}}{\mu _ {X}} .
$$

In this case $h\left(\mu _ {Y}, \mu _ {X}\right)=\mu _ {Y} / \mu _ {X}$. The plug-in-estimator equals

$$
    \begin{aligned}
    \widehat{\mu} _ {Y} & =\bar{Y} _ {n} \cr
    \widehat{\mu} _ {X} & =\bar{X} _ {n} \cr
    \widehat{\beta} & =\frac{\widehat{\mu} _ {Y}}{\widehat{\mu} _ {X}} .
    \end{aligned}
$$

We calculate

$$
    𝑯(u)=\binom{\frac{\partial}{\partial u _ {1}} \frac{u _ {1}}{u _ {2}}}{\frac{\partial}{\partial u _ {2}} \frac{u _ {1}}{u _ {2}}}=\binom{\frac{1}{u _ {2}}}{-\frac{u _ {1}}{u _ {2}^{2}}} .
$$

Evaluated at the true values this is

$$
    𝑯=\binom{\frac{1}{\mu _ {X}}}{-\frac{\mu _ {Y}}{\mu _ {X}^{2}}} .
$$

Notice that

$$
    𝑽 _ {Y, X}=\left(\begin{array}{cc}
    \sigma _ {Y}^{2} & \sigma _ {Y X} \cr
    \sigma _ {Y X} & \sigma _ {X}^{2}
    \end{array}\right) .
$$

The asymptotic variance of $\widehat{\beta}$ is therefore

$$
    V _ {\beta}=𝑯^{\prime} 𝑽 _ {Y, X} 𝑯=\frac{\sigma _ {Y}^{2}}{\mu _ {X}^{2}}-2 \frac{\sigma _ {Y X} \mu _ {Y}}{\mu _ {X}^{3}}+\frac{\sigma _ {X}^{2} \mu _ {Y}^{2}}{\mu _ {X}^{4}} .
$$

An estimator is

$$
    \widehat{V} _ {\beta}=\frac{s _ {Y}^{2}}{\widehat{\mu} _ {X}^{2}}-2 \frac{s _ {X Y} \widehat{\mu} _ {Y}}{\widehat{\mu} _ {X}^{3}}+\frac{s _ {X}^{2} \widehat{\mu} _ {Y}^{2}}{\widehat{\mu} _ {X}^{4}} .
$$

For example, let $\beta$ be the ratio of the mean wage to mean years of education. The sample estimate is $\widehat{\beta}=31.9 / 14.0=2.23$. The estimated variance is

$$
    \widehat{V} _ {\beta}=\frac{834}{14^{2}}-2 \frac{35 \times 31.9}{14^{3}}+\frac{7.2 \times 31.9^{2}}{14^{4}}=3.6 .
$$

The standard error is

$$
    s(\widehat{\beta})=\sqrt{\frac{\widehat{V} _ {\beta}}{n}}=\sqrt{\frac{3.6}{529}}=0.08 .
$$

**Note (printed slip).** The wage-to-education ratio is printed as β̂ = 31.9 / 14.0 = 2.23; the displayed quotient equals approximately 2.28.

**Note (addendum).** Mathematical completion: Requires i.i.d. pairs $(Y _ {i}, X _ {i})$ ($n \ge 2$) with $𝔼[Y^{2}] \lt \infty$, $𝔼[X^{2}] \lt \infty$, and $\mu _ {X} \ne 0$ ($h(u _ {1}, u _ {2}) = u _ {1}/u _ {2}$ is $C^{\infty}$ on the open set $\lbrace u \in ℝ^{2} : u _ {2} \ne 0\rbrace$, so $\mu _ {X} \gt 0$ relaxes to $\mu _ {X} \ne 0$). In finite samples $\widehat{\mu} _ {X} = \bar{X} _ {n}$ can vanish with positive probability (so $𝔼\vert\widehat{\beta}\vert$ need not exist, e.g. under bivariate Gaussian $(Y, X)$ by Theorem 5.24), whereas $ℙ[\bar{X} _ {n} \ne 0] \to 1$ by Theorem 7.4 since $\mu _ {X} \ne 0$, justifying `Result (11.4 smooth function inference)` (whereas if $\mu _ {X} = 0$, $\widehat{\beta}$ converges to a non-Gaussian Cauchy-type ratio as in `hansen_2022_econometrics :: Result (12.35 asymptotic distribution of IV and t-statistic under identification failure)`). Note also the influence-function identity $V _ {\beta} = \mu _ {X}^{-2}\mathop{\mathrm{var}}\nolimits[Y - \beta X] \ge 0$ and its sample counterpart $\widehat{V} _ {\beta} = \widehat{\mu} _ {X}^{-2}\frac{1}{n-1}\sum _ {i=1}^{n}((Y _ {i} - \bar{Y} _ {n}) - \widehat{\beta}(X _ {i} - \bar{X} _ {n}))^{2} \ge 0$ on $\lbrace\widehat{\mu} _ {X} \ne 0\rbrace$ (matching the scalar indirect least squares / Wald ratio in `hansen_2022_econometrics :: Definition (12.11 Wald estimator)`).

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 196-255; manuscript p. 228-229.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
