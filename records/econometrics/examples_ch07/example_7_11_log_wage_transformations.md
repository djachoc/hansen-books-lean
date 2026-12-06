[Econometrics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.11 log wage transformations)

**Depends on:** Definition (7.11 asymptotic standard error), Definition (7.10 asymptotic covariance matrix estimator)

**Statement.**
We illustrate using the log wage regression

$$
    \log (\mathit{wage})=\beta _ {1} \mathit{education}+\beta _ {2} \mathit{experience}+\beta _ {3} \mathit{experience}^{2} / 100+\beta _ {4}+e .
$$

Consider the following three parameters of interest.

1. Percentage return to education:

$$
    \theta _ {1}=100 \beta _ {1}
$$

(100 times the partial derivative of the conditional expectation of log(wage) with respect to education.)

2. Percentage return to experience for individuals with 10 years of experience:

$$
    \theta _ {2}=100 \beta _ {2}+20 \beta _ {3}
$$

(100 times the partial derivative of the conditional expectation of log wages with respect to experience, evaluated at experience $=10$.)

3. Experience level which maximizes expected log wages:

$$
    \theta _ {3}=-50 \beta _ {2} / \beta _ {3}
$$

(The level of experience at which the partial derivative of the conditional expectation of log(wage) with respect to experience equals 0.)

The ${4 \times 1}$ vector $𝑹$ for these three parameters is

$$
    𝑹=\left(\begin{array}{c}
    100 \cr
    0 \cr
    0 \cr
    0
    \end{array}\right), \quad\left(\begin{array}{c}
    0 \cr
    100 \cr
    20 \cr
    0
    \end{array}\right), \quad\left(\begin{array}{c}
    0 \cr
    -50 / \beta _ {3} \cr
    50 \beta _ {2} / \beta _ {3}^{2} \cr
    0
    \end{array}\right),
$$

respectively.

We use the subsample of married Black women (all experience levels) which has 982 observations. The point estimates and standard errors are

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.008)}{0.118} \mathit{education}+\underset{(0.006)}{0.016} \mathit{experience}- \underset{(0.012)}{0.022} \mathit{experience}^{2} / 100+\underset{(0.157)}{0.947} . \qquad (7.31)
$$

The standard errors are the square roots of the HC2 covariance matrix estimate

$$
    \overline{𝑽} _ {\widehat{\beta}}=\left(\begin{array}{cccc}
    0.632 & 0.131 & -0.143 & -11.1 \cr
    0.131 & 0.390 & -0.731 & -6.25 \cr
    -0.143 & -0.731 & 1.48 & 9.43 \cr
    -11.1 & -6.25 & 9.43 & 246
    \end{array}\right) \times 10^{-4} . \qquad (7.32)
$$

We calculate that

$$
    \begin{gathered}
    \widehat{\theta} _ {1}=100 \widehat{\beta} _ {1}=100 \times 0.118=11.8 \cr
    s\left(\widehat{\theta} _ {1}\right)=\sqrt{100^{2} \times 0.632 \times 10^{-4}}=0.8 \cr
    \widehat{\theta} _ {2}=100 \widehat{\beta} _ {2}+20 \widehat{\beta} _ {3}=100 \times 0.016-20 \times 0.022=1.16 \cr
    s\left(\widehat{\theta} _ {2}\right)=\sqrt{\left(\begin{array}{ll}
    100 & 20
    \end{array}\right)\left(\begin{array}{cc}
    0.390 & -0.731 \cr
    -0.731 & 1.48
    \end{array}\right)\binom{100}{20} \times 10^{-4}}=0.55 \cr
    \widehat{\theta} _ {3}=-50 \widehat{\beta} _ {2} / \widehat{\beta} _ {3}=50 \times 0.016 / 0.022=35.2 \cr
    s\left(\widehat{\theta} _ {3}\right)=\sqrt{\left(\begin{array}{lll}
    -50 / \widehat{\beta} _ {3} & 50 \widehat{\beta} _ {2} / \widehat{\beta} _ {3}^{2}
    \end{array}\right)\left(\begin{array}{cc}
    0.390 & -0.731 \cr
    -0.731 & 1.48
    \end{array}\right)\binom{-50 / \widehat{\beta} _ {3}}{50 \widehat{\beta} _ {2} / \widehat{\beta} _ {3}^{2}} \times 10^{-4}}=7.0 .
    \end{gathered}
$$

The calculations show that the estimate of the percentage return to education is $12 {\char"25}$ per year with a standard error of 0.8. The estimate of the percentage return to experience for those with 10 years of experience is 1.2\% per year with a standard error of 0.6. The estimate of the experience level which maximizes expected log wages is 35 years with a standard error of 7 .

In Stata the `nlcom` command can be used after estimation to perform the same calculations. To illustrate, after estimation of (7.31) use the commands given below. In each case, Stata reports the coefficient estimate, asymptotic standard error, and 95\% confidence interval.

**Stata Commands**

```stata
nlcom 100*_b[education]
nlcom 100*_b[experience]+20*_b[exp2]
nlcom -50*_b[experience]/_b[exp2]
```

**Note (printed slip).** The line θ̂₃ = −50 β̂₂/β̂₃ = 50 × 0.016/0.022 = 35.2 does not hold with the rounded coefficients shown: 50 × 0.016/0.022 = 36.4. The value 35.2, quoted in the text as 35 years, presumably comes from the unrounded estimates. The same applies to s(θ̂₃) = 7.0, for which the rounded inputs give about 7.5.

**Note (printed slip).** The standard error of θ̂₂ is printed as s(θ̂₂) = 0.55, and the paragraph below quotes it as 0.6. The quadratic form displayed, (100, 20) × [0.390, −0.731; −0.731, 1.48] × (100, 20)′ × 10⁻⁴ = 0.1568, has square root 0.40. The correct value 0.4 is the one used for this parameter in the confidence interval of Section 7.13, and 0.157 is its variance in the covariance matrix of Section 7.18.

**Note (addendum).** Mathematical completion: Interpreting $\theta _ {1}, \theta _ {2}, \theta _ {3}$ as partial derivatives and argmax of $𝔼[\log(\mathit{wage}) \mid \mathit{education}, \mathit{experience}]$ assumes the quadratic CEF specification $𝔼[e \mid \mathit{education}, \mathit{experience}] = 0$ (otherwise they describe the best quadratic linear projection). Differentiating $x \mapsto \beta _ {2}x + \beta _ {3}x^{2}/100$ gives marginal return $\beta _ {2} + (\beta _ {3}/50)x$ (equal to $0.01\theta _ {2}$ at $x = 10$) and second derivative $\beta _ {3}/50$: thus $\theta _ {3} = -50\beta _ {2}/\beta _ {3}$ is a well-defined unique global *maximizer* satisfying `Assumption 7.3` if and only if $\beta _ {3} \lt 0$ (strict concavity; if $\beta _ {3} = 0$, $\theta _ {3}$ is undefined and `Assumption 7.3` fails, while if $\beta _ {3} \gt 0$, $\theta _ {3}$ is a minimizer). Because $\widehat{\beta} _ {3} = -0.022$ has $\vert T(\beta _ {3} = 0)\vert \approx 1.83$, proximity of $\widehat{\beta} _ {3}$ to ${0}$ inflates $\Vert\widehat{𝑹} _ {3}\Vert$ via $\widehat{\beta} _ {3}^{-2}$ and accounts for the large standard error $s(\widehat{\theta} _ {3}) \approx 7.0$.

**Note.** The shared regression and HC2 matrix are used for three parameters. The Stata command box ends the illustration. Section 7.11 Asymptotic Standard Errors. Source passage: Ch_07/Ch_07.md, lines 778-877; manuscript p. 177-179.
