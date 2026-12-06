[Probability and Statistics: records](../README.md) / [`examples_ch03`](README.md)

### Example (3.15 unit variance logistic comparison)

**Depends on:** Definition (3.15 logistic distribution), Definition (3.12 standard normal and scaled density notation)

**Statement.**
A Logistic density function scaled to have unit variance is displayed in Figure 3.3(b). The standard normal density is plotted for contrast.

**Note (addendum).** Mathematical completion: If $L$ has the standard logistic law of `Definition (3.15 logistic distribution)`, `Result (3.15 logistic moments)` gives $𝔼[L] = 0$ and $\mathop{\mathrm{var}}\nolimits[L] = \pi^{2}/3$, so the unit-variance rescaled variable is $Z = \frac{\sqrt{3}}{\pi}L$, with CDF $F _ {Z}(z) = (1 + \exp(-\frac{\pi}{\sqrt{3}}z))^{-1}$ and density (Theorem 2.4) $f _ {Z}(z) = \frac{\pi}{\sqrt{3}}\frac{\exp(-\pi z/\sqrt{3})}{(1 + \exp(-\pi z/\sqrt{3}))^{2}} = \frac{\pi}{4\sqrt{3}}\mathop{\mathrm{sech}}\nolimits^{2}(\frac{\pi z}{2\sqrt{3}})$. Relative to $\phi(z)$, $f _ {Z}$ is more peaked at the origin ($f _ {Z}(0) = \frac{\pi}{4\sqrt{3}} \approx 0.4535 \gt \phi(0) = (2\pi)^{-1/2} \approx 0.3989$, excess kurtosis ${1.2 \gt 0}$) and has heavier exponential tails $f _ {Z}(z) \sim \frac{\pi}{\sqrt{3}}\exp(-\frac{\pi}{\sqrt{3}}\vert z\vert)$ as $\vert z\vert \to \infty$; this $\pi/\sqrt{3} \approx 1.8138$ standard-deviation factor explains why binary logit slope estimates scale approximately as $\frac{\pi}{\sqrt{3}}$ times probit slope estimates (companion `hansen_2022_econometrics :: Result (25.4 scale non-identification and identified parameters)` and `hansen_2022_econometrics :: Result (25.7 score square identity and logit variance formula)`).

**Note.** Section 3.15 Logistic Distribution. Source passage: Ch_03/Ch_03.md, lines 367-367; manuscript p. 63.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
