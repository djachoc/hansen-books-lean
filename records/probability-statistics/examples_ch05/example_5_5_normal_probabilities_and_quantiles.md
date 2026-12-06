[Probability and Statistics: records](../README.md) / [`examples_ch05`](README.md)

### Example (5.5 normal probabilities and quantiles)

**Depends on:** Definition 5.1, Definition (5.2 standard normal distribution function), Result (5.2 standard normal symmetry)

**Statement.**
The normal distribution is commonly used for statistical inference. Its quantiles are used for hypothesis testing and confidence interval construction. Therefore having a basic acquaintance with the quantiles of the normal distribution can be useful for practical application. A few important quantiles of the normal distribution are listed in Table 5.1.

Table 5.1: Normal Probabilities and Quantiles

| &nbsp; | $ℙ[Z \leq x]$ | $ℙ[Z\gt x]$ | $ℙ[\lvert Z\rvert\gt x]$ |
| :--- | :--- | :--- | :--- |
| $x=0.00$ | 0.50 | 0.50 | 1.00 |
| $x=1.00$ | 0.84 | 0.16 | 0.32 |
| $x=1.65$ | 0.950 | 0.050 | 0.100 |
| $x=1.96$ | 0.975 | 0.025 | 0.050 |
| $x=2.00$ | 0.977 | 0.023 | 0.046 |
| $x=2.33$ | 0.990 | 0.010 | 0.020 |
| $x=2.58$ | 0.995 | 0.005 | 0.010 |

**Note (addendum).** Mathematical completion: For $Z \sim \mathrm{N}(0, 1)$ and any threshold $x \ge 0$, continuity ($ℙ(Z = \pm x) = 0$) and `Result (5.2 standard normal symmetry)` ($\Phi(-x) = 1 - \Phi(x){}$) relate the three columns by $ℙ(Z \le x) = \Phi(x)$, $ℙ(Z \gt x) = 1 - \Phi(x)$, and $ℙ(\vert Z\vert \gt x) = ℙ(Z \gt x) + ℙ(Z \lt -x) = 2(1 - \Phi(x))$ (note that $x \ge 0$ is required for the third formula since $ℙ(\vert Z\vert \gt x) = 1$ for $x \lt 0$). Also note that rows $x = 1.65, 1.96, 2.33, 2.58$ round the exact upper quantiles $\Phi^{-1}(0.95) \approx 1.6449$, $\Phi^{-1}(0.975) \approx 1.9600$, $\Phi^{-1}(0.99) \approx 2.3263$, and $\Phi^{-1}(0.995) \approx 2.5758$ to two decimal places while displaying the nominal target tail probabilities (for instance, at $x = 1.65$ exactly, $\Phi(1.65) \approx 0.9505$, $ℙ(Z \gt 1.65) \approx 0.0495$, and $ℙ(\vert Z\vert \gt 1.65) \approx 0.0989$).

**Note.** Table 5.1 evaluates lower-tail, upper-tail, and two-sided probabilities for seven standard normal thresholds. Section 5.5 Normal Quantiles. Source passage: Ch_05/Ch_05.md, lines 88-100; manuscript p. 114-115.
