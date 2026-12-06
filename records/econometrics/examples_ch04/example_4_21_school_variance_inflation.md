[Econometrics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.21 school variance inflation)

**Depends on:** Example (4.21 Kenyan school tracking), Result (4.21 Moulton variance formula)

**Statement.**
In the Kenyan school example the average cluster size is 48. If $\rho=0.25$ this means the exact variance exceeds the conventional formula by a factor of about twelve. In this case the correct standard errors (the square root of the variance) are a multiple of about three times the conventional formula. This is a substantial difference and should not be neglected.

**Note (addendum).** Mathematical completion: With $n = 5795$ and $G = 121$ ($\bar{n} = n/G = 47.89 \approx 48$) and $\rho = 0.25$, the equal-sized Moulton factor (4.53) is ${1} + 0.25(48 - 1) = 12.75$, giving standard-error multiplier $\sqrt{12.75} = 3.571$. Furthermore, when cluster sizes $n _ {g}$ vary across clusters (here $19 \le n _ {g} \le 62$) for a cluster-invariant binary treatment $D _ {g}$ with balanced treatment share across sizes, direct evaluation of (4.51)–(4.52) replaces $\bar{n}$ in (4.53) by $\tilde{n} \approx \frac{\sum _ {g=1}^{G} n _ {g}^{2}}{n} \ge \bar{n}$ (by Cauchy–Schwarz $\sum _ {g=1}^{G} n _ {g}^{2} \ge G\bar{n}^{2} = n\bar{n}$), so cluster-size heterogeneity **increases** the Moulton variance inflation factor even above $1 + \rho(\bar{n} - 1)$!

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1468-1468; manuscript p. 127.
