[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.9 eight-restriction p-value)

**Depends on:** Theorem 9.2, Definition (9.7 asymptotic p-value)

**Statement.**
The asymptotic p-value for $W$ is $p=1-G _ {q}(W)$, and this is particularly useful when testing multiple restrictions. For example, if you write that a Wald test on eight restrictions $(q=8)$ has the value $W=11.2$ it is difficult for a reader to assess the magnitude of this statistic unless they have quick access to a statistical table or software. Instead, if you write that the p-value is $p=0.19$ (as is the case for $W=11.2$ and $q=8$ ) then it is simple for a reader to interpret its magnitude as "insignificant". To calculate the asymptotic p-value for a Wald statistic in MATLAB use the command `1-chi2cdf(w,q)`.

**Note (addendum).** Mathematical completion: Because $\chi _ {8}^{2} \sim \mathop{\mathrm{Gamma}}\nolimits(4, 1/2)$ has integer shape $q/2 = 4$ (`hansen_2022_probabilitystatistics :: Result (3.17 gamma special cases and rescaling)`), integration by parts gives the exact closed-form survival function $1 - G _ {8}(w) = e^{-w/2}\sum _ {m=0}^{3}\frac{(w/2)^{m}}{m!}$ for $w \ge 0$; evaluating at $w = 11.2$ ($w/2 = 5.6$) yields $p = e^{-5.6}(1 + 5.6 + \frac{5.6^{2}}{2} + \frac{5.6^{3}}{6}) = e^{-5.6}(51.562\overline{6}) \approx 0.19046 \simeq 0.19$ (well below the $5{\char"25}$ critical value $G _ {8}^{-1}(0.95) \approx 15.5073$).

**Note.** Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 279-279; manuscript p. 230.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
