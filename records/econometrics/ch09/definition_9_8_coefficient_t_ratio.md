[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.8 coefficient t-ratio)

**Depends on:** Definition (9.2 absolute t-statistic)

**Statement.**
Some applied papers (especially older ones) report t-ratios $T=\widehat{\theta} / s(\widehat{\theta})$ instead of standard errors.

**Note (addendum).** Mathematical completion: When both the point estimate $\widehat{\theta} \neq 0$ and the reported t-ratio $T = \widehat{\theta}/s(\widehat{\theta}) \neq 0$ are given without heavy rounding, the standard error is uniquely recovered via $s(\widehat{\theta}) = \widehat{\theta}/T = \vert\widehat{\theta}\vert/\vert T\vert \gt 0$ (whereas if $\widehat{\theta} = 0$, $T = 0$ regardless of $s(\widehat{\theta}) \gt 0$, rendering $s(\widehat{\theta})$ unrecoverable from $(\widehat{\theta}, T)$ alone).

**Note.** Section 9.8 t-ratios and the Abuse of Testing. Source passage: Ch_09/Ch_09.md, lines 230-230; manuscript p. 228.
