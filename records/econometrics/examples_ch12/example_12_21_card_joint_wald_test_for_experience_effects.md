[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.21 Card joint Wald test for experience effects)

**Depends on:** Example (Section 12.6 College Proximity), Theorem 12.6

**Statement.**
To illustrate, once again let's take the parameter estimates from the fifth column of Table 12.1 and again consider the return to experience which is determined by the coefficients on experience and experience ${ }^{2}$ / 100. Neither coefficient is statisticially significant at the 5\% level and it is unclear if the overall effect is statistically significant. We can assess this by testing the joint hypothesis that both coefficients are zero. The Wald statistic for this hypothesis is $W=244$ which is highly significant with an asymptotic p-value of 0.0000. Thus by examining the joint test in contrast to the individual tests is quite clear that experience has a non-zero effect.

**Note (addendum).** Mathematical completion: In `Table 12.1` Column 5, the individual $t$-ratios on `experience` (${0.047}/0.025 = 1.88$) and `experience^2/100` ($-0.032/0.127 = -0.25$) both fail 5% significance ($\vert t\vert \lt 1.96$), yet the 2-d.f. joint Wald statistic (`Theorem 12.6`) is $W = 244$ ($\chi _ {2}^{2}$ $p$-value $= e^{-244/2} \approx 10^{-53}$)! Geometrically, because the first-stage predictions of $\mathit{exp}$ and $\mathit{exp}^{2}/100$ from $(\mathit{age}, \mathit{age}^{2}/100)$ are strongly positively correlated over the young-men age range in NLSYM, the ${2 \times 2}$ submatrix $[\widehat{𝑽} _ {\beta}] _ {(\mathrm{exp}, \mathrm{exp}^{2})}$ has strong *negative* off-diagonal correlation: its confidence ellipse is a narrow diagonal sliver that crosses both coordinate axes (explaining the wide marginal standard errors) while lying far from the origin $(0, 0)$ (consistent with `Example (12.20 Card return to experience delta method estimates)`, where $\widehat{\beta} _ {\mathrm{exp}} + 0.2\widehat{\beta} _ {\mathrm{exp}^{2}} = 0.041$ has $t = 0.041/0.003 \approx 13.7$, so $W \ge 13.7^{2} \approx 187$ by Cauchy–Schwarz!).

**Note.** Section 12.21 Hypothesis Tests. Source passage: Ch_12/Ch_12.md, lines 1331-1331; manuscript p. 359.
