[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.20 two Bonferroni comparisons)

**Depends on:** Result (9.20 Bonferroni correction)

**Statement.**
To illustrate, suppose we have two coefficient estimates with individual p-values 0.04 and 0.15. Based on a conventional 5\% level the standard individual tests would suggest that the first coefficient estimate is "significant" but not the second. A Bonferroni 5\% test, however, does not reject as it would require that the smallest p-value be smaller than 0.025, which is not the case in this example. Alternatively, the Bonferroni familywise p-value is $0.04 \times 2=0.08$, which is not significant at the $5 {\char"25}$ level.

In contrast, if the two p-values were 0.01 and 0.15, then the Bonferroni familywise p-value would be $0.01 \times 2=0.02$, which is significant at the $5 {\char"25}$ level.

**Note (addendum).** Mathematical completion: Comparing with Holm's step-down procedure (`Result (9.20 Bonferroni correction)`, Holm (1979, Theorem 1)): at $k = 2$ and $\alpha = 0.05$, the global rejection event $\lbrace p _ {(1)} \lt 0.025\rbrace$ is identical for Bonferroni and Holm (so neither rejects for $(0.04, 0.15)$ and both reject $ℍ _ {1}$ for $(0.01, 0.15){}$), while if the second p-value were ${0.04}$ alongside ${0.01}$, Holm would reject *both* hypotheses (${0.01 \lt 0.025}$ and ${0.04 \lt 0.05}$) with strong FWER ${\le 0.05}$, whereas Bonferroni would reject only the first.

**Note.** Section 9.20 Multiple Tests and Bonferroni Corrections. Source passage: Ch_09/Ch_09.md, lines 877-879; manuscript p. 245.

**Note (references).** (1) Holm, Sture (1979): “A simple sequentially rejective multiple test procedure,” *Scandinavian Journal of Statistics*, 6, 65-70. · [JSTOR: 4615733](https://www.jstor.org/stable/4615733)
