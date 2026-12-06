[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.1 union wage hypothesis)

**Depends on:** Definition 9.1, Example (Section 4.19 Empirical Example)

**Statement.**
To be specific, take our example of wage determination and consider the question: Does union membership affect wages? We can turn this into a hypothesis test by specifying the null as the restriction that a coefficient on union membership is zero in a wage regression. Consider, for example, the estimates reported in Table 4.1. The coefficient for "Male Union Member" is 0.095 (a wage premium of 9.5\%) and the coefficient for "Female Union Member" is 0.022 (a wage premium of $2.2 {\char"25}$ ). These are estimates, not the true values. The question is: Are the true coefficients zero? To answer this question the testing method asks the question: Are the observed estimates compatible with the hypothesis, in the sense that the deviation from the hypothesis can be reasonably explained by stochastic variation? Or are the observed estimates incompatible with the hypothesis, in the sense that that the observed estimates would be highly unlikely if the hypothesis were true?

**Note (printed slip).** The text cites Table 4.1 for these estimates; the wage regression is Table 4.2 (Section 4.19), which gives 0.023 for “Female Union Member” (the value used in Section 9.6), not the 0.022 printed here.

**Note (addendum).** Mathematical completion: In a semi-logarithmic CEF $𝔼[\log(\mathit{wage}) \mid X] = X^{\prime}\beta$ with conditional error distribution invariant to the binary union indicator, the exact proportional wage premium is $\exp(\beta _ {j}) - 1$ (`Result (2.4 percentage differences and logarithms)`, giving $\exp(0.095) - 1 \approx 9.97{\char"25}$ for men and $\exp(0.023) - 1 \approx 2.33{\char"25}$ for women in Table 4.2 of `Example (Section 4.19 Empirical Example)`), and strict monotonicity of $\beta _ {j} \mapsto \exp(\beta _ {j}) - 1$ ensures $\exp(\beta _ {j}) - 1 = 0 \iff \beta _ {j} = 0$.

**Note.** Section 9.1 Hypotheses. Source passage: Ch_09/Ch_09.md, lines 44-44; manuscript p. 222.
