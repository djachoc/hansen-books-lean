[Econometrics: records](../README.md) / [`examples_ch26`](README.md)

### Example (26.7 Koppelman transportation mixed logit)

**Depends on:** Example (26.4 Koppelman transportation conditional logit), Definition (26.7 mixed logit model and log-likelihood), Definition (26.7 Monte Carlo integration for mixed logit)

**Statement.**
To illustrate, we estimate a mixed logit model for the transportation application treating the coefficient on travel time as a normal random variable. The coefficient estimates are reported in Table 26.1 with estimated marginal effects in Table 26.2. The results are similar to the conditional logit model. The coefficient on travel time has a mean -0.014 which is nearly identical to the conditional logit estimate and a standard deviation of 0.005 which is about one-third of the value of the mean. This suggests that the coefficient is mildly heterogenous among travelers. An interpretation of this random coefficient is that travelers have heterogeneous costs associated with travel time.

**Note (addendum).** Mathematical completion: In Table 26.1, $\eta _ {\mathtt{Intime}} \sim \mathrm{N}(\widehat{\gamma}, \widehat{\sigma}^{2})$ has $\widehat{\gamma} = -0.014$ and $\widehat{\sigma} = 0.0048$ (rounded to ${0.005}$ in prose); under Gaussianity, an unbounded right tail implies $ℙ[\eta _ {\mathtt{Intime}} \gt 0] = \Phi(-0.014/0.0048) = \Phi(-2.917) \approx 0.0018$ ($0.18{\char"25}$ of travelers assigned positive marginal utility of travel time, motivating negated lognormal specifications as in `Exercise 26.17` when ${\eta \le 0}$ a.s. is required). Testing $H _ {0} : \sigma _ {\mathtt{Intime}}^{2} = 0$ (conditional logit) via $L R = 2(-2095.5 - (-2100.6)) = 10.2$ places $\sigma _ {\mathtt{Intime}}^{2} = 0$ on the boundary of $[0, \infty)$, so the null asymptotic distribution is $\frac{1}{2}\chi _ {0}^{2} + \frac{1}{2}\chi _ {1}^{2}$ (Self and Liang (1987, Case 5), $1{\char"25}$ critical value ${5.41}$), rejecting homogeneity.

**Note.** Section 26.7 Mixed Logit. Source passage: Ch_26/Ch_26.md, lines 391-391; manuscript p. 841.

**Note (references).** (1) Self, Steven G. and Kung-Yee Liang (1987): “Asymptotic properties of maximum likelihood estimators and likelihood ratio tests under nonstandard conditions,” *Journal of the American Statistical Association*, 82, 605-610. · [DOI 10.1080/01621459.1987.10478472](https://doi.org/10.1080/01621459.1987.10478472)
