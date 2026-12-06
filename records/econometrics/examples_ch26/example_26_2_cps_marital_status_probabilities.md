[Econometrics: records](../README.md) / [`examples_ch26`](README.md)

### Example (26.2 CPS marital status probabilities)

**Depends on:** Definition (26.2 multinomial response and response probability)

**Statement.**
We illustrate by extending the marriage status example of the previous chapter. The CPS variable *marital* records seven categories. We partition these into four alternatives: "married" ${ }^{1}$, "divorced", "separated", and "never married". Let $X$ be *age*. $P _ {j}(x)$ for $j=1, \ldots, 4$ is the probability of each marriage status as a function of age. For our illustration we take the population of college-educated women.

Since the response probabilities $P _ {j}(x)$ are nonparametrically identified a simple estimation method is binary response separately for each category. We plot in Figure 26.1(a) logit estimates using a quadratic spline in age and a single knot at age 40. The estimates show that the probability of "never married" decreases monotonically with age, that for "married" increases until around 38 and then decreases slowly, the probability of "divorced" increases monotonically with age, and the probability of "separated" is low for all age groups.

A defect of the estimates of Figure 26.1(a) is that the sum of the four estimated probabilities (displayed as "Total") does not equal one. This shows that separate estimation of the response probabilities neglects system information. For the remainder of this chapter the estimators discussed do not have this defect.

*[Figure 26.1: image not reproduced; see manuscript p. 830.]*
(a) Binary Response Estimates    (b) Multinomial Logit
Figure 26.1: Probability of Marital Status Given Age for College Educated Women

**Note (addendum).** Mathematical completion: With a quadratic spline in age and a single knot at ${40}$, the regressor basis is $z(x) = (1, x, x^{2}, (x - 40) _ {+}^{2})' \in ℝ^{4}$, which is $C^{1}$ across $x = 40$ with a jump in the second derivative. Estimating $J = 4$ separate binary logits $\widehat{P} _ {j}^{\mathrm{bin}}(x) = (1 + \exp(-z(x)'\widehat{\alpha} _ {j}))^{-1}$ fits $4 \times 4 = 16$ unconstrained parameters; although the intercept first-order conditions $\sum _ {i=1}^{n}(\mathbb{1}\lbrace Y _ {i} = j\rbrace - \widehat{P} _ {j}^{\mathrm{bin}}(X _ {i})) = 0$ force the *sample-average* sum $\frac{1}{n}\sum _ {i=1}^{n}\sum _ {j=1}^{4}\widehat{P} _ {j}^{\mathrm{bin}}(X _ {i}) = 1$, for $J \ge 3$ separate non-constant logistic curves $\sum _ {j=1}^{J}(1 + \exp(-z(x)'\alpha _ {j}))^{-1}$ cannot sum to ${1}$ identically on any open interval of $x$ (since meromorphic continuation to $ℂ$ shows complex poles at $z(x)'\alpha _ {j} = i\pi(2m + 1)$ can cancel only in opposite-slope pairs, leaving at least one uncanceled logistic term when $J$ is odd or all non-paired slopes zero).

**Note.** Continues the CPS marriage status illustration from Chapter 25; Footnote 1 records that marital = 1, 2, 3, 4 includes widowed. Section 26.2 Multinomial Response. Source passage: Ch_26/Ch_26.md, lines 23-31; manuscript p. 829-830.
