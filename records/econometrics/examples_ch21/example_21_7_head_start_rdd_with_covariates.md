[Econometrics: records](../README.md) / [`examples_ch21`](README.md)

### Example (21.7 Head Start RDD with covariates)

**Depends on:** Example (21.2 Head Start application), Example (21.5 Head Start baseline RDD estimate), Procedure (21.7 Robinson estimator for RDD with covariates)

**Statement.**
To illustrate, we augment the Ludwig-Miller Head Start estimates with two covariates: the county-level Black population percentage, and the county-level urban population percentage. These variables can be viewed as proxies for income. We estimate the model using the Robinson estimator. The estimated nonlinear function $m(x)$ is displayed in Figure 21.2(a), the coefficient estimates in Table 21.1.

Comparing Figure 21.2(a) with Figure 21.1(b) it appears that the estimated conditional ATE (the treatment effect of the policy) is about the same but the shape of $m(x)$ is different. With the covariates included $m(x)$ is considerably flatter. Examining Table 21.1 we can see that the estimated treatment effect is nearly the same as in the baseline model without covariates. We also see that the coefficient on the Black percentage is positive and that on the urban percentage is negative, consistent with the view that these are serving as proxies for income.

**Note (addendum).** Mathematical completion: Both empirical patterns follow from `Definition (21.7 partially linear RDD model with covariates)` and `Theorem 2.2`: the baseline regression without covariates estimates the marginal CEF $𝔼[Y \mid X = x] = m _ {0}(x)\mathbb{1}\lbrace x \lt c\rbrace + m _ {1}(x)\mathbb{1}\lbrace x \ge c\rbrace + \beta _ {1}g _ {1}(x) + \beta _ {2}g _ {2}(x)$, where $g _ {1}(x) = 𝔼[{\char"25}\mathrm{Black} \mid X = x]$ increases with poverty $x$ ($\widehat{\beta} _ {1} = 0.027 \gt 0$) and $g _ {2}(x) = 𝔼[{\char"25}\mathrm{Urban} \mid X = x]$ decreases with poverty $x$ ($\widehat{\beta} _ {2} = -0.0094 \lt 0$). Because $\beta _ {1}g _ {1}^{\prime}(x) + \beta _ {2}g _ {2}^{\prime}(x) \gt 0$, netting out $\widehat{\beta}^{\prime}Z _ {i}$ flattens the partial slope $m _ {d}^{\prime}(x)$ away from $c$, whereas continuity of $g _ {1}, g _ {2}$ across $c = 59.1984$ makes $\beta^{\prime}(g(c+) - g(c-)) = 0$, leaving $\widehat{\theta}$ nearly unchanged ($-1.51$ vs $-1.56$). Meanwhile, by `Procedure (21.7 Robinson estimator for RDD with covariates)`, $s(\widehat{\theta})$ remains ${0.71}$ because $\beta^{\prime}\mathop{\mathrm{var}}\nolimits(Z \mid X = c)\beta$ accounts for only a small fraction of total conditional mortality variance $\mathop{\mathrm{var}}\nolimits(Y \mid X = c\pm)$.

**Note.** Section 21.7 RDD with Covariates. Source passage: Ch_21/Ch_21.md, lines 232-234; manuscript p. 754.
