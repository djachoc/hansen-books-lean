[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.28

**Depends on:** Definition (7.11 asymptotic standard error), Definition (7.13 conventional asymptotic confidence interval), Result (7.14 pointwise regression interval), Definition (7.15 conventional forecast interval), Exercise 3.26

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.28** As in Exercise 3.26, use the `cps09mar` dataset and the subsample of white male Hispanics. Estimate the regression

$$
    \widehat{\log (\mathit{wage})}=\beta _ {1} \mathit{education}+\beta _ {2} \mathit{experience}+\beta _ {3} \mathit{experience}^{2} / 100+\beta _ {4} .
$$

(a) Report the coefficient estimates and robust standard errors.

(b) Let $\theta$ be the ratio of the return to one year of education to the return to one year of experience for *experience* $=10$. Write $\theta$ as a function of the regression coefficients and variables. Compute $\widehat{\theta}$ from the estimated model.

(c) Write out the formula for the asymptotic standard error for $\widehat{\theta}$ as a function of the covariance matrix for $\widehat{\beta}$. Compute $s(\widehat{\theta})$ from the estimated model.

(d) Construct a 90\% asymptotic confidence interval for $\theta$ from the estimated model.

(e) Compute the regression function at $\mathit{education}=12$ and $\mathit{experience}=20$. Compute a 95\% confidence interval for the regression function at this point.

(f) Consider an out-of-sample individual with 16 years of education and 5 years experience. Construct an 80\% forecast interval for their log wage and wage. [To obtain the forecast interval for the wage, apply the exponential function to both endpoints.]

**Note (addendum).** Mathematical completion (problem hypotheses): Theoretical validity of the delta-method standard error and $90{\char"25}$ confidence interval in parts (b)–(d) requires a nonzero population return to experience at ${10}$ years ($\beta _ {2} + 0.2\beta _ {3} \ne 0$) and positive asymptotic variance (`Assumptions 7.3` and `7.4`); in part (f), exponentiating endpoints preserves interval coverage probability because $\exp : ℝ \to (0, \infty)$ is a strictly increasing bijection ($\lbrace\exp(Y _ {n+1}) \in [e^{L}, e^{U}]\rbrace = \lbrace Y _ {n+1} \in [L, U]\rbrace$), subject to the normal-error caveat of Section 7.15 for $[L, U]$ itself.

**Note.** The dataset and subsample refer back to Exercise 3.26. All six parts, including the final instruction in brackets, are part of the assignment. Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1636-1652; manuscript p. 195.
