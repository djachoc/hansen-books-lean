[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.13

**Depends on:** Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.7 linear reduced form and least squares estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.13** Consider the structural equation $Y _ {1}=Z _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+e$ with $𝔼[Z e]=0$ where $Y _ {2}$ is $k _ {2} \times 1$ and treated as endogenous. The variables $Z=\left(Z _ {1}, Z _ {2}\right)$ are treated as exogenous where $Z _ {2}$ is $\ell _ {2} \times 1$ and $\ell _ {2} \geq k _ {2}$. You are interested in testing the hypothesis $ℍ _ {0}: \beta _ {2}=0$.

Consider the reduced form equation for $Y _ {1}$

$$
    Y _ {1}=Z _ {1}^{\prime} \lambda _ {1}+Z _ {2}^{\prime} \lambda _ {2}+u _ {1} . \qquad (12.95)
$$

Show how to test $ℍ _ {0}$ using only the OLS estimates of (12.95).

**Hint (unverified, from source exercise, not a proof):**
Hint: This will require an analysis of the reduced form equations and their relation to the structural equation.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y _ {1i}, Y _ {2i}, Z _ {1i}, Z _ {2i}) _ {i=1}^{n}$ with finite fourth moments of $(Y _ {1}, Y _ {2}, Z)$, $𝔼[ZZ^{\prime}] \gt 0$, positive-definite reduced-form score covariance $𝔼[ZZ^{\prime}u _ {1}^{2}] \gt 0$, and full-rank relevance $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$ in the first-stage reduced form $Y _ {2} = \Gamma _ {12}^{\prime}Z _ {1} + \Gamma _ {22}^{\prime}Z _ {2} + u _ {2}$ (so that equivalence between $ℍ _ {0} : \beta _ {2} = 0$ and the reduced-form restriction holds in both directions).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3551-3559; manuscript p. 409.
