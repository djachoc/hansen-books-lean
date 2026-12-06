[Econometrics: records](../README.md) / [`exercises_ch23`](README.md)

### Exercise 23.10

**Depends on:** Definition (23.3 nonlinear least squares estimator), Definition (23.3 nested minimization and concentrated criterion), Definition (23.5 NLLS covariance matrix estimators), Exercise 9.26

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.10** In Exercise 9.26, you estimated a cost function on a cross-section of electric companies. Consider the nonlinear specification

$$
    \log T C=\beta _ {1}+\beta _ {2} \log Q+\beta _ {3}(\log P L+\log P K+\log P F)+\beta _ {4} \frac{\log Q}{1+\exp (-(\log Q-\gamma))}+e . \qquad (23.11)
$$

This model is called a **smooth threshold** model. For values of $\log Q$ much below $\gamma$, the variable $\log Q$ has a regression slope of $\beta _ {2}$. For values much above $\beta _ {7}$, the regression slope is $\beta _ {2}+\beta _ {4}$. The model imposes a smooth transition between these regimes.

(a) The model works best when $\gamma$ is selected so that several values (in this example, at least 10 to 15) of $\log Q _ {i}$ are both below and above $\gamma$. Examine the data and pick an appropriate range for $\gamma$.
(b) Estimate the model by NLLS using a global numerical search over $\left(\beta _ {1}, \beta _ {2}, \beta _ {3}, \beta _ {4}, \gamma\right)$.
(c) Estimate the model by NLLS using a concentrated numerical search over $\gamma$. Do you obtain the same results?
(d) Calculate standard errors for all the parameters estimates $\left(\beta _ {1}, \beta _ {2}, \beta _ {3}, \beta _ {4}, \gamma\right)$.

**Note (printed slip).** The paragraph following (23.11) prints 'For values much above $\beta _ {7}$, the regression slope is $\beta _ {2}+\beta _ {4}$'; read $\text{'}\gamma$' in place of $\text{'}\beta _ {7}$'.

**Note (addendum).** Mathematical completion (problem hypotheses): Point identification of $\gamma$ in (23.11) requires $\beta _ {4} \ne 0$ (under $\beta _ {4} = 0$, $\gamma$ drops out as in Davies (1977)), and because $(1 + \exp(-(\log Q - \gamma)))^{-1}$ approaches ${0}$ as $\gamma \to +\infty$ and ${1}$ as $\gamma \to -\infty$ (making the fourth regressor approach ${0}$ or become collinear with $\log Q$), global optimization in parts (b)–(c) requires restricting $\gamma$ to the same compact interior interval $[\underline{\gamma}, \overline{\gamma}]$ selected in part (a), while valid standard errors in part (d) (`Theorem 23.2`) require $\beta _ {4,0} \ne 0$, $\gamma _ {0} \in (\underline{\gamma}, \overline{\gamma})$, i.i.d. observations with $𝔼[e \mid Q, PL, PK, PF] = 0$, finite fourth moments, and nonsingular sample Jacobian $\widehat{𝑸} \gt 0$.

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 562-573; manuscript p. 788.

**Note (references).** (1) Davies, Robert B. (1977): “Hypothesis testing when a nuisance parameter is present only under the alternative,” *Biometrika*, 64, 247-254. · [DOI 10.2307/2335690](https://doi.org/10.2307/2335690)
