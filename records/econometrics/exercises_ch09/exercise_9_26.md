[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.26

**Depends on:** Definition (9.9 Wald statistic), Definition (9.12 minimum distance statistic), Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.26** In a paper in 1963, Marc Nerlove analyzed a cost function for 145 American electric companies. Nerlov was interested in estimating a *cost function*: $C=f(Q, P L, P F, P K)$ where the variables are listed in the table below. His data set `Nerlove1963` is on the textbook website.

| C | Total Cost |
| :--- | :--- |
| Q | Output |
| PL | Unit price of labor |
| PK | Unit price of capital |
| PF | Unit price of fuel |

(a) First, estimate an unrestricted Cobb-Douglass specification

$$
    \log C=\beta _ {1}+\beta _ {2} \log Q+\beta _ {3} \log P L+\beta _ {4} \log P K+\beta _ {5} \log P F+e . \qquad (9.23)
$$

Report parameter estimates and standard errors.

(b) What is the economic meaning of the restriction $ℍ _ {0}: \beta _ {3}+\beta _ {4}+\beta _ {5}=1$ ?

(c) Estimate (9.23) by constrained least squares imposing $\beta _ {3}+\beta _ {4}+\beta _ {5}=1$. Report your parameter estimates and standard errors.

(d) Estimate (9.23) by efficient minimum distance imposing $\beta _ {3}+\beta _ {4}+\beta _ {5}=1$. Report your parameter estimates and standard errors.

(e) Test $ℍ _ {0}: \beta _ {3}+\beta _ {4}+\beta _ {5}=1$ using a Wald statistic.

(f) Test $ℍ _ {0}: \beta _ {3}+\beta _ {4}+\beta _ {5}=1$ using a minimum distance statistic.

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of (9.23) requires strictly positive values $C, Q, PL, PK, PF \gt 0$, full column rank ${5}$ of the logged design matrix, and `Assumption 7.2` together with full ${5 \times 5}$ positive definiteness ${\Omega \gt 0}$ ($\widehat{𝑽} _ {\beta} \gt 0$) so the efficient minimum distance estimator in part (d) and $J^{\ast}$ in part (f) (`Definition (9.12 minimum distance statistic)`) are well-defined.

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1284-1307; manuscript p. 255.
