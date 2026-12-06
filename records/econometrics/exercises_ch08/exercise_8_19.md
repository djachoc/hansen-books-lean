[Econometrics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.19

**Depends on:** Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator), Definition (8.15 inequality-constrained estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.19** Use the `cps09mar` dataset and the subsample of white male Hispanics.

(a) Estimate the regression

$$
    \begin{aligned}
    \widehat{\log (\mathit{wage})} & =\beta _ {1} \mathit{education}+\beta _ {2} \mathit{experience}+\beta _ {3} \mathit{experience}{ }^{2} / 100+\beta _ {4} \mathit{married} _ {1} \cr
    & +\beta _ {5} \mathit{married} _ {2}+\beta _ {6} \mathit{married} _ {3}+\beta _ {7} \mathit{widowed}+\beta _ {8} \mathit{divorced}+\beta _ {9} \mathit{separated}+\beta _ {10}
    \end{aligned}
$$

where $\mathit{married} _ {1}$, $\mathit{married} _ {2}$, and $\mathit{married} _ {3}$ are the first three marital codes listed in Section 3.22.

(b) Estimate the equation by CLS imposing the constraints $\beta _ {4}=\beta _ {7}$ and $\beta _ {8}=\beta _ {9}$. Report the estimates and standard errors.

(c) Estimate the equation using efficient minimum distance imposing the same constraints. Report the estimates and standard errors.

(d) Under what constraint on the coefficients is the wage equation non-decreasing in experience for experience up to 50?

(e) Estimate the equation imposing $\beta _ {4}=\beta _ {7}, \beta _ {8}=\beta _ {9}$, and the inequality from part (d).

**Note.** The first three marital codes are specified in Section 3.22. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1175-1192; manuscript p. 219.
