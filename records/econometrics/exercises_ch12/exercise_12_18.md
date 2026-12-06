[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.18

**Depends on:** Definition (12.9 instrumental variables and indirect least squares estimators), Theorem 12.2, Theorem 12.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.18** You have two independent i.i.d. samples ($Y _ {1 i}, X _ {1 i}, Z _ {1 i}: i=1, \ldots, n$) and $\left(Y _ {2 i}, X _ {2 i}, Z _ {2 i}: i=\right.$ $1, \ldots, n)$. The dependent variables $Y _ {1}$ and $Y _ {2}$ are real-valued. The regressors $X _ {1}$ and $X _ {2}$ and instruments $Z _ {1}$ and $Z _ {2}$ are $k$-vectors. The model is standard just-identified linear instrumental variables

$$
    \begin{aligned}
    Y _ {1} & =X _ {1}^{\prime} \beta _ {1}+e _ {1} \cr
    𝔼\left[Z _ {1} e _ {1}\right] & =0 \cr
    Y _ {2} & =X _ {2}^{\prime} \beta _ {2}+e _ {2} \cr
    𝔼\left[Z _ {2} e _ {2}\right] & =0 .
    \end{aligned}
$$

For concreteness, sample 1 are women and sample 2 are men. You want to test $ℍ _ {0}: \beta _ {1}=\beta _ {2}$, that the two samples have the same coefficients.

(a) Develop a test statistic for $ℍ _ {0}$.
(b) Derive the asymptotic distribution of the test statistic.
(c) Describe (in brief) the testing procedure.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume both independent i.i.d. samples $s \in \lbrace1, 2\rbrace$ separately satisfy `Assumption 12.2` with $\ell = k$, namely $𝔼[Y _ {s}^{4}] \lt \infty$, $𝔼\Vert X _ {s}\Vert^{4} \lt \infty$, $𝔼\Vert Z _ {s}\Vert^{4} \lt \infty$, $𝔼[Z _ {s}Z _ {s}^{\prime}] \gt 0$, $\det(𝔼[Z _ {s}X _ {s}^{\prime}]) \neq 0$, and $\Omega _ {s} = 𝔼[Z _ {s}Z _ {s}^{\prime}e _ {s}^{2}] \gt 0$.

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3596-3611; manuscript p. 410-411.
