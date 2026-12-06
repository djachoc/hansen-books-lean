[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.24 long and short regressions)

**Depends on:** Definition (2.22 partitioned linear projection)

**Statement.**
Again, let the regressors be partitioned as in (2.41). Consider the projection of $Y$ on $X _ {1}$ only. Perhaps this is done because the variables $X _ {2}$ are not observed. This is the equation

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \gamma _ {1}+u  \qquad (2.45)\cr
    𝔼\left[X _ {1} u\right] & =0 .
    \end{aligned}
$$

Notice that we have written the coefficient as $\gamma _ {1}$ rather than $\beta _ {1}$ and the error as $u$ rather than $e$. This is because (2.45) is different than (2.42). Goldberger (1991) introduced the catchy labels **long regression** for (2.42) and **short regression** for (2.45) to emphasize the distinction.

**Referenced equations:**

$$
    X=\binom{X _ {1}}{X _ {2}} . \qquad (2.41)
$$

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e \cr
    & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e  \qquad (2.42)\cr
    𝔼[X e] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Under `Assumption 2.1` for the long regression on $X = (X _ {1}^{\prime}, X _ {2}^{\prime})^{\prime}$, $𝔼\Vert X _ {1}\Vert^{2} \le 𝔼\Vert X\Vert^{2} \lt \infty$ and $𝑸 _ {11} = 𝔼[X _ {1}X _ {1}^{\prime}] \gt 0$ hold automatically (`Result (2.22 regression coefficient sub-vectors)`), guaranteeing without further assumptions that the short-regression coefficient $\gamma _ {1} = 𝑸 _ {11}^{-1}𝑸 _ {1Y} \in ℝ^{k _ {1}}$ and error $u = Y - X _ {1}^{\prime}\gamma _ {1}$ exist uniquely (`Theorem 2.9`).

**Note.** Section 2.24 Omitted Variable Bias. Source passage: Ch_02/Ch_02.md, lines 1423-1432; manuscript p. 43.

**Note (references).** (1) Goldberger, Arthur S. (1991): *A Course in Econometrics*, Harvard University Press. · [ISBN 0-674-17544-1](https://openlibrary.org/isbn/0674175441)
