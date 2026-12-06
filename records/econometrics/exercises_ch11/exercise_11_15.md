[Econometrics: records](../README.md) / [`exercises_ch11`](README.md)

### Exercise 11.15

**Depends on:** Definition (11.3 systems least squares estimator), Theorem 11.1, Theorem 11.2, Definition (11.6 covariance matrix estimators for systems least squares), Definition (11.6 delta-method covariance matrix estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 11.15** The observations are i.i.d., $\left(Y _ {1 i}, Y _ {2 i}, X _ {i}: i=1, \ldots, n\right)$. The dependent variables $Y _ {1}$ and $Y _ {2}$ are real-valued. The regressor $X$ is a $k$-vector. The model is the two-equation system

$$
    \begin{aligned}
    Y _ {1} & =X^{\prime} \beta _ {1}+e _ {1} \cr
    𝔼\left[X e _ {1}\right] & =0 \cr
    Y _ {2} & =X^{\prime} \beta _ {2}+e _ {2} \cr
    𝔼\left[X e _ {2}\right] & =0 .
    \end{aligned}
$$

(a) What are the appropriate estimators $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ for $\beta _ {1}$ and $\beta _ {2}$ ?

(b) Find the joint asymptotic distribution of $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$.

(c) Describe a test for $ℍ _ {0}: \beta _ {1}=\beta _ {2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼[Y _ {1}^{4}] \lt \infty$, $𝔼[Y _ {2}^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝔼[XX^{\prime}] \gt 0$, and in part (c) positive definiteness $𝔼[(e _ {1} - e _ {2})^{2}XX^{\prime}] \gt 0$ (ruling out $e _ {1} = e _ {2}$ $ℙ$-a.s.) so the asymptotic variance of $\widehat{\beta} _ {1} - \widehat{\beta} _ {2}$ is invertible.

**Note.** Section 11.18 Exercises. Source passage: Ch_11/Ch_11.md, lines 1220-1235; manuscript p. 331.
