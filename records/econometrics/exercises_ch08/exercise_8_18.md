[Econometrics: records](../README.md) / [`exercises_ch08`](README.md)

### Exercise 8.18

**Depends on:** Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.18** Suppose you have two independent samples each with $n$ observations which satisfy the models $Y _ {1}=X _ {1}^{\prime} \beta _ {1}+e _ {1}$ with $𝔼\left[X _ {1} e _ {1}\right]=0$ and $Y _ {2}=X _ {2}^{\prime} \beta _ {2}+e _ {2}$ with $𝔼\left[X _ {2} e _ {2}\right]=0$ where $\beta _ {1}$ and $\beta _ {2}$ are both $k \times 1$. You estimate $\beta _ {1}$ and $\beta _ {2}$ by OLS on each sample, with consistent asymptotic covariance matrix estimators $\widehat{𝑽} _ {\beta _ {1}}$ and $\widehat{𝑽} _ {\beta _ {2}}$. Consider efficient minimum distance estimation under the restriction $\beta _ {1}=\beta _ {2}$.

(a) Find the estimator $\widetilde{\beta}$ of $\beta=\beta _ {1}=\beta _ {2}$.

(b) Find the asymptotic distribution of $\widetilde{\beta}$.

(c) How would you approach the problem if the sample sizes are different, say $n _ {1}$ and $n _ {2}$?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume that within each independent sample $s \in \lbrace1, 2\rbrace$, observations are i.i.d. satisfying `Assumption 7.2` ($𝔼[Y _ {s}^{4}] \lt \infty$, $𝔼\Vert X _ {s}\Vert^{4} \lt \infty$, $𝑸 _ {s} = 𝔼[X _ {s}X _ {s}^{\prime}] \gt 0$) with positive definite score covariances $\Omega _ {s} = 𝔼[X _ {s}X _ {s}^{\prime}e _ {s}^{2}] \gt 0$ (so $𝑽 _ {\beta _ {s}} \gt 0$ and $\widehat{𝑽} _ {\beta _ {s}} \gt 0$ w.p.a. 1), and that the restriction $\beta _ {1} = \beta _ {2} = \beta$ holds in part (b); in part (c), nondegenerate two-sample asymptotics require $n _ {1}, n _ {2} \to \infty$ with a non-vanishing sample-size ratio $n _ {1}/(n _ {1} + n _ {2}) \to \tau \in (0, 1)$.

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1167-1173; manuscript p. 219.
