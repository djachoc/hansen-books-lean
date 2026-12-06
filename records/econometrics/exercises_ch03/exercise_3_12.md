[Econometrics: records](../README.md) / [`exercises_ch03`](README.md)

### Exercise 3.12

**Depends on:** Definition 3.1, Result (3.24 collinearity and nonuniqueness)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.12** A dummy variable takes on only the values 0 and 1. It is used for categorical variables. Let $𝑫 _ {1}$ and $𝑫 _ {2}$ be vectors of 1's and 0's, with the $i^{t h}$ element of $𝑫 _ {1}$ equaling 1 and that of $𝑫 _ {2}$ equaling 0 if the person is a man, and the reverse if the person is a woman. Suppose that there are $n _ {1}$ men and $n _ {2}$ women in the sample. Consider fitting the following three equations by OLS

$$
    \begin{aligned}
    & 𝒀=\mu+𝑫 _ {1} \alpha _ {1}+𝑫 _ {2} \alpha _ {2}+𝒆  \qquad (3.52)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝒀=𝑫 _ {1} \alpha _ {1}+𝑫 _ {2} \alpha _ {2}+𝒆  \qquad (3.53)
    \end{aligned}
$$

$$
    \begin{aligned}
    & 𝒀=\mu+𝑫 _ {1} \phi+𝒆 \qquad (3.54)
    \end{aligned}
$$

Can all three equations (3.52), (3.53), and (3.54) be estimated by OLS? Explain if not.

(a) Compare regressions (3.53) and (3.54). Is one more general than the other? Explain the relationship between the parameters in (3.53) and (3.54).

(b) Compute $𝟏 _ {n}^{\prime} 𝑫 _ {1}$ and $𝟏 _ {n}^{\prime} 𝑫 _ {2}$, where $𝟏 _ {n}$ is an $n \times 1$ vector of ones.

**Note (addendum).** Mathematical completion (problem hypotheses): In the stacked vector equations (3.52) and (3.54), read the scalar intercept $\mu$ as $𝟏 _ {n}\mu$, assume the two categories partition the entire sample ($n = n _ {1} + n _ {2}$), and assume both subsamples are non-empty ($n _ {1} \ge 1$ and $n _ {2} \ge 1$; if $n _ {1} = 0$ or $n _ {2} = 0$, none of the three regressor matrices has full column rank).

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1445-1469; manuscript p. 94.
