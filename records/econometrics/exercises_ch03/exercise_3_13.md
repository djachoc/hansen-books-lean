[Econometrics: records](../README.md) / [`exercises_ch03`](README.md)

### Exercise 3.13

**Depends on:** Exercise 3.12, Definition (3.3 sample mean), Theorem 3.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.13** Let $𝑫 _ {1}$ and $𝑫 _ {2}$ be defined as in the previous exercise.

(a) In the OLS regression

$$
    𝒀=𝑫 _ {1} \widehat{\gamma} _ {1}+𝑫 _ {2} \widehat{\gamma} _ {2}+\widehat{𝒖},
$$

show that $\widehat{\gamma} _ {1}$ is the sample mean of the dependent variable among the men of the sample $\left(\bar{Y} _ {1}\right)$, and that $\widehat{\gamma} _ {2}$ is the sample mean among the women $\left(\bar{Y} _ {2}\right)$.

(b) Let $𝑿(n \times k)$ be an additional matrix of regressors. Describe in words the transformations

$$
    \begin{aligned}
    & 𝒀^{\ast}=𝒀-𝑫 _ {1} \bar{Y} _ {1}-𝑫 _ {2} \bar{Y} _ {2} \cr
    & 𝑿^{\ast}=𝑿-𝑫 _ {1} \bar{X} _ {1}^{\prime}-𝑫 _ {2} \bar{X} _ {2}^{\prime}
    \end{aligned}
$$

where $\bar{X} _ {1}$ and $\bar{X} _ {2}$ are the $k \times 1$ means of the regressors for men and women, respectively.

(c) Compare $\widetilde{\beta}$ from the OLS regression

$$
    𝒀^{\ast}=𝑿^{\ast} \widetilde{\boldsymbol{\beta}}+\widetilde{𝒆}
$$

with $\widehat{\beta}$ from the OLS regression

$$
    𝒀=𝑫 _ {1} \widehat{\alpha} _ {1}+𝑫 _ {2} \widehat{\alpha} _ {2}+𝑿 \widehat{\boldsymbol{\beta}}+\widehat{𝒆} .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n = n _ {1} + n _ {2}$ with $n _ {1} \ge 1$ and $n _ {2} \ge 1$ so the group means $\bar{Y} _ {1}, \bar{Y} _ {2}, \bar{X} _ {1}, \bar{X} _ {2}$ in parts (a)–(b) are well-defined, and in part (c) additionally assume $n \ge k + 2$ and $\mathop{\mathrm{rank}}\nolimits([𝑫 _ {1}\mkern5mu 𝑫 _ {2}\mkern5mu 𝑿]) = k + 2$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿^{\ast}) = k$) so both $\widetilde{\beta}$ and $\widehat{\beta}$ exist uniquely.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1471-1495; manuscript p. 94-95.
