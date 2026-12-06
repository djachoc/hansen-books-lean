[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.3 Type I error and size)

**Depends on:** Definition 9.1, Definition (9.2 test statistic and critical value)

**Statement.**
A false rejection of the null hypothesis $ℍ _ {0}$ (rejecting $ℍ _ {0}$ when $ℍ _ {0}$ is true) is called a **Type I error**. The probability of a Type I error is called the **size** of the test.

$$
    ℙ\left[\text { Reject } ℍ _ {0} \mid ℍ _ {0} \text { true }\right]=ℙ\left[T\gt c \mid ℍ _ {0} \text { true }\right] . \qquad (9.4)
$$

The **uniform size** of the test is the supremum of (9.4) across all data distributions which satisfy $ℍ _ {0}$. A primary goal of test construction is to limit the incidence of Type I error by bounding the size of the test.

**Note (addendum).** Mathematical completion: In formal decision theory, for a model $𝒫 = 𝒫 _ {0} \sqcup 𝒫 _ {1}$, (9.4) evaluated at a specific $P \in 𝒫 _ {0}$ is the **null rejection probability** $\alpha _ {n}(P) := P^{\otimes n}(T _ {n} \gt c) \in [0, 1]$, whereas the exact finite-sample **uniform size** is $\mathop{\mathrm{Size}}\nolimits _ {n} := \sup _ {P \in 𝒫 _ {0}} P^{\otimes n}(T _ {n} \gt c)$ (`hansen_2022_probabilitystatistics :: Definition 13.6`, `hansen_2022_probabilitystatistics :: Definition 13.10`). Passing to $n \to \infty$, one always has $\sup _ {P \in 𝒫 _ {0}} \limsup _ {n \to \infty} P^{\otimes n}(T _ {n} \gt c) \le \limsup _ {n \to \infty} \sup _ {P \in 𝒫 _ {0}} P^{\otimes n}(T _ {n} \gt c) =: \mathop{\mathrm{AsySize}}\nolimits$ (`hansen_2022_probabilitystatistics :: Definition (13.17 uniform asymptotic size)`), and the inequality can be strict when nuisance parameters approach rank-deficiency or weak-identification boundaries (`hansen_2022_probabilitystatistics :: Result (13.17 failure of uniform size control)`; Andrews, Cheng, and Guggenberger (2020, Theorem 2.1)).

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 83-89; manuscript p. 223.

**Note (references).** (1) Andrews, Donald W. K., Xu Cheng, and Patrik Guggenberger (2020): “Generic results for establishing the asymptotic size of confidence sets and tests,” *Journal of Econometrics*, 218, 496-531. · [DOI 10.1016/j.jeconom.2020.04.027](https://doi.org/10.1016/j.jeconom.2020.04.027) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
