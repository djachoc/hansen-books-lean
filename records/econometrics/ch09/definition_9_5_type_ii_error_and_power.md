[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.5 Type II error and power)

**Depends on:** Definition 9.1, Definition 9.2, Definition (9.2 test statistic and critical value)

**Statement.**
A false acceptance of the null hypothesis $ℍ _ {0}$ (accepting $ℍ _ {0}$ when $ℍ _ {1}$ is true) is called a **Type II error**. The rejection probability under the alternative hypothesis is called the **power** of the test, and equals 1 minus the probability of a Type II error:

$$
    \pi(\theta)=ℙ\left[\text { Reject } ℍ _ {0} \mid ℍ _ {1} \text { true }\right]=ℙ\left[T\gt c \mid ℍ _ {1} \text { true }\right] .
$$

We call $\pi(\theta)$ the **power function** and is written as a function of $\theta$ to indicate its dependence on the true value of the parameter $\theta$.

**Note (addendum).** Mathematical completion: In semiparametric regression models where many distributions $P \in 𝒫 _ {1}$ share the same parameter value $\theta = r(\beta(P))$, the exact finite-sample power $\pi _ {n}(P) := P^{\otimes n}(T _ {n} \gt c) = 1 - P^{\otimes n}(T _ {n} \le c)$ is a functional of the full distribution $P$ (not solely $\theta$, e.g. through $𝑽 _ {\theta}(P)$ and higher moments), reducing to a function of $(\theta, 𝑽 _ {\theta})$ only in the Pitman local asymptotic limit (`Theorem 9.10`, `Theorem 9.11`); extending $P \mapsto \pi _ {n}(P)$ across all $P \in 𝒫$ unifies size on $𝒫 _ {0}$ and power on $𝒫 _ {1}$ (`hansen_2022_probabilitystatistics :: Definition 13.5`, `hansen_2022_probabilitystatistics :: Definition 13.7`).

**Note.** Section 9.5 Type II Error and Power. Source passage: Ch_09/Ch_09.md, lines 132-138; manuscript p. 225.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
