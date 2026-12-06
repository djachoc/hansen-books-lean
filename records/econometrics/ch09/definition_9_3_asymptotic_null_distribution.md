[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.3 asymptotic null distribution)

**Depends on:** Definition (9.2 test statistic and critical value), Definition 9.1

**Statement.**
For the reasons discussed in Chapter 7, in typical econometric models the exact sampling distributions of estimators and test statistics are unknown and hence we cannot explicitly calculate (9.4). Instead, we typically rely on asymptotic approximations. Suppose that the test statistic has an asymptotic distribution under $ℍ _ {0}$. That is, when $ℍ _ {0}$ is true

$$
    T \underset{d}{\longrightarrow} \xi \qquad (9.5)
$$

as $n \rightarrow \infty$ for some continuously-distributed random variable $\xi$. This is not a substantive restriction as most conventional econometric tests satisfy (9.5). Let $G(u)=ℙ[\xi \leq u]$ denote the distribution of $\xi$. We call $\xi$ (or $G$ ) the **asymptotic null distribution**.

**Referenced equations:**

$$
    ℙ\left[\text { Reject } ℍ _ {0} \mid ℍ _ {0} \text { true }\right]=ℙ\left[T\gt c \mid ℍ _ {0} \text { true }\right] . \qquad (9.4)
$$

**Note (addendum).** Mathematical completion: Formally, (9.5) means that for a fixed null data-generating law $P \in 𝒫 _ {0}$, $T _ {n} \xrightarrow{d} \xi _ {P}$ under $P^{\otimes n}$ (`Definition 6.2`), where "continuously-distributed" means $u \mapsto G _ {P}(u) := ℙ[\xi _ {P} \le u]$ is continuous on all of $ℝ$ ($ℙ[\xi _ {P} = u] = 0$ for every $u \in ℝ$, which requires no Lebesgue density though standard limits such as $\vert Z\vert$ and $\chi _ {q}^{2}$ possess continuous densities on $(0, \infty){}$).

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 91-97; manuscript p. 223.
