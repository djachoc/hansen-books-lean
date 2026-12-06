[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition (18.2 normalized sample average process)

**Depends on:** Definition (18.2 sample average function)

**Statement.**
We are also interested in the properties of the normalized average

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(\bar{g} _ {n}(\theta)-𝔼\left[\bar{g} _ {n}(\theta)\right]\right)=\frac{1}{\sqrt{n}} \sum _ {i=1}^{n}\left(g\left(X _ {i}, \theta\right)-𝔼\left[g\left(X _ {i}, \theta\right)\right]\right) \qquad (18.2)
$$

as a function over $\theta \in \Theta$.

**Referenced equations:**

$$
    \bar{g} _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}, \theta\right) . \qquad (18.1)
$$

**Note (addendum).** Mathematical completion: Existence of $𝔼[\bar{g} _ {n}(\theta)]$ and $𝔼[g(X _ {i}, \theta)]$ requires componentwise integrability $𝔼\Vert g(X _ {1}, \theta)\Vert \lt \infty$ for every $\theta \in \Theta$, under which finite-sum linearity of expectation and identical distribution of $X _ {1}, \dots, X _ {n}$ give $𝔼[\bar{g} _ {n}(\theta)] = \frac{1}{n}\sum _ {i=1}^{n}𝔼[g(X _ {i}, \theta)] = 𝔼[g(X _ {1}, \theta)]$; in empirical process notation (van der Vaart and Wellner (2023, Section 2.1)), $\nu _ {n}(\theta) = 𝔾 _ {n}g(\cdot, \theta) := \sqrt{n}(ℙ _ {n} - P)g(\cdot, \theta)$ where $ℙ _ {n} = n^{-1}\sum _ {i=1}^{n}\delta _ {X _ {i}}$ and $P$ is the law of $X _ {1}$. Finite-dimensional asymptotic normality in Section 18.6 further requires finite second moments $𝔼\Vert g(X _ {1}, \theta)\Vert^{2} \lt \infty$ for all $\theta \in \Theta$; in companion M-estimation asymptotic normality proofs (extending Theorem 10.9), $g(x, \theta)$ is the score function of `hansen_2022_econometrics :: Definition (22.6 score functions)` analyzed in `hansen_2022_econometrics :: Theorem 22.5` and `hansen_2022_econometrics :: Theorem 22.6`.

**Note.** Section 18.2 Framework. Source passage: Ch_18/Ch_18.md, lines 23-29; manuscript p. 356.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)
