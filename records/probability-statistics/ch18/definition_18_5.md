[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition 18.5

**Depends on:** Definition (18.2 sample average function), Definition 18.1

**Statement.**
**Definition 18.5** The sample average $\bar{g} _ {n}(\theta)$ defined in (18.1) satisfies the **uniform law of large numbers (ULLN)** over $\Theta$ if

$$
    \sup _ {\theta \in \Theta}\left\Vert\bar{g} _ {n}(\theta)-g(\theta)\right\Vert \underset{p}{\longrightarrow} 0 \text {. }
$$

**Referenced equations:**

$$
    \bar{g} _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}, \theta\right) . \qquad (18.1)
$$

**Note (addendum).** Mathematical completion: Well-posedness of the population limit $g(\theta) := 𝔼[g(X _ {1}, \theta)] \in ℝ^{d}$ requires $𝔼\Vert g(X _ {1}, \theta)\Vert \lt \infty$ for every $\theta \in \Theta$, and just as in Definition 18.1, when $\Theta$ is uncountable the convergence $\sup _ {\theta \in \Theta}\Vert\bar{g} _ {n}(\theta) - g(\theta)\Vert \xrightarrow{p} 0$ requires either sample-path separability ensuring $(\Omega, ℱ)$-measurability of the supremum or interpretation in Hoffmann-Jørgensen outer probability $ℙ^{\ast}$ (weak $P$-Glivenko-Cantelli; under i.i.d. sampling with an integrable envelope, reverse-submartingale convergence in Kosorok (2008, Lemma 8.16) upgrades outer convergence in probability to outer almost-sure convergence as in van der Vaart and Wellner (2023, Section 2.4)). For the companion M-estimation ULLN formulation, see `hansen_2022_econometrics :: Definition 22.1` and `hansen_2022_econometrics :: Theorem 22.2`.

**Note.** Here $g(\theta) = 𝔼[g(X, \theta)]$. The sentence immediately following the definition records that in the empirical process literature $\bar{g} _ {n}(\theta)$ satisfying the ULLN is also called Glivenko-Cantelli. Section 18.5 Uniform Law of Large Numbers. Source passage: Ch_18/Ch_18.md, lines 162-166; manuscript p. 362.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (3) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)
