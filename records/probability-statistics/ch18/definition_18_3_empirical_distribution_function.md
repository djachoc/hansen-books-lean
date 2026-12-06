[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition (18.3 empirical distribution function)

**Depends on:** Definition (18.2 sample average function), Definition (11.12 empirical distribution function)

**Statement.**
Empirical process theory arose from the study of the empirical distribution function (EDF)

$$
    F _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left\lbrace X _ {i} \leq \theta\right\rbrace . \qquad (18.3)
$$

As discussed in Section 11.12, this is an estimator of the distribution function $F(\theta)=𝔼[\mathbb{1}\lbrace X \leq \theta\rbrace]$. The EDF (18.3) is an example of (18.1) with $g(x, \theta)=\mathbb{1}\lbrace x \leq \theta\rbrace$.

**Referenced equations:**

$$
    \bar{g} _ {n}(\theta)=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}, \theta\right) . \qquad (18.1)
$$

**Note (addendum).** Mathematical completion: For every realization $\omega \in \Omega$, $\theta \mapsto F _ {n}(\theta)(\omega)$ is a genuine right-continuous nondecreasing cumulative distribution function on $ℝ$ (`Definition 2.7` and `Definition (11.12 empirical distribution function)`), equal to the CDF of the discrete empirical probability measure $ℙ _ {n} = \frac{1}{n}\sum _ {i=1}^{n}\delta _ {X _ {i}(\omega)}$; in companion resampling theory, plugging $F _ {n}$ into a statistical functional defines the nonparametric bootstrap distribution of `hansen_2022_econometrics :: Definition (10.9 bootstrap distribution)`.

**Note.** Section 18.3 Glivenko-Cantelli Theorem. Source passage: Ch_18/Ch_18.md, lines 34-40; manuscript p. 357.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
