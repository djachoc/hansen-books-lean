[Probability and Statistics: records](../README.md) / [`examples_ch06`](README.md)

### Example (6.7 geometric mean wage)

**Depends on:** Example (6.7 geometric mean estimator), Example (6.6 mean log wage), Example (6.5 mean wage and education)

**Statement.**
As another example, the sample geometric mean of the wage distribution is

$$
    \widehat{\beta}=\exp \left(\bar{X} _ {\text {log (wage) }}\right)=\exp (3.13) \simeq 22.9 .
$$

Note that the geometric mean is less than the arithmetic mean (in this example $\bar{X} _ {\text {wage }}=25.73$ ). This inequality is a consequence of Jensen's inequality. For strongly skewed distributions (such as wages) the geometric mean is often similar to the median of the distribution, and the latter is a better measure of the "typical" value in the distribution than the arithmetic mean. In this 20-observation sample the median is 23.55 which is indeed closer to the geometric mean than the arithmetic mean.

**Note (addendum).** Mathematical completion: For $n \ge 1$ and strictly positive observations $X _ {1}, \dots, X _ {n} \gt 0$, $\widehat{\beta} = \exp(\frac{1}{n}\sum _ {i=1}^{n}\log(X _ {i})) = (\prod _ {i=1}^{n}X _ {i})^{1/n}$; applying Theorem 2.12 to the strictly convex function $\exp$ at $u _ {i} = \log(X _ {i})$ gives $\widehat{\beta} = \exp(\frac{1}{n}\sum _ {i=1}^{n}u _ {i}) \le \frac{1}{n}\sum _ {i=1}^{n}\exp(u _ {i}) = \bar{X} _ {n}$ (the arithmetic-geometric mean inequality; companion `hansen_2022_econometrics :: Result (Geometric Mean Inequality B.4)`), with strict inequality $\widehat{\beta} \lt \bar{X} _ {n}$ if and only if $n \ge 2$ and $X _ {1}, \dots, X _ {n}$ are not all equal (and at the population level under $ℙ(X \gt 0) = 1$, $𝔼\vert X\vert \lt \infty$, and $𝔼\vert\log(X)\vert \lt \infty$, Theorem 2.9 / Bass (2024, Proposition 21.6) gives $\exp(𝔼[\log(X)]) \le 𝔼[X]$ with strict inequality unless $X$ is almost surely constant). Note also that for an even sample size ($n = 20$), the sample median interval (`Definition (11.13 empirical quantile interval)`) is $[X _ {(10)}, X _ {(11)}] = [23.08, 24.04]$, whose midpoint from the rounded entries of Table 6.1 is ${23.56}$ (reflecting ${23.55}$ prior to rounding).

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 245-251; manuscript p. 134.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
