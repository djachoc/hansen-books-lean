[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.9 moment equation estimator)

**Depends on:** none

**Statement.**
This class of estimators take the following form. We have a parameter $\beta \in ℝ^{k}$ and a $k \times 1$ function $m(x, \beta)$ which is a function of the random variable and the parameter. The model states that the expectation of the function is known and is normalized so that it equals zero. Thus

$$
    𝔼[m(X, \beta)]=0 .
$$

The sample version of the moment function is

$$
    \bar{m} _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n} m\left(X _ {i}, \beta\right) .
$$

The method of moments estimator $\widehat{\beta}$ is the value which solves the $k$ nonlinear equations

$$
    \bar{m} _ {n}(\widehat{\beta})=0 .
$$

**Note (addendum).** Mathematical completion: Chapter 11 treats the just-identified Z-estimator setting where $\dim m(x, \beta) = \dim \beta = k$ (generalized to overidentified $\ell \ge k$ GMM minimization in `hansen_2022_econometrics :: Definition (13.2 moment equation model)`, `hansen_2022_econometrics :: Definition (13.3 method of moments estimator)`, and `hansen_2022_econometrics :: Definition 13.1`). Well-posedness over a parameter space $B \subseteq ℝ^{k}$ requires $x \mapsto m(x, \beta)$ to be Borel measurable with $𝔼\Vert m(X, \beta)\Vert \lt \infty$ for each $\beta \in B$. In finite samples, the nonlinear system $\bar{m} _ {n}(\beta) = 0$ on $B$ may admit no exact root or multiple roots; rigorously, one defines $\widehat{\beta} _ {n} \in B$ as a Borel-measurable approximate-zero estimator satisfying $\Vert\bar{m} _ {n}(\widehat{\beta} _ {n})\Vert \le \inf _ {\beta \in B}\Vert\bar{m} _ {n}(\beta)\Vert + o _ {p}(1)$ for consistency (van der Vaart (1998, Theorem 5.9)) or $\Vert\bar{m} _ {n}(\widehat{\beta} _ {n})\Vert = o _ {p}(n^{-1/2})$ for $\sqrt{n}$-normality (van der Vaart (1998, Theorem 5.21)), which coincides with any exact root in $B$ whenever $\bar{m} _ {n}(\beta) = 0$ is solvable (an event of probability tending to ${1}$ under the interior full-rank conditions of Theorem 11.4).

**Note.** Section 11.9 Moment Equations. Source passage: Ch_11/Ch_11.md, lines 668-684; manuscript p. 237.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
