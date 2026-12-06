[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.3 Bernoulli log likelihood)

**Depends on:** Definition 10.5

**Statement.**
**Example**: $\pi(x \mid p)=p^{x}(1-p)^{1-x}$. The log mass function is $\log \pi(x)=x \log p+(1-x) \log (1-p)$. The log-likelihood function is

$$
    \ell _ {n}(p)=\sum _ {i=1}^{n} X _ {i} \log p+\left(1-X _ {i}\right) \log (1-p)=n \bar{X} _ {n} \log p+n\left(1-\bar{X} _ {n}\right) \log (1-p) .
$$

**Note (addendum).** Mathematical completion: Assumes binary observations $X _ {i} \in \lbrace0, 1\rbrace$ ($i = 1, \dots, n$) and interior parameter $p \in (0, 1)$ so $\log p$ and $\log(1 - p)$ are finite (extending to $p \in [0, 1]$ under $0\log 0 := 0$ and $1\log 0 := -\infty$; in the intermediate sum, read $\sum _ {i=1}^{n}(X _ {i}\log p + (1 - X _ {i})\log(1 - p))$ with both terms inside the summation); compare `hansen_2022_econometrics :: Definition (25.5 binary choice log-likelihood and MLE)`.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 111-115; manuscript p. 194.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
