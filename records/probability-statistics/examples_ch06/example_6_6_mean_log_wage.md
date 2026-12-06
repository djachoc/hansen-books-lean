[Probability and Statistics: records](../README.md) / [`examples_ch06`](README.md)

### Example (6.6 mean log wage)

**Depends on:** Example (Section 6.3 March 2009 CPS), Definition (6.6 analog estimator of a transformed mean), Theorem 2.12

**Statement.**
As another example, consider the parameter $\theta=\mu _ {\log (X)}=𝔼[\log (X)]$. The analog estimator is

$$
    \widehat{\theta}=\bar{X} _ {\log (X)}=\frac{1}{n} \sum _ {i=1}^{n} \log \left(X _ {i}\right) .
$$

It is very common in economic applications to work with variables in logarithmic scale. This is done for a number of reasons, including that it makes differences proportionate rather than linear. In our example data set the estimate is

$$
    \bar{X} _ {\log (\text { wage })}=3.13 .
$$

It is important to recognize that this is not $\log (\bar{X})$. Indeed Jensen's inequality (Theorem 2.12) shows that $\bar{X} _ {\log \text { (wage) }}\lt\log (\bar{X})$. In this application $3.13\lt3.25 \simeq \log (25.73)$.

**Note (addendum).** Mathematical completion: Well-posedness of $\theta = 𝔼[\log(X)]$ and $\bar{X} _ {\log(X)} = \frac{1}{n}\sum _ {i=1}^{n}\log(X _ {i})$ requires $n \ge 1$, strictly positive support $ℙ(X \gt 0) = 1$ (so $X _ {i} \gt 0$ a.s. for all $i$), and $𝔼\vert\log(X)\vert \lt \infty$. In the comparison with $\log(\bar{X} _ {n})$, Theorem 2.12 (Discrete Jensen's inequality; companion `hansen_2022_econometrics :: Result (Jensen's Inequality B.2)`) applied to the strictly convex function $x \mapsto -\log(x)$ on $(0, \infty)$ with equal weights ${1}/n$ yields the weak inequality $\frac{1}{n}\sum _ {i=1}^{n}\log(X _ {i}) \le \log(\bar{X} _ {n})$ in general; the strict inequality $\bar{X} _ {\log(X)} \lt \log(\bar{X} _ {n})$ holds if and only if $n \ge 2$ and $X _ {1}, \dots, X _ {n}$ are not all equal (if $X _ {1} = \dots = X _ {n} = c \gt 0$, equality holds).

**Note.** Section 6.6 Expected Value of Transformations. Source passage: Ch_06/Ch_06.md, lines 159-171; manuscript p. 133.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
