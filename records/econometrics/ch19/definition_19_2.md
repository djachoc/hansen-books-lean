[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition 19.2

**Depends on:** Definition 19.1

**Statement.**
**Definition 19.2** A **normalized kernel function** satisfies $\int _ {-\infty}^{\infty} u^{2} K(u) d u=1$.

**Note (addendum).** Mathematical completion: Because every kernel $K _ {0}$ satisfying `Definition 19.1` has strictly positive finite variance $\kappa _ {2}(K _ {0}) := \int _ {-\infty}^{\infty} u^{2}K _ {0}(u)\thinspace du \in (0, \infty)$, there is a unique positive scale transformation $K(u) = \kappa _ {2}(K _ {0})^{1/2} K _ {0}(\kappa _ {2}(K _ {0})^{1/2} u)$ producing a normalized kernel satisfying both `Definition 19.1` and `Definition 19.2` (cf. `hansen_2022_probabilitystatistics :: Definition 17.2`), and using $(K _ {0}, h _ {0})$ in (19.2) or local polynomial regression is algebraically identical to using $(K, h)$ with rescaled bandwidth $h = \kappa _ {2}(K _ {0})^{1/2}h _ {0}$. If an unnormalized kernel $K _ {0}$ with $\kappa _ {2}(K _ {0}) \ne 1$ is used directly at bandwidth $h$, the leading bias functions in `Theorem 19.1` and `Proposition 19.1` acquire the multiplicative factor $\kappa _ {2}(K _ {0})$ (i.e., $B _ {\mathrm{nw}}(x) = \kappa _ {2}(K _ {0})(\frac{1}{2}m''(x) + f(x)^{-1}f'(x)m'(x))$ and $B _ {\mathrm{LL}}(x) = \frac{1}{2}\kappa _ {2}(K _ {0})m''(x){}$), whereas the leading variance in `Theorem 19.2` retains the identical form $R _ {K _ {0}}\sigma^{2}(x)/(f(x)nh)$ with $R _ {K _ {0}} = \int _ {-\infty}^{\infty} K _ {0}(u)^{2}\thinspace du$.

**Note.** Section 19.3 Kernel Regression. Source passage: Ch_19/Ch_19.md, lines 64-64; manuscript p. 673.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
