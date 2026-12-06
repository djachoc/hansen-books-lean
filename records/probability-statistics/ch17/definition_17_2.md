[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition 17.2

**Depends on:** Definition 17.1

**Statement.**
**Definition 17.2** A **normalized kernel function** satisfies $\int _ {-\infty}^{\infty} u^{2} K(u) d u=1$.

**Note (addendum).** Mathematical completion: Because any kernel $K _ 0$ satisfying `Definition 17.1` has strictly positive finite variance $\sigma _ 0^2 := \mu _ 2(K _ 0) = \int _ {-\infty}^\infty u^2 K _ 0(u)\thinspace du \in (0, \infty)$, there is a unique positive scale transformation $K(u) = \sigma _ 0 K _ 0(\sigma _ 0 u)$ producing a normalized kernel satisfying both `Definition 17.1` and `Definition 17.2` ($\int _ {-\infty}^\infty u^2 K(u)\thinspace du = \sigma _ 0^{-2}\int _ {-\infty}^\infty v^2 K _ 0(v)\thinspace dv = 1$, with roughness $R _ K = \sigma _ 0 R _ {K _ 0}$; cf. `hansen_2022_econometrics :: Definition 19.2`). Many probability and nonparametric monographs (including Silverman (1986), Li and Racine (2007), and Tsybakov (2009)) instead standardize compactly supported kernels to $[-1, 1]$ with $\mu _ 2(K _ 0) \ne 1$: for any unnormalized second-order kernel $K _ 0$ satisfying `Definition 17.1`, the second-order bias in (17.5) generalizes to $\frac{1}{2}\mu _ 2(K _ 0) f''(x) h^2$, the AIMSE in (17.10) becomes $\frac{1}{4}\mu _ 2(K _ 0)^2 R(f'') h^4 + \frac{R _ {K _ 0}}{nh}$, the AIMSE-optimal bandwidth in (17.11) becomes $h _ 0(K _ 0) = \left(\frac{R _ {K _ 0}}{\mu _ 2(K _ 0)^2 R(f'')}\right)^{1/5} n^{-1/5} = \sigma _ 0^{-1} h _ 0(K)$, and the normal-reference constant in (17.12) becomes $C _ {K _ 0} = \left(\frac{8\sqrt{\pi} R _ {K _ 0}}{3\mu _ 2(K _ 0)^2}\right)^{1/5} = \sigma _ 0^{-1} C _ K$.

**Note.** Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 61-61; manuscript p. 338.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (3) Silverman, Bernard W. (1986): *Density Estimation for Statistics and Data Analysis*. London: Chapman and Hall. · [Digital reprint DOI 10.1201/9781315140919](https://doi.org/10.1201/9781315140919) · [Print ISBN 0-412-24620-1](https://openlibrary.org/isbn/0412246201) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
