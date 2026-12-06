[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition (17.7 asymptotic integrated mean squared error)

**Depends on:** Definition (17.7 roughness of the second derivative), Definition (17.7 integrated mean squared error)

**Statement.**
The leading term

$$
    \text { AIMSE }=\frac{1}{4} R\left(f^{\prime \prime}\right) h^{4}+\frac{R _ {K}}{n h} \qquad (17.10)
$$

is called the **asymptotic integrated mean squared error**. The AIMSE is an asymptotic approximation to the IMSE. In nonparametric theory is it common to use AIMSE to assess precision.

**Note (addendum).** Mathematical completion: Formula (17.10) assumes $n \ge 1$, $h \gt 0$, $0 \lt R _ K \lt \infty$, $0 \lt R(f'') \lt \infty$, and a normalized second-order kernel satisfying `Definition 17.1` and `Definition 17.2` ($\mu _ 2(K) = \int _ {-\infty}^\infty u^2 K(u)\thinspace du = 1$; cf. `hansen_2022_econometrics :: Definition (19.8 AMSE and AIMSE)`); for an unnormalized second-order kernel satisfying `Definition 17.1`, the leading integrated squared-bias term carries a factor $\mu _ 2(K)^2$, giving $\mathop{\mathrm{AIMSE}}\nolimits(h) = \frac{1}{4}\mu _ 2(K)^2 R(f'') h^4 + \frac{R _ K}{nh}$. Remarkably, by Tsybakov (2009, Proposition 1.4) and the argument of Tsybakov (2009, Proposition 1.5) and Tsybakov (2009, Theorem 1.3) at $\beta = 2$ (keeping the factor $\int _ 0^1 \tau\thinspace d\tau = \frac{1}{2}$ that Tsybakov's last step bounds by ${1}$, which sharpens his printed bias constant $R(f'')h^4$ to $\frac{1}{4}R(f'')h^4$), whenever $K$ satisfies `Definition 17.1` and `Definition 17.2` ($K \ge 0$, $\mu _ 2(K) = 1$) and $f \in H^2(ℝ)$, $\mathop{\mathrm{AIMSE}}\nolimits(h)$ is not merely an asymptotic approximation—it is an exact *non-asymptotic global upper bound* $\mathop{\mathrm{IMSE}}\nolimits(h) \le \frac{1}{4}R(f'')h^4 + \frac{R _ K}{nh}$ valid for every $n \ge 1$ and every $h \gt 0$.

**Note.** The kernel roughness is defined in (17.8). The first term is integrated squared bias and the second is integrated variance. Section 17.7 IMSE of Density Estimator. Source passage: Ch_17/Ch_17.md, lines 268-274; manuscript p. 344.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
