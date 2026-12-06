[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition 17.1

**Depends on:** none

**Statement.**
**Definition 17.1** A (second-order) **kernel function** $K(u)$ satisfies

1. $0 \leq K(u) \leq \bar{K}\lt\infty$,
2. $K(u)=K(-u)$,

3. $\int _ {-\infty}^{\infty} K(u) d u=1$,
4. $\int _ {-\infty}^{\infty}\vert u\vert^{r} K(u) d u\lt\infty$ for all positive integers $r$.

**Note (printed slip).** The paragraph after the definition refers to “Assumption 17.1.4”. It discusses item 4 of this definition.

**Note (addendum).** Mathematical completion: Implicitly $K : ℝ \to ℝ$ is assumed Borel measurable (cf. companion `hansen_2022_econometrics :: Definition 19.1`). Items 1 and 3 imply $K \in L^p(ℝ)$ for every $p \in [1, \infty]$ (Bass (2024, Proposition 15.1)) since $\int _ {-\infty}^\infty K(u)^p\thinspace du \le \bar{K}^{p-1}\int _ {-\infty}^\infty K(u)\thinspace du = \bar{K}^{p-1} \lt \infty$ (in particular $R _ K = \int _ {-\infty}^\infty K(u)^2\thinspace du \le \bar{K} \lt \infty$ and $\int _ {-\infty}^\infty \vert K(u)\vert^{2+\delta}\thinspace du \lt \infty$ for all ${\delta \gt 0}$). Symmetry (item 2) together with absolute moment finiteness (item 4) ensures that all odd moments exist in $L^1(ℝ)$ and vanish ($\int _ {-\infty}^\infty u^{2k-1} K(u)\thinspace du = 0$ for every integer $k \ge 1$ by `Theorem 2.16`), while items 1 and 3 force the second moment $\mu _ 2(K) := \int _ {-\infty}^\infty u^2 K(u)\thinspace du$ to be strictly positive (as $u^2 K(u) = 0$ a.e. would imply $K = 0$ a.e., contradicting $\int _ {-\infty}^\infty K(u)\thinspace du = 1$). Note the order-indexing convention in the literature: in econometrics (and Li and Racine (2007, Section 1.11)), a symmetric kernel of even order $s \ge 2$ satisfies $\int _ {-\infty}^\infty K(u)\thinspace du = 1$, $\int _ {-\infty}^\infty u^j K(u)\thinspace du = 0$ for $1 \le j \le s - 1$, and $\int _ {-\infty}^\infty u^s K(u)\thinspace du \ne 0$, which corresponds to an $\text{order-}\ell$ kernel with $\ell = s - 1$ in Tsybakov (2009, Definition 1.3) and Tsybakov (2009, Proposition 1.3) (explicitly constructible on $[-1, 1]$ via Legendre polynomials). Whenever $s \ge 4$ (${\ell \ge 2}$ in Tsybakov (2009, Definition 1.3)), setting $j = 2$ forces $\int _ {-\infty}^\infty u^2 K(u)\thinspace du = 0$, so $K$ must take strictly negative values on a set of positive Lebesgue measure (violating item 1) and $\widehat{f}(x)$ can be negative in finite samples (curable in $L^2$ without increasing risk via $\widehat{f}^+(x) := \max(\widehat{f}(x), 0)$, normalized if unit mass is required; Tsybakov (2009, Section 1.2.2)).

**Note.** Section 17.3 describes these conditions as a bounded symmetric probability density with all positive integer moments finite. Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 49-55; manuscript p. 337-338.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (4) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
