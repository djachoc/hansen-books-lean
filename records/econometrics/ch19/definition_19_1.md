[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition 19.1

**Depends on:** none

**Statement.**
**Definition 19.1** A (second-order) **kernel function** $K(u)$ satisfies

1. $0 \leq K(u) \leq \bar{K}\lt\infty$,
2. $K(u)=K(-u)$,
3. $\int _ {-\infty}^{\infty} K(u) d u=1$,
4. $\int _ {-\infty}^{\infty}\vert u\vert^{r} K(u) d u\lt\infty$ for all positive integers $r$.

**Note (addendum).** Mathematical completion: Implicitly $K : ℝ \to ℝ$ is assumed Borel measurable (cf. `hansen_2022_probabilitystatistics :: Definition 17.1`). Items 1 and 3 imply $K \in L^{p}(ℝ)$ for every $p \in [1, \infty]$ since $\int _ {-\infty}^{\infty} K(u)^{p}\thinspace du \le \bar{K}^{p-1}\int _ {-\infty}^{\infty} K(u)\thinspace du = \bar{K}^{p-1} \lt \infty$; in particular, the roughness $R _ {K} = \int _ {-\infty}^{\infty} K(u)^{2}\thinspace du$ satisfies $0 \lt R _ {K} \le \bar{K} \lt \infty$ ($R _ {K} \gt 0$ since $\int _ {-\infty}^{\infty} K(u)\thinspace du = 1$). Items 1, 3, and 4 imply $0 \lt \kappa _ {2}(K) := \int _ {-\infty}^{\infty} u^{2}K(u)\thinspace du \lt \infty$ (as $u^{2}K(u) = 0$ a.e. would force $K = 0$ a.e.), while symmetry (item 2) together with item 4 guarantees that all odd integer moments exist in $L^{1}(ℝ)$ and vanish: $\int _ {-\infty}^{\infty} u^{2m-1}K(u)\thinspace du = 0$ for every integer $m \ge 1$ (specifically $m = 1, 2$ in (19.32)). By contrast, higher-order bias-reducing kernels of even order ${\nu \ge 4}$ (used in semiparametric regression when regressor dimension $d \ge 4$; Robinson (1988, Section 3)) require $\int _ {-\infty}^{\infty} u^{j}K(u)\thinspace du = 0$ for $1 \le j \le \nu - 1$, which at $j = 2$ forces $K$ to take strictly negative values on a set of positive Lebesgue measure (violating item 1).

**Note.** The commentary immediately following Definition 19.1 explains that a kernel function is essentially a bounded probability density function symmetric about zero, and remarks (printing "Assumption 19.1.4" where Definition 19.1.4 is meant) that finiteness of all absolute moments is a convenient simplification satisfied by all standard kernels. Section 19.3 Kernel Regression. Source passage: Ch_19/Ch_19.md, lines 55-60; manuscript p. 673.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)
