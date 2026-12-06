[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Definition (12.7 equality-constrained minimum)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
**Equality Constraints**. The general problem is

$$
    x _ {0}=\underset{x}{\mathop{\mathrm{argmin}}\nolimits} f(x)
$$

subject to

$$
    h(x)=0 .
$$

**Note (addendum).** Mathematical completion: For $f : U \to ℝ$ and $h : U \to ℝ^{\ell}$ on $U \subseteq ℝ^{m}$ (cf. `hansen_2022_econometrics :: Definition (8.14 nonlinear equality constraint)` and `hansen_2022_econometrics :: Definition (8.14 nonlinearly constrained estimators)`), writing $x _ {0} = \mathop{\mathrm{argmin}}\nolimits _ {x \in U : h(x) = 0}f(x)$ presupposes that the feasible set $ℱ = \lbrace x \in U : h(x) = 0\rbrace$ is nonempty; if $U$ is closed, $h$ is continuous (so $ℱ$ is closed), and $f$ is continuous and coercive on $ℱ$ (so the sublevel set $\lbrace x \in ℱ : f(x) \le f(\bar{x})\rbrace$ is compact for $\bar{x} \in ℱ$), a global constrained minimizer exists by Weierstrass's theorem (Magnus and Neudecker (2019, Theorem 7.1)). Whenever $h$ is nonlinear, $ℱ$ is generally nonconvex even if the components of $h$ are convex, so global uniqueness is typically guaranteed when $h(x) = 𝑨x - b$ is affine and $f$ is strictly convex on $ℱ$ (Magnus and Neudecker (2019, Theorem 7.13)).

**Note.** Section 12.7 Constrained Optimization. Source passage: Ch_12/Ch_12.md, lines 630-640; manuscript p. 266.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
