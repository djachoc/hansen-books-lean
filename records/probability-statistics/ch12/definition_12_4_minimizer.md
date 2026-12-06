[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Definition (12.4 minimizer)

**Depends on:** none

**Statement.**
The **minimizer** of a function $f(x)$ is

$$
    x _ {0}=\underset{x}{\mathop{\mathrm{argmin}}\nolimits} f(x) .
$$

The maximum likelihood estimator, for example, is the $\text{minimizer}{ }^{1}$ of the negative log-likelihood function.

${ }^{1}$ Most optimization software is written to minimize rather than maximize a function. We will follow this convention. There is no loss of generality since the maximizer of $f(x)$ is the minimizer of $-f(x)$.

**Note (addendum).** Mathematical completion: For $f : \Theta \to ℝ$ on $\Theta \subseteq ℝ$, $\mathop{\mathrm{argmin}}\nolimits _ {x \in \Theta}f(x) := \lbrace x _ {0} \in \Theta : \forall x \in \Theta,\thinspace f(x _ {0}) \le f(x)\rbrace$ is in general a set that may be empty (e.g., $f(x) = e^{-x}$ on $ℝ$ or $f(x) = x$ on $(0, 1){}$) or contain multiple points (e.g., $f(x) = \cos x$ on $ℝ$); writing $x _ {0} = \mathop{\mathrm{argmin}}\nolimits _ {x \in \Theta}f(x)$ (as in `Procedure (10.6 maximum likelihood estimation)` and `hansen_2022_econometrics :: Definition (22.1 m-estimator and criterion function)`) presupposes existence — guaranteed when $\Theta$ is nonempty compact and $f$ is continuous (or lower semicontinuous) by Weierstrass's theorem (Magnus and Neudecker (2019, Theorem 7.1)) — and uniqueness, guaranteed if $f$ is strictly convex or strictly quasiconvex (i.e., $f(\lambda x + (1 - \lambda)y) \lt \max(f(x), f(y))$ for $x \ne y$ and $\lambda \in (0, 1){}$) on convex $\Theta$, since two minimizers $x \ne y$ would give $f(\frac{x + y}{2}) \lt f(x)$. For calculus-based methods at an interior local minimizer $x _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, differentiability implies $f^{\prime}(x _ {0}) = 0$ (Magnus and Neudecker (2019, Theorem 7.2); interiority is essential, as $f(x) = x$ on $[0, 1]$ is minimized at ${0}$ with $f^{\prime}(0) = 1 \ne 0$); if $f \in C^{2}$ near $x _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, then $f^{\prime\prime}(x _ {0}) \ge 0$ is necessary while $f^{\prime}(x _ {0}) = 0$ and $f^{\prime\prime}(x _ {0}) \gt 0$ are sufficient for a strict local minimum (Magnus and Neudecker (2019, Theorem 7.4); $f(x) = x^{4}$ and $f(x) = \pm x^{3}, -x^{4}$ show neither condition is reversible when $f^{\prime\prime}(0) = 0$).

**Note.** Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 222-228, 821-821; manuscript p. 254.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
