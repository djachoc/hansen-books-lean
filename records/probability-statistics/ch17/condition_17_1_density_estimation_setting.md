[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Condition (17.1 density estimation setting)

**Depends on:** none

**Regime.** Independent observations of a real-valued random variable with continuous density, evaluated in the interior of its support.

**Statement.**
In this chapter we focus on univariate density estimation. The setting is a real-valued random variable $X$ for which we have $n$ independent observations. The maintained assumption is that $X$ has a continuous density $f(x)$. The goal is to estimate $f(x)$ either at a single point $x$ or at a set of points in the interior of the support of $X$. For purposes of presentation we focus on estimation at a single point $x$.

**Note (addendum).** Mathematical completion: Unlike parametric density estimation inside a finite-dimensional family $\lbrace f(\cdot \mid \theta) : \theta \in \Theta \subseteq ℝ^k\rbrace$, nonparametric density estimation works over an infinite-dimensional subset of the Lebesgue density cone $𝒫 _ {\mathrm{ac}} := \lbrace f \in L^1(ℝ) : f \ge 0 \text{ a.e.},\thinspace \int _ {-\infty}^\infty f(v)\thinspace dv = 1\rbrace$ (`Definition 2.8` and `Definition (11.1 nonparametric distribution)`; cf. `hansen_2022_econometrics :: Definition (19.1 nonparametric regression model)` and `hansen_2022_econometrics :: Definition (20.1 series least squares estimator)`). Although the text states only $\text{"}n$ independent observations\", all expectation, variance, IMSE, and central limit results from Section 17.4 onward require $X _ 1, \dots, X _ n$ ($n \ge 1$) to be independent and identically distributed (i.i.d.) on a probability space $(\Omega, ℱ, ℙ)$ (`Definition 6.2`) with common Borel probability law $dℙ _ X(v) = f(v)\thinspace dv$. Requiring $f$ to be continuous on all of $ℝ$ excludes densities with boundary jumps on bounded support (such as the uniform density on $[0, 1]$ in `Exercise 17.3`); accordingly, the pointwise results (`Theorem 17.1`, `Theorem 17.2`, `Theorem 17.6`, `Theorem 17.7`, and `Theorem 17.8`) only require continuity of $f$ (or $f''$) on an open neighborhood $𝒩$ of an interior point $x$ of $\mathop{\mathrm{supp}}\nolimits(f) := \overline{\lbrace v \in ℝ : f(v) \gt 0\rbrace}$. At a boundary point of compact support, by contrast, a symmetric kernel integrates over only half its support inside $\mathop{\mathrm{supp}}\nolimits(f)$ and incurs $O(1)$ bias (converging to $\frac{1}{2}f(x+)$ at a jump discontinuity and $O(h)$ bias if $f$ vanishes continuously at the boundary; compare the local-constant vs. local-linear boundary analysis in `hansen_2022_econometrics :: Theorem 19.5` and `hansen_2022_econometrics :: Theorem 19.6`, and regression-discontinuity manipulation testing via boundary density jumps in `hansen_2022_econometrics :: Definition (21.9 McCrary density discontinuity test)`).

**Note.** Section 17.1 Introduction. Source passage: Ch_17/Ch_17.md, lines 12-12; manuscript p. 336.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
