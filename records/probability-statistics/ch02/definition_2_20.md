[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.20

**Depends on:** none

**Statement.**
**Definition 2.20** The function $g(x)$ is **convex** if for any $\lambda \in[0,1]$ and all $x$ and $y$

$$
    g(\lambda x+(1-\lambda) y) \leq \lambda g(x)+(1-\lambda) g(y) .
$$

The function is **concave** if

$$
    \lambda g(x)+(1-\lambda) g(y) \leq g(\lambda x+(1-\lambda) y) .
$$

**Note (addendum).** Mathematical completion: Implicitly, the domain of $g$ must be a convex subset—an interval $I \subset ℝ$, not necessarily all of $ℝ$, as in $\log x$ on $(0, \infty)$ and $x^{1/2}$ on $[0, \infty)$ in `Example (2.18 convexity and concavity)`—so that $\lambda x + (1 - \lambda)y \in I$ for all $x, y \in I$ and $\lambda \in [0, 1]$ (`ConvexOn ℝ I g` and `ConcaveOn ℝ I g` in Mathlib; see Davidson (1994, Lemma 9.13)). Moreover, every convex or concave function $g : I \to ℝ$ on an interval $I$ has finite non-decreasing left and right derivatives and is Lipschitz on compact subintervals of the interior $\mathop{\mathrm{int}}\nolimits(I)$ (hence continuous on $\mathop{\mathrm{int}}\nolimits(I){}$); since $I \setminus \mathop{\mathrm{int}}\nolimits(I)$ contains at most two endpoints, $g$ is automatically Borel measurable on $I$.

**Note.** Section 2.18 Jensen's Inequality. Source passage: Ch_02/Ch_02.md, lines 836-846; manuscript p. 42.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
