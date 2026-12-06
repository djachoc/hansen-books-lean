[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.1 point hypothesis)

**Depends on:** none

**Statement.**
Hypothesis tests attempt to assess whether there is evidence contrary to a proposed restriction. Let $\theta=r(\beta)$ be a $q \times 1$ parameter of interest where $r: ℝ^{k} \rightarrow \Theta \subset ℝ^{q}$ is some transformation. For example, $\theta$ may be a single coefficient, e.g. $\theta=\beta _ {j}$, the difference between two coefficients, e.g. $\theta=\beta _ {j}-\beta _ {\ell}$, or the ratio of two coefficients, e.g. $\theta=\beta _ {j} / \beta _ {\ell}$.

A point hypothesis concerning $\theta$ is a proposed restriction such as

$$
    \theta=\theta _ {0} \qquad (9.1)
$$

where $\theta _ {0}$ is a hypothesized (known) value.

More generally, letting $\beta \in B \subset ℝ^{k}$ be the parameter space, a hypothesis is a restriction $\beta \in B _ {0}$ where $B _ {0}$ is a proper subset of $B$. This specializes to (9.1) by setting $B _ {0}=\left\lbrace\beta \in B: r(\beta)=\theta _ {0}\right\rbrace$.

**Note (addendum).** Mathematical completion: When $r$ has coordinate singularities (such as the ratio $\theta = \beta _ {j}/\beta _ {\ell}$), its domain must be restricted to $B \subseteq \lbrace\beta \in ℝ^{k} : \beta _ {\ell} \neq 0\rbrace$ rather than all of $ℝ^{k}$ so that $r : B \to \Theta \subseteq ℝ^{q}$ is everywhere well-defined. When $B \subseteq ℝ^{k}$ is closed (or Borel) and $r : B \to ℝ^{q}$ is continuous, the null parameter set $B _ {0} = \lbrace\beta \in B : r(\beta) = \theta _ {0}\rbrace = r^{-1}(\lbrace\theta _ {0}\rbrace)$ is closed in $B$ (and Borel measurable in $ℝ^{k}$); for $B _ {0}$ to be a nonempty proper subset of $B$ ($\emptyset \subsetneq B _ {0} \subsetneq B$), $\theta _ {0}$ must lie in the image $r(B)$ (feasibility) and $r$ must not be identically equal to $\theta _ {0}$ on $B$ (non-triviality).

**Note.** Section 9.1 Hypotheses. Source passage: Ch_09/Ch_09.md, lines 11-21; manuscript p. 221.
