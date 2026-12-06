[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.14 nonlinear equality constraint)

**Depends on:** Definition (8.1 linear constraints)

**Statement.**
In some cases it is desirable to impose nonlinear constraints on the parameter vector $\beta$. They can be written as

$$
    r(\beta)=0 \qquad (8.44)
$$

where $r: ℝ^{k} \rightarrow ℝ^{q}$. This includes the linear constraints (8.1) as a special case. An example of (8.44) which cannot be written as (8.1) is $\beta _ {1} \beta _ {2}=1$, which is (8.44) with $r(\beta)=\beta _ {1} \beta _ {2}-1$.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note (addendum).** Mathematical completion: When $r : ℝ^{k} \to ℝ^{q}$ is continuous, the feasible set $B = \lbrace\beta \in ℝ^{k} : r(\beta) = 0\rbrace$ is closed in $ℝ^{k}$, though generally nonconvex and potentially disconnected (for example, $B = \lbrace(\beta _ {1}, \beta _ {2})^{\prime} \in ℝ^{2} : \beta _ {1}\beta _ {2} - 1 = 0\rbrace$ is a two-branch hyperbola); the linear constraint (8.1) is the affine case $r(\beta) = 𝑹^{\prime}\beta - 𝒄$. When $1 \le q \lt k$ and $r$ is continuously differentiable on an open neighborhood $U$ of $\beta _ {0} \in B$ with $\mathop{\mathrm{rank}}\nolimits(\frac{\partial}{\partial\beta}r(\beta _ {0})^{\prime}) = q$, the Implicit Function Theorem (Magnus and Neudecker (2019, Theorem 7.14)) implies that $B \cap U$ is a $(k - q)$-dimensional $C^{1}$ submanifold of $ℝ^{k}$ with tangent space $\ker(\frac{\partial}{\partial\beta}r(\beta _ {0}))$ at $\beta _ {0}$.

**Note.** Section 8.14 Nonlinear Constraints. Source passage: Ch_08/Ch_08.md, lines 926-932; manuscript p. 215.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
