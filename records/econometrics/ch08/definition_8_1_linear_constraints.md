[Econometrics: records](../README.md) / [`ch08`](README.md)

### Definition (8.1 linear constraints)

**Depends on:** none

**Statement.**
In general, a set of $q$ linear constraints on $\beta$ takes the form

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

where $𝑹$ is $k \times q, \mathop{\mathrm{rank}}\nolimits(𝑹)=q\lt k$, and $𝒄$ is $q \times 1$. The assumption that $𝑹$ is full rank means that the constraints are linearly independent (there are no redundant or contradictory constraints). We define the restricted parameter space $B$ as the set of values of $\beta$ which satisfy (8.1), that is

$$
    B=\left\lbrace\beta: 𝑹^{\prime} \beta=𝒄\right\rbrace .
$$

Sometimes we will call (8.1) a **constraint** and sometimes a **restriction**. They are the same thing. Similarly sometimes we will call estimators which satisfy (8.1) **constrained estimators** and sometimes **restricted estimators**. They mean the same thing.

**Note (addendum).** Mathematical completion: For $𝑹 \in ℝ^{k \times q}$ and $𝒄 \in ℝ^{q}$ ($1 \le q \le k$; the boundary case $q = k$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = k$ is also algebraically valid and collapses $B$ to the singleton $\lbrace(𝑹^{\prime})^{-1}𝒄\rbrace$), full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ implies that the linear map $\beta \mapsto 𝑹^{\prime}\beta$ is surjective onto $ℝ^{q}$ with $𝑹^{\prime}𝑹 \gt 0$. Consequently, the restricted parameter space $B = \lbrace\beta \in ℝ^{k} : 𝑹^{\prime}\beta = 𝒄\rbrace$ is a nonempty closed convex affine subspace of dimension $k - q$ admitting the explicit affine parameterization $B = \lbrace\beta _ {0} + 𝑹 _ {\perp}\theta : \theta \in ℝ^{k-q}\rbrace$, where $\beta _ {0} = 𝑹(𝑹^{\prime}𝑹)^{-1}𝒄 \in B$ and the columns of $𝑹 _ {\perp} \in ℝ^{k \times (k-q)}$ form a basis of $\ker(𝑹^{\prime})$. By the Rouché–Capelli theorem, dropping $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ allows either contradictory constraints ($𝒄 \notin \mathop{\mathrm{col}}\nolimits(𝑹^{\prime})$, so $B = \emptyset$, e.g. $𝑹 = (1, 1)$ with $𝒄 = (0, 1)^{\prime}$) or redundant constraints under which $𝑹^{\prime}(𝑿^{\prime}𝑿)^{-1}𝑹$ is singular.

**Note.** Section 8.1 Introduction. Source passage: Ch_08/Ch_08.md, lines 27-39; manuscript p. 196.
