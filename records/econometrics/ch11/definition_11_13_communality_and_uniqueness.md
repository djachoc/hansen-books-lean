[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.13 communality and uniqueness)

**Depends on:** Definition (11.13 factor model)

**Statement.**
The assumptions imply that the correlation matrix $\Sigma=𝔼\left[X X^{\prime}\right]$ equals

$$
    \Sigma=\Lambda \Lambda^{\prime}+\Psi . \qquad (11.24)
$$

The factor analysis literature often describes $\Lambda \Lambda^{\prime}$ as the **communality** and the idiosyncratic error matrix $\Psi$ as the **uniqueness**. The former is the portion of the variance which is explained by the factor model and the latter is the unexplained portion of the variance.

**Note (addendum).** Mathematical completion: Expanding $\Sigma = 𝔼[(\Lambda F + u)(\Lambda F + u)^{\prime}] = \Lambda 𝔼[FF^{\prime}]\Lambda^{\prime} + \Lambda 𝔼[Fu^{\prime}] + 𝔼[uF^{\prime}]\Lambda^{\prime} + 𝔼[uu^{\prime}]$ under $𝔼[FF^{\prime}] = 𝑰 _ {r}$ and $𝔼[Fu^{\prime}] = 0$ yields (11.24) $\Sigma = \Lambda\Lambda^{\prime} + \Psi$, where $\Lambda\Lambda^{\prime} \ge 0$ has $\mathop{\mathrm{rank}}\nolimits(\Lambda\Lambda^{\prime}) = \mathop{\mathrm{rank}}\nolimits(\Lambda) \le r$ and ${\Psi \ge 0}$ (with ${\Sigma \gt 0}$ strictly positive definite whenever ${\Psi \gt 0}$, since $c^{\prime}\Sigma c = \Vert\Lambda^{\prime}c\Vert^{2} + c^{\prime}\Psi c \ge c^{\prime}\Psi c \gt 0$ for all $c \in ℝ^{k} \setminus \lbrace0\rbrace$).

**Note.** Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 873-879; manuscript p. 323.
