[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.10 plug-in parameter transformation)

**Depends on:** Definition (7.1 linear projection coefficient)

**Statement.**
In most serious applications a researcher is actually interested in a specific transformation of the coefficient vector $\beta=\left(\beta _ {1}, \ldots, \beta _ {k}\right)$. For example, the researcher may be interested in a single coefficient $\beta _ {j}$ or a ratio $\beta _ {j} / \beta _ {l}$. More generally, interest may focus on a quantity such as consumer surplus which could be a complicated function of the coefficients. In any of these cases we can write the parameter of interest $\theta$ as a function of the coefficients, e.g. $\theta=r(\beta)$ for some function $r: ℝ^{k} \rightarrow ℝ^{q}$. The estimate of $\theta$ is

$$
    \widehat{\theta}=r(\widehat{\beta}) .
$$

**Note (addendum).** Mathematical completion: In nonlinear econometric applications such as coefficient ratios $\theta = \beta _ {j}/\beta _ {\ell}$ ($\beta _ {\ell} \ne 0$), $r$ is naturally defined only on an open subset $U \subseteq ℝ^{k}$ containing the true $\beta$ rather than all of $ℝ^{k}$. Extending $r : U \to ℝ^{q}$ Borel-measurably to $ℝ^{k} \to ℝ^{q}$ (for example by `Mathlib`'s division-by-zero convention $x/0 = 0$) makes $\widehat{\theta} = r(\widehat{\beta})$ a globally defined Borel-measurable random vector for every $n \ge 1$, while $ℙ(\widehat{\beta} \in U) \to 1$ whenever $\beta \in U$ ($U$ open) and $\widehat{\beta} \xrightarrow{p} \beta$.

**Note.** Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 629-633; manuscript p. 175.
