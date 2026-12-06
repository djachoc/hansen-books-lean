[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.5 group-penalized ridge regression)

**Depends on:** Definition (29.5 ridge regression estimator)

**Statement.**
It is straightforward to generalize ridge regression to allow different penalties on different groups of regressors. Take the model

$$
    Y=X _ {1}^{\prime} \beta _ {1}+\cdots+X _ {G}^{\prime} \beta _ {G}+e
$$

and minimize the SSE subject to the penalty

$$
    \lambda _ {1} \beta _ {1}^{\prime} \beta _ {1}+\cdots+\lambda _ {G} \beta _ {G}^{\prime} \beta _ {G} .
$$

The solution is

$$
    \widehat{\beta} _ {\text {ridge }}=\left(𝑿^{\prime} 𝑿+\Lambda\right)^{-1} 𝑿^{\prime} 𝒀
$$

where

$$
    \Lambda=\mathop{\mathrm{diag}}\nolimits\left\lbrace\lambda _ {1} 𝑰 _ {p _ {1}}, \ldots, \lambda _ {G} 𝑰 _ {p _ {G}}\right\rbrace .
$$

This allows some coefficients to be penalized more (or less) than other coefficients. This added flexibility comes at the cost of selecting the ridge parameters $\lambda=\left(\lambda _ {1}, \ldots, \lambda _ {G}\right)$. One important special case is $\lambda _ {1}=0$, thus one group of coefficients are not penalized. With $G=2$ this partitions the coefficients into two groups: penalized and non-penalized.

**Note (addendum).** Mathematical completion: With $\Lambda = \mathop{\mathrm{diag}}\nolimits\lbrace\lambda _ {1}𝑰 _ {p _ {1}}, \dots, \lambda _ {G}𝑰 _ {p _ {G}}\rbrace$ and $\lambda _ {g} \ge 0$, $𝑿^{\prime}𝑿 + \Lambda$ is symmetric positive definite (hence invertible) if and only if $\ker(𝑿) \cap \ker(\Lambda) = \lbrace0\rbrace$: indeed, $b^{\prime}(𝑿^{\prime}𝑿 + \Lambda)b = \Vert 𝑿b\Vert _ {2}^{2} + \sum _ {g=1}^{G}\lambda _ {g}\Vert b _ {g}\Vert _ {2}^{2} = 0 \iff 𝑿b = 0 \text{ and } \lambda _ {g}b _ {g} = 0 \text{ for all } g$. When $\lambda _ {g} \gt 0$ for every $g$, invertibility holds unconditionally even for $p \gt n$; in the leading partial-penalization case $\lambda _ {1} = 0$ and $\lambda _ {2}, \dots, \lambda _ {G} \gt 0$ (e.g., an unpenalized intercept or focus regressors $𝑿 _ {1} \in ℝ^{n \times p _ {1}}$), invertibility holds iff $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = p _ {1}$ ($p _ {1} \le n$), in which case concentrating out $\beta _ {1}$ via Frisch–Waugh–Lovell (`Theorem 3.4`) with $𝑴 _ {1} = 𝑰 _ {n} - 𝑿 _ {1}(𝑿 _ {1}^{\prime}𝑿 _ {1})^{-1}𝑿 _ {1}^{\prime}$ yields $(\widehat{\beta} _ {2}^{\prime}, \dots, \widehat{\beta} _ {G}^{\prime})^{\prime} = (𝑿 _ {2:G}^{\prime}𝑴 _ {1}𝑿 _ {2:G} + \Lambda _ {2:G})^{-1}𝑿 _ {2:G}^{\prime}𝑴 _ {1}𝒀$.

**Note.** Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 175-199; manuscript p. 927.
