[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.27 conditional moment equation model)

**Depends on:** Definition (13.2 moment equation model)

**Statement.**
In many contexts, an economic model implies conditional moment restriction of the form

$$
    𝔼\left[e _ {i}(\beta) \mid Z _ {i}\right]=0
$$

where $e _ {i}(\beta)$ is some $s \times 1$ function of the observation and the parameters. In many cases $s=1$. It turns out that this conditional moment restriction is more powerful than the unconditional moment equation model discussed throughout this chapter.

Given a conditional moment restriction an unconditional moment restriction can always be constructed. That is for any ${\ell \times 1}$ function $\phi(Z, \beta)$ we can set $g _ {i}(\beta)=\phi\left(Z _ {i}, \beta\right) e _ {i}(\beta)$ which satisfies $𝔼\left[g _ {i}(\beta)\right]=$ 0 and hence defines an unconditional moment equation model. The obvious problem is that the class of functions $\phi$ is infinite. Which should be selected?

**Note (addendum).** Mathematical completion: For general $s \ge 1$ where $e _ {i}(\beta) \in ℝ^{s}$ and $g _ {i}(\beta) = \phi(Z _ {i}, \beta)e _ {i}(\beta) \in ℝ^{\ell}$, matrix conformability requires $\phi(Z _ {i}, \beta)$ to be an $\ell \times s$ matrix of Borel functions of $Z _ {i}$ (reducing to an ${\ell \times 1}$ vector when $s = 1$). Assuming $𝔼\Vert e _ {i}(\beta _ {0})\Vert \lt \infty$, the conditional moment restriction $𝔼[e _ {i}(\beta _ {0}) \mid Z _ {i}] = 0$ $ℙ$-a.s. implies $𝔼[\phi(Z _ {i}, \beta _ {0})e _ {i}(\beta _ {0})] = 𝔼[\phi(Z _ {i}, \beta _ {0})𝔼[e _ {i}(\beta _ {0}) \mid Z _ {i}]] = 0$ by the Conditioning Theorem (`Theorem 2.3`, (2.8)) for every Borel $\phi$ with $𝔼\Vert\phi(Z _ {i}, \beta _ {0})e _ {i}(\beta _ {0})\Vert \lt \infty$; conversely, if $𝔼[\phi _ {m}(Z _ {i})e _ {i}(\beta _ {0})] = 0$ holds across a countable separating class $\lbrace\phi _ {m}\rbrace _ {m=1}^{\infty}$ whose span is dense in $L^{2}(P _ {Z})$ (when $𝔼\Vert e _ {i}(\beta _ {0})\Vert^{2} \lt \infty$; Bierens (1982, Theorem 1); Donald and Newey (2001)), then $𝔼[e _ {i}(\beta _ {0}) \mid Z _ {i}] = 0$ $ℙ$-a.s., explaining why conditional moment restrictions carry strictly stronger identifying and efficiency content than any fixed finite instrument list.

**Note.** Section 13.27 Conditional Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 839-845, 860-860; manuscript p. 434.

**Note (references).** (1) Bierens, Herman J. (1982): “Consistent model specification tests,” *Journal of Econometrics*, 20, 105-134. · [DOI 10.1016/0304-4076(82)90105-1](https://doi.org/10.1016/0304-4076%2882%2990105-1) (2) Donald, Stephen G. and Whitney K. Newey (2001): “Choosing the number of instruments,” *Econometrica*, 69, 1161-1191. · [DOI 10.1111/1468-0262.00238](https://doi.org/10.1111/1468-0262.00238)
