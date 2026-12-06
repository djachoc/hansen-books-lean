[Econometrics: records](../README.md) / [`ch27`](README.md)

### Definition (27.12 panel Tobit model)

**Depends on:** Definition (27.2 Tobit regression model)

**Statement.**
A panel censored regression (panel Tobit) equation is

$$
    \begin{aligned}
    & Y _ {i t}^{\ast}=X _ {i t}^{\prime} \beta+u _ {i}+e _ {i t} \cr
    & Y _ {i t}=\max \left(Y _ {i t}^{\ast}, 0\right) .
    \end{aligned}
$$

The individual effect $u _ {i}$ can be treated as a random effect (uncorrelated with the errors) or a fixed effect (unstructured correlation).

**Note (printed slip).** The text prints 'treated as a random effect (uncorrelated with the errors) or a fixed effect (unstructured correlation)'; read 'uncorrelated with the regressors' (the idiosyncratic errors are assumed independent of the regressors and $u _ i$ in both specifications).

**Note (addendum).** Mathematical completion: In nonlinear panel Tobit with fixed $T$ as $n \to \infty$, treating $(u _ {1}, \dots, u _ {n})$ as free parameters in joint MLE is inconsistent due to the Neyman and Scott (1948) incidental-parameters problem, and standard within-differencing fails because $\max(X _ {i2}'\beta + u _ {i} + e _ {i2}, 0) - \max(X _ {i1}'\beta + u _ {i} + e _ {i1}, 0)$ does not eliminate $u _ {i}$. To make Honoré's (1992) $T = 2$ fixed-effects symmetry argument exact (relaxing independence to conditional exchangeability $(e _ {i1}, e _ {i2}) \stackrel{d}{=} (e _ {i2}, e _ {i1})$ given $(X _ {i1}, X _ {i2}, u _ {i})$ with arbitrary correlation between $u _ {i}$ and $(X _ {i1}, X _ {i2}){}$), set $\Delta X _ {i} := X _ {i1} - X _ {i2}$ and $c _ {i} := -\min(X _ {i1}'\beta _ {0}, X _ {i2}'\beta _ {0}) - u _ {i}$. Direct case inspection of $Y _ {it} = \max(X _ {it}'\beta _ {0} + u _ {i} + e _ {it}, 0) \ge 0$ gives the exact event identities $\lbrace Y _ {i1} - Y _ {i2} \gt \Delta X _ {i}'\beta _ {0},\thinspace Y _ {i1} \gt 0\rbrace = \lbrace e _ {i1} \gt \max(e _ {i2}, c _ {i})\rbrace$ and $\lbrace Y _ {i1} - Y _ {i2} \lt \Delta X _ {i}'\beta _ {0},\thinspace Y _ {i2} \gt 0\rbrace = \lbrace e _ {i2} \gt \max(e _ {i1}, c _ {i})\rbrace$, which swap under $(e _ {i1}, e _ {i2}) \leftrightarrow (e _ {i2}, e _ {i1})$. Consequently, the $u _ {i}$-free trimmed LAD score $\psi _ {\mathrm{Hon}}(Y _ {i1}, Y _ {i2}, d) := \mathbb{1}\lbrace Y _ {i1} - Y _ {i2} \gt d,\thinspace Y _ {i1} \gt 0\rbrace - \mathbb{1}\lbrace Y _ {i1} - Y _ {i2} \lt d,\thinspace Y _ {i2} \gt 0\rbrace$ satisfies $𝔼[\psi _ {\mathrm{Hon}}(Y _ {i1}, Y _ {i2}, \Delta X _ {i}'\beta _ {0}) \mid X _ {i1}, X _ {i2}, u _ {i}] = 0$ and hence $𝔼[\Delta X _ {i}\thinspace\psi _ {\mathrm{Hon}}(Y _ {i1}, Y _ {i2}, \Delta X _ {i}'\beta _ {0})] = 0$, identifying $\beta _ {0}$ on time-varying regressors under full-rank variation of $\Delta X _ {i}$ on the doubly uncensored region (Honoré (1992, Theorem 1)).

**Note.** Under joint normality a random effects MLE is available (`xttobit` in Stata), while Honoré (1992) derives GMM moment conditions for the fixed effects panel Tobit model (`Pantob`). Section 27.12 Panel Data. Source passage: Ch_27/Ch_27.md, lines 541-550; manuscript p. 866.

**Note (references).** (1) Honoré, Bo E. (1992): “Trimmed LAD and least squares estimation of truncated and censored regression models with fixed effects,” *Econometrica*, 60, 533-565. · [DOI 10.2307/2951583](https://doi.org/10.2307/2951583) (2) Neyman, Jerzy and Elizabeth L. Scott (1948): “Consistent estimates based on partially consistent observations,” *Econometrica*, 16, 1-32. · [DOI 10.2307/1914288](https://doi.org/10.2307/1914288)
