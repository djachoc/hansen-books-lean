[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.44 Granger causality)

**Depends on:** Definition (14.9 information set and conditional expectation), Definition (14.14 linear projection onto infinite past history), Definition (14.41 static distributed lag and AR-DL models)

**Statement.**
In the AR-DL model (14.60) the unemployment rate has no predictive impact on the inflation rate under the coefficient restriction $\beta _ {1}=\cdots=\beta _ {q}=0$. This restriction is called **Granger non-causality**. When the coefficients are non-zero we say that the unemployment rate "Granger causes" the inflation rate. This definition of causality was developed by Granger (1969) and Sims (1972).

The reason why we call this "Granger causality" rather than "causality" is because this is not a structural definition. An alternative label is "predictive causality".

To be precise, assume that we have two series $\left(Y _ {t}, Z _ {t}\right)$. Consider the projection of $Y _ {t}$ onto the lagged history of both series

$$
    \begin{aligned}
    Y _ {t} & =𝒫 _ {t-1}\left(Y _ {t}\right)+e _ {t} \cr
    & =\alpha _ {0}+\sum _ {j=1}^{\infty} \alpha _ {j} Y _ {t-j}+\sum _ {j=1}^{\infty} \beta _ {j} Z _ {t-j}+e _ {t} .
    \end{aligned}
$$

We say that $Z _ {t}$ does not Granger-cause $Y _ {t}$ if $\beta _ {j}=0$ for all $j$. If $\beta _ {j} \neq 0$ for some $j$ then we say that $Z _ {t}$ Granger-causes $Y _ {t}$.

It is important that the definition includes the projection on the past history of $Y _ {t}$. Granger causality means that $Z _ {t}$ helps to predict $Y _ {t}$ even after the past history of $Y _ {t}$ has been accounted for.

The definition can alternatively be written in terms of conditional expectations rather than projections. We can say that $Z _ {t}$ does not Granger-cause $Y _ {t}$ if

$$
    𝔼\left[Y _ {t} \mid Y _ {t-1}, Y _ {t-2} \ldots ; Z _ {t-1}, Z _ {t-2}, \ldots\right]=𝔼\left[Y _ {t} \mid Y _ {t-1}, Y _ {t-2}, \ldots\right] .
$$

**Referenced equations:**

$$
    \Delta \pi _ {t}=\alpha _ {0}+\alpha _ {1} \Delta \pi _ {t-1}+\cdots+\alpha _ {p} \Delta \pi _ {t-p}+\beta _ {1} U _ {t-1}+\cdots+\beta _ {q} U _ {t-q}+e _ {t} . \qquad (14.60)
$$

**Note (addendum).** Mathematical completion: Distinguish two non-equivalent mathematical formulations of Granger non-causality in Lean 4 (`Causalean`; Granger (1969), Chamberlain (1982), Florens and Mouchart (1982), Lütkepohl (2005, Section 2.3.1)): (1) *Conditional-mean (or distributional) Granger non-causality*: $X$ does not Granger-cause $Y$ in mean relative to $ℱ _ {t-1} = \sigma(Y _ {t-s}, X _ {t-s}, Z _ {t-s} : s \ge 1)$ iff $𝔼[Y _ t \mid ℱ _ {t-1}] = 𝔼[Y _ t \mid \sigma(Y _ {t-s}, Z _ {t-s} : s \ge 1)]$ $ℙ$-a.s. (requiring $𝔼\vert Y _ t\vert \lt \infty$). (2) *Linear-projection Granger non-causality* (tested by (14.61)): under covariance stationarity ($𝔼[Y _ t^2] + 𝔼\Vert X _ t\Vert^2 + 𝔼\Vert Z _ t\Vert^2 \lt \infty$), $X$ fails to linearly Granger-cause $Y$ iff $𝒫[Y _ t \mid 1, Y _ {t-s}, X _ {t-s}, Z _ {t-s} : s \ge 1] = 𝒫[Y _ t \mid 1, Y _ {t-s}, Z _ {t-s} : s \ge 1]$ in $L^2$; when the true linear projection has finite lag order $(p, q, r)$, this is equivalent to $\beta _ 1 = \cdots = \beta _ q = 𝟎$ in (14.61). Note that 1-step-ahead and all-horizon ($h \ge 1$) linear Granger non-causality are equivalent in bivariate $(Y _ t, X _ t)$ systems (`Theorem 15.6` / Lütkepohl (2005, Proposition 2.3)), whereas in trivariate systems $(Y _ t, X _ t, Z _ t)$, $X$ can fail to Granger-cause $Y$ 1-step ahead ($\beta _ 1 = \cdots = \beta _ q = 0$) yet Granger-cause $Y$ at horizon $h = 2$ via an indirect path $X _ {t-1} \to Z _ t \to Y _ {t+1}$!

**Note.** Section 14.44 Granger Causality. Source passage: Ch_14/Ch_14.md, lines 2037-2058; manuscript p. 494-496.

**Note (references).** (1) Chamberlain, Gary (1982): “The general equivalence of Granger and Sims causality,” *Econometrica*, 50, 569-581. · [DOI 10.2307/1912601](https://doi.org/10.2307/1912601) (2) Florens, Jean-Pierre and Michel Mouchart (1982): “A note on noncausality,” *Econometrica*, 50, 583-591. · [DOI 10.2307/1912602](https://doi.org/10.2307/1912602) (3) Granger, Clive W. J. (1969): “Investigating causal relations by econometric models and cross-spectral methods,” *Econometrica*, 37, 424-438. · [DOI 10.2307/1912791](https://doi.org/10.2307/1912791) (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (5) Sims, Christopher A. (1972): “Money, income and causality,” *American Economic Review*, 62, 540-552. · [JSTOR: 1806097](https://www.jstor.org/stable/1806097)
