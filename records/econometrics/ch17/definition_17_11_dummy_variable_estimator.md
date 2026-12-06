[Econometrics: records](../README.md) / [`ch17`](README.md)

### Definition (17.11 dummy variable estimator)

**Depends on:** Definition (17.7 fixed effect model), Definition (17.8 within transformation and demeaning operators)

**Statement.**
Now consider the error-component model with regressors, which can be written as

$$
    Y _ {i t}=X _ {i t}^{\prime} \beta+d _ {i}^{\prime} u+\varepsilon _ {i t} \qquad (17.33)
$$

since $u _ {i}=d _ {i}^{\prime} u$ as discussed above. In matrix notation

$$
    𝒀=𝑿 \beta+𝑫 u+\boldsymbol{\varepsilon} . \qquad (17.34)
$$

We consider estimation of ( $\beta, u$ ) by least squares and write the estimates as $𝒀=𝑿 \widehat{\beta}+𝑫 \widehat{u}+\widehat{\boldsymbol{\varepsilon}}$. We call this the **dummy variable estimator** of the fixed effects model.

**Note (addendum).** Mathematical completion: Unique existence of the joint OLS estimator $(\widehat{\beta}, \widehat{u})$ in (17.34) $𝒀 = 𝑿\beta + 𝑫u + \boldsymbol{\varepsilon}$ requires the $n \times (k + N)$ partitioned design matrix $𝑾 := [𝑿, 𝑫]$ to have full column rank $k + N$. Since $𝑫 = \mathop{\mathrm{diag}}\nolimits(𝟏 _ {T _ {1}}, \dots, 𝟏 _ {T _ {N}})$ satisfies $𝑫^{\prime}𝑫 = \mathop{\mathrm{diag}}\nolimits(T _ {1}, \dots, T _ {N}) \gt 𝟎$ whenever $T _ {i} \ge 1$ for all $i = 1, \dots, N$, the block determinant / Schur complement formula $\det(𝑾^{\prime}𝑾) = \det(𝑫^{\prime}𝑫)\det(𝑿^{\prime}𝑴 _ {𝑫}𝑿) = (\prod _ {i=1}^{N} T _ {i})\det(\dot{𝑿}^{\prime}\dot{𝑿})$ (Horn and Johnson (2012, Section 0.8.5)) shows that $\mathop{\mathrm{rank}}\nolimits([𝑿, 𝑫]) = k + N$ if and only if $T _ {i} \ge 1$ for every $i = 1, \dots, N$ and $\dot{𝑿}^{\prime}\dot{𝑿} \gt 𝟎$ (which excludes any constant intercept column in $𝑿$, since $𝑫𝟏 _ {N} = 𝟏 _ {n}$, and requires $n - N \ge k$). Note that a singleton unit with $T _ {i} = 1$ *is* permitted in (17.34): its individual dummy $d _ {i}$ fits $Y _ {i1}$ with zero residual ($\widehat{u} _ {i} = Y _ {i1} - X _ {i1}^{\prime}\widehat{\beta}$, $\widehat{\varepsilon} _ {i1} = 0$) while contributing $\dot{𝑿} _ {i}^{\prime}\dot{𝑿} _ {i} = 𝟎$ to $\widehat{\beta}$.

**Note.** Section 17.11 Dummy Variables Regression. Source passage: Ch_17/Ch_17.md, lines 646-658; manuscript p. 614.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
