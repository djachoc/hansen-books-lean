[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.7 HC0 asymptotic covariance estimator)

**Depends on:** Definition (7.2 OLS sample moments), Definition (7.3 covariance of the regression score), Definition (7.3 asymptotic covariance matrix and sandwich form)

**Statement.**
As described in the previous section a natural estimator for $𝑸 _ {X X}^{-1}$ is $\widehat{𝑸} _ {X X}^{-1}$ where $\widehat{𝑸} _ {X X}$ defined in (7.1). The moment estimator for $\Omega$ is

$$
    \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{e} _ {i}^{2},
$$

leading to the plug-in covariance matrix estimator

$$
    \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}=\widehat{𝑸} _ {X X}^{-1} \widehat{\Omega} \widehat{𝑸} _ {X X}^{-1} . \qquad (7.19)
$$

**Referenced equations:**

$$
    \widehat{𝑸} _ {X X}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X X^{\prime}\right]=𝑸 _ {X X} \qquad (7.1)
$$

**Note (addendum).** Mathematical completion: Because $\widehat{\Omega} = n^{-1}\sum _ {i=1}^{n}(\widehat{e} _ {i}X _ {i})(\widehat{e} _ {i}X _ {i})' \ge 0$ is an average of symmetric rank-at-most-one outer products, $\widehat{\Omega}$ is globally Borel measurable and symmetric positive semidefinite, and on $\lbrace\det\widehat{𝑸} _ {XX} \gt 0\rbrace$ the Eicker–White plug-in estimator $\widehat{𝑽} _ {\beta}^{\mathrm{HC0}} = \widehat{𝑸} _ {XX}^{-1}\widehat{\Omega}\widehat{𝑸} _ {XX}^{-1} = n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}} \ge 0$ is symmetric positive semidefinite (White (1980)). Note that in small samples $\widehat{\Omega}$ can be singular even when $\det\widehat{𝑸} _ {XX} \gt 0$ and ${\Omega \gt 0}$ (in general $\mathop{\mathrm{rank}}\nolimits\widehat{\Omega} = \dim\mathop{\mathrm{span}}\nolimits\lbrace X _ {i} : \widehat{e} _ {i} \ne 0\rbrace$, so $\widehat{\Omega}$ is singular iff $\lbrace X _ {i} : \widehat{e} _ {i} \ne 0\rbrace$ does not span $ℝ^{k}$; that is automatic when $n = k$, since then $\widehat{𝒆} = 0$, but not when $n = k + 1$: for example $k = 2$, $n = 3$, $X _ {i} = (1, 0)', (0, 1)', (1, 1)'$ gives $\widehat{𝒆} \propto (1, 1, -1)'$ and $\widehat{\Omega} \propto [[2, 1], [1, 2]] \gt 0$), whereas $\widehat{\Omega} \gt 0$ and $\widehat{𝑽} _ {\beta}^{\mathrm{HC0}} \gt 0$ hold w.p.a. 1 under `Assumption 7.2` whenever ${\Omega \gt 0}$.

**Note.** Section 7.7 Heteroskedastic Covariance Matrix Estimation. Source passage: Ch_07/Ch_07.md, lines 440-450; manuscript p. 171.

**Note (references).** (1) White, Halbert (1980): “A heteroskedasticity-consistent covariance matrix estimator and a direct test for heteroskedasticity,” *Econometrica*, 48, 817-838. · [DOI 10.2307/1912934](https://doi.org/10.2307/1912934)
