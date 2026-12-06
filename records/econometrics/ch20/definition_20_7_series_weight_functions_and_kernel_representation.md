[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.7 series weight functions and kernel representation)

**Depends on:** Definition (20.1 series least squares estimator)

**Statement.**
To see this, observe that we can write the estimator as

$$
    \begin{aligned}
    \hat{m} _ {K}(x) & =X _ {K}(x)^{\prime}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(𝑿 _ {K}^{\prime} 𝒀\right) \cr
    & =\frac{1}{n} \sum _ {i=1}^{n} X _ {K}(x)^{\prime} \widehat{𝑸} _ {K}^{-1} X _ {K}\left(X _ {i}\right) Y _ {i} \cr
    & =\frac{1}{n} \sum _ {i=1}^{n} \widehat{w} _ {K}\left(x, X _ {i}\right) Y _ {i}
    \end{aligned}
$$

where $\widehat{𝑸} _ {K}=n^{-1} 𝑿 _ {K}^{\prime} 𝑿 _ {K}$ and $\widehat{w} _ {K}(x, u)=x _ {K}(x)^{\prime} \widehat{𝑸} _ {K}^{-1} x _ {K}(u)$. Thus $\widehat{m} _ {K}(x)$ is a weighted average of $Y _ {i}$ using the weights $\widehat{w} _ {K}\left(x, X _ {i}\right)$. The weight function $\widehat{w} _ {K}\left(x, X _ {i}\right)$ appears to be maximized at $X _ {i}=x$, so $\widehat{m}(x)$ puts more weight on observations for which $X _ {i}$ is close to $x$, similarly to kernel regression.

To see this more precisely, observe that because $\widehat{𝑸} _ {K}$ will be close in large samples to $𝑸 _ {K}=𝔼\left[X _ {K} X _ {K}^{\prime}\right]$, $\widehat{w} _ {K}(x, u)$ will be close to the deterministic weight function

$$
    w _ {K}(x, u)=X _ {K}(x)^{\prime} 𝑸 _ {K}^{-1} X _ {K}(u) .
$$

**Note (printed slip).** The inline definition of the sample weight function prints lowercase $x _ K$ in $\widehat{w} _ K(x, u) = x _ K(x)^{\prime} \widehat{𝑸} _ K^{-1} x _ K(u)$; read $X _ K(x)^{\prime} \widehat{𝑸} _ K^{-1} X _ K(u)$, matching the display above it and the population weight function $w _ K(x, u)$.

**Note (addendum).** Mathematical completion: Assuming $𝑸 _ {K} \gt 0$, the population reproducing kernel $w _ {K}(x, u) = X _ {K}(x)^{\prime}𝑸 _ {K}^{-1}X _ {K}(u)$ on $𝒳 \times 𝒳$ is symmetric ($w _ {K}(x, u) = w _ {K}(u, x){}$), positive semidefinite ($\sum _ {j,\ell=1}^{m} c _ {j}c _ {\ell}w _ {K}(x _ {j}, x _ {\ell}) = \Vert\sum _ {j=1}^{m} c _ {j}𝑸 _ {K}^{-1/2}X _ {K}(x _ {j})\Vert _ {2}^{2} \ge 0$), invariant to nonsingular basis changes $Z _ {K} = 𝑨X _ {K}$, and satisfies the reproducing property $𝔼[w _ {K}(x, X)g(X)] = g(x)$ for every $g \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ (in particular $𝔼[w _ {K}(x, X)] = 1$ and $𝔼[w _ {K}(x, X)(X - x)^{j}] = 0$ for $1 \le j \le p$ whenever $1, X, \dots, X^{p} \in \mathop{\mathrm{span}}\nolimits(X _ {K})$, making $w _ {K}$ an automatic boundary-adapting higher-order kernel of order $p$ that necessarily takes negative values for $p \ge 2$; cf. Tsybakov (2009, Proposition 1.3)) as well as $𝔼[w _ {K}(x, X)^{2}] = w _ {K}(x, x) = \zeta _ {K}(x)^{2}$. Analogously, on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K\rbrace$, $\widehat{w} _ {K}(x, u) = X _ {K}(x)^{\prime}\widehat{𝑸} _ {K}^{-1}X _ {K}(u)$ reproduces every $g \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ under the empirical measure $P _ {n}$, so $n^{-1}\sum _ {i=1}^{n}\widehat{w} _ {K}(x, X _ {i}) = 1$ whenever $1 \in \mathop{\mathrm{span}}\nolimits(X _ {K})$.

**Note.** Expresses the series estimator as a sample weighted average $n^{-1} \sum _ {i=1}^n \widehat{w} _ K(x, X _ i) Y _ i$ and defines the sample design matrix $\widehat{𝑸} _ K = n^{-1} 𝑿 _ K^{\prime} 𝑿 _ K$, the population design matrix $𝑸 _ K = 𝔼[X _ K X _ K^{\prime}]$, the sample weight function $\widehat{w} _ K(x, u)$, and its deterministic counterpart $w _ K(x, u) = X _ K(x)^{\prime} 𝑸 _ K^{-1} X _ K(u)$. Section 20.7 The Global/Local Nature of Series Regression. Source passage: Ch_20/Ch_20.md, lines 254-264, 269-273; manuscript p. 714.

**Note (references).** (1) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
