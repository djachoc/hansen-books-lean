[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.1 linear series regression model and projection approximation)

**Depends on:** none

**Statement.**
The basic model is identical to that examined in Chapter 19. We assume that there are random variables ( $Y, X$ ) such that $𝔼\left[Y^{2}\right]\lt\infty$ and satisfy the regression model

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2}(X) .
    \end{aligned}
    \qquad (20.1)
$$

The goal is to estimate the CEF $m(x)$. We start with the simple setting where $X$ is scalar and consider more general cases later.

A series regression model is a sequence $K=1,2, \ldots$, of approximating models $m _ {K}(x)$ with $K$ parameters. In this chapter we exclusively focus on linear series models, and in particular polynomials and splines. This is because these are simple, convenient, and cover most applications of series methods in applied economics. Other series models include trigonometric polynomials, wavelets, orthogonal wavelets, B-splines, and neural networks. For a detailed review see Chen (2007).

Linear series regression models take the form

$$
    Y=X _ {K}^{\prime} \beta _ {K}+e _ {K} \qquad (20.2)
$$

where $X _ {K}=X _ {K}(X)$ is a vector of regressors obtained by making transformations of $X$ and $\beta _ {K}$ is a coefficient vector. There are multiple possible definitions of the coefficient $\beta _ {K}$. We define ${ }^{1}$ it by projection

$$
    \beta _ {K}=𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} Y\right]=𝔼\left[X _ {K} X _ {K}^{\prime}\right]^{-1} 𝔼\left[X _ {K} m(X)\right] . \qquad (20.3)
$$

The series regression error $e _ {K}$ is defined by (20.2) and (20.3), is distinct from the regression error $e$ in (20.1), and is indexed by $K$ because it depends on the regressors $X _ {K}$. The series approximation to $m(x)$ is

$$
    m _ {K}(x)=X _ {K}(x)^{\prime} \beta _ {K} . \qquad (20.4)
$$

**Note (addendum).** Mathematical completion: Well-posedness of the $L^{2}(P _ {X})$ linear projection coefficient $\beta _ {K} = 𝑸 _ {K}^{-1}𝔼[X _ {K}Y]$ in (20.3) requires Borel measurability of $X _ {K} : 𝒳 \to ℝ^{K}$, finite second moments $𝔼[Y^{2}] \lt \infty$ and $𝔼\Vert X _ {K}\Vert _ {2}^{2} = \mathop{\mathrm{tr}}\nolimits(𝑸 _ {K}) \lt \infty$, and strict positive definiteness $𝑸 _ {K} = 𝔼[X _ {K}X _ {K}^{\prime}] \gt 0$ (`Theorem 2.5`; when $𝑸 _ {K}$ is singular, $\beta _ {K}$ is non-unique on $\ker(𝑸 _ {K})$, though the orthogonal projection $m _ {K}(X) = X _ {K}^{\prime}\beta _ {K}$ in $L^{2}(P _ {X})$ remains $P _ {X}$-a.s. unique via any generalized inverse $𝑸 _ {K}^{-}$). Because $Y = m(X) + e$ with $𝔼[e \mid X] = 0$, the law of iterated expectations (`Theorem 2.3`) gives $𝔼[X _ {K}e] = 0$ and $\beta _ {K} = 𝑸 _ {K}^{-1}𝔼[X _ {K}m(X)]$, so $m _ {K}(x) = X _ {K}(x)^{\prime}\beta _ {K}$ is the $L^{2}(P _ {X})$ orthogonal projection of $m$ onto $\mathop{\mathrm{span}}\nolimits(X _ {K})$; the composite projection error $e _ {K} = Y - X _ {K}^{\prime}\beta _ {K} = r _ {K}(X) + e$ (with approximation error $r _ {K}(x) = m(x) - m _ {K}(x){}$) satisfies $𝔼[X _ {K}e _ {K}] = 0$ and $𝔼[X _ {K}r _ {K}(X)] = 0$, whereas $𝔼[e _ {K} \mid X] = r _ {K}(X)$ is generally nonzero unless $m \in \mathop{\mathrm{span}}\nolimits(X _ {K})$ $P _ {X}$-a.s.

**Note.** Defines the nonparametric CEF regression model (20.1), the $K$-term linear series regression model (20.2), the population projection coefficient $\beta _ K$ in (20.3), the series regression error $e _ K$, and the series projection approximation $m _ K(x) = X _ K(x)^{\prime} \beta _ K$ in (20.4). A footnote notes that $\beta _ K$ can alternatively be defined via best uniform approximation as in (20.8). Section 20.1 Introduction. Source passage: Ch_20/Ch_20.md, lines 9-40; manuscript p. 707.

**Note (references).** (1) Chen, Xiaohong (2007): “Large sample sieve estimation of semi-nonparametric models,” in James J. Heckman and Edward E. Leamer, (editors) *Handbook of Econometrics*, Volume 6B, 5549-5632, North Holland. · [DOI 10.1016/s1573-4412(07)06076-x](https://doi.org/10.1016/s1573-4412%2807%2906076-x)
