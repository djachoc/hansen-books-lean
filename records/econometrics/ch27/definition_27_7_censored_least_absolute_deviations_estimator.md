[Econometrics: records](../README.md) / [`ch27`](README.md)

### Definition (27.7 censored least absolute deviations estimator)

**Depends on:** Definition 24.1

**Statement.**
The model in Powell (1984) is censored median regression:

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e \cr
    \mathop{\mathrm{med}}\nolimits[e \mid X] & =0 \cr
    Y & =\max \left(Y^{\ast}, 0\right) .
    \end{aligned}
$$

In this model $Y^{\ast}$ is latent with med $\left[Y^{\ast} \mid X\right]=X^{\prime} \beta$ and $Y$ is censored at zero. As described in the previous section the equivariance property of the median implies that the conditional median of $Y$ equals

$$
    \mathop{\mathrm{med}}\nolimits[Y \mid X]=\max \left(X^{\prime} \beta, 0\right) .
$$

This is a parametric but nonlinear median regression model for $Y$.

The appropriate estimator for median regression is least absolute deviations (LAD). The **censored least absolute deviations (CLAD)** criterion is

$$
    M _ {n}(\beta)=\frac{1}{n} \sum _ {i=1}^{n}\left\vert Y _ {i}-\max \left(X _ {i}^{\prime} \beta, 0\right)\right\vert .
$$

The CLAD estimator minimizes $M _ {n}(\beta)$

$$
    \widehat{\beta} _ {\mathrm{CLAD}}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} M _ {n}(\beta) .
$$

**Note (addendum).** Mathematical completion: Non-convexity of $M _ {n}(\beta)$ holds even for a single uncensored observation $(X _ {1}, Y _ {1}) = (1, 2)$, where $g(\beta) := \vert2 - \max(\beta, 0)\vert$ satisfies $g(-2) = 2$, $g(2) = 0$, and $g(0) = 2 \gt 1 = \frac{1}{2}g(-2) + \frac{1}{2}g(2)$ (with flat zero derivative on $(-\infty, 0){}$); moreover, minimizing $M _ {n}(\beta)$ is not algebraically equivalent to minimizing $\frac{1}{n}\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i}'\beta \gt 0\rbrace\vert Y _ {i} - X _ {i}'\beta\vert$, since the omitted sum $\frac{1}{n}\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i}'\beta \le 0\rbrace\vert Y _ {i}\vert$ depends on $\beta$ and vanishes trivially at $\beta = 0$. Subtracting the $\beta$-free baseline $\vert Y _ {i} - \max(X _ {i}'\beta _ {0}, 0)\vert$ leaves $\mathop{\mathrm{argmin}}\nolimits _ {\beta} M _ {n}(\beta)$ unchanged while bounding $\bigl\vert\vert Y - \max(X'\beta, 0)\vert - \vert Y - \max(X'\beta _ {0}, 0)\vert\bigr\vert \le \vert\max(X'\beta, 0) - \max(X'\beta _ {0}, 0)\vert \le \Vert X\Vert\thinspace\Vert\beta - \beta _ {0}\Vert$, so on any compact $ℬ \subset ℝ^{k}$ containing $\beta _ {0}$, i.i.d. sampling, $𝔼\Vert X\Vert \lt \infty$ (with no moment condition on $Y$ or $e$), a unique conditional median of $e \mid X$ at ${0}$, and positive-definite uncensored design $𝔼[\mathbb{1}\lbrace X'\beta _ {0} \gt 0\rbrace XX'] \gt 0$ yield $\widehat{\beta} _ {\mathrm{CLAD}} \xrightarrow{p} \beta _ {0}$ (Powell (1984, Theorem 1); Newey and McFadden (1994, Theorem 2.11)). If in addition $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(ℬ)$, $𝔼\Vert X\Vert^{2} \lt \infty$, $ℙ[X'\beta _ {0} = 0] = 0$, $f _ {e \mid X}(e \mid X)$ is continuous near ${0}$ and uniformly bounded, and $𝑸 _ {0.5}^{\mathrm{c}} := 𝔼[\mathbb{1}\lbrace X'\beta _ {0} \gt 0\rbrace f _ {e \mid X}(0 \mid X)XX'] \gt 0$, then $\sqrt{n}(\widehat{\beta} _ {\mathrm{CLAD}} - \beta _ {0}) \xrightarrow{d} \mathrm{N}\bigl(0, \frac{1}{4}(𝑸 _ {0.5}^{\mathrm{c}})^{-1}𝔼[\mathbb{1}\lbrace X'\beta _ {0} \gt 0\rbrace XX'] (𝑸 _ {0.5}^{\mathrm{c}})^{-1}\bigr)$ (Powell (1984, Theorem 2); `Theorem 22.6`; Newey and McFadden (1994, Theorem 7.1)), remaining consistent and asymptotically normal under arbitrary conditional heteroskedasticity and non-normality.

**Note.** The CLAD criterion $M _ n(\beta)$ is continuous and faceted with discontinuous first derivatives, but is not globally convex. Section 27.7 CLAD and CQR Estimators. Source passage: Ch_27/Ch_27.md, lines 260-288; manuscript p. 860.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) Powell, James L. (1984): “Least absolute deviations estimation for the censored regression model,” *Journal of Econometrics*, 25, 303-325. · [DOI 10.1016/0304-4076(84)90004-6](https://doi.org/10.1016/0304-4076%2884%2990004-6)
