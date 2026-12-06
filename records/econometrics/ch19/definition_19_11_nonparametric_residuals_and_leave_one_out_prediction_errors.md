[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.11 nonparametric residuals and leave-one-out prediction errors)

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.3 Nadaraya-Watson estimator)

**Statement.**
Given any nonparametric regression estimator $\widehat{m}(x)$ the fitted regression at $x=X _ {i}$ is $\widehat{m}\left(X _ {i}\right)$ and the fitted residual is $\widehat{e} _ {i}=Y _ {i}-\widehat{m}\left(X _ {i}\right)$. As a general rule, but especially when the bandwidth $h$ is small, it is hard to view $\widehat{e} _ {i}$ as a good measure of the fit of the regression. For the NW and LL estimators, as $h \rightarrow 0$ then $\widehat{m}\left(X _ {i}\right) \rightarrow Y _ {i}$ and therefore $\widehat{e} _ {i} \rightarrow 0$. This is clear overfitting as the true error $e _ {i}$ is not zero. In general, because $\widehat{m}\left(X _ {i}\right)$ is a local average which includes $Y _ {i}$, the fitted value will be necessarily close to $Y _ {i}$ and the residual $\widehat{e} _ {i}$ small, and the degree of this overfitting increases as $h$ decreases.

A standard solution is to measure the fit of the regression at $x=X _ {i}$ by re-estimating the model excluding the $i^{t h}$ observation. Let $\widetilde{m} _ {-i}(x)$ be the leave-one-out nonparametric estimator computed without observation $i$. For example, for Nadaraya-Watson regression, this is

$$
    \widetilde{Y} _ {i}=\widetilde{m} _ {-i}(x)=\frac{\sum _ {j \neq i} K\left(\frac{X _ {j}-x}{h}\right) Y _ {j}}{\sum _ {j \neq i} K\left(\frac{X _ {j}-x}{h}\right)} .
$$

Notationally, the $\text{"}-i$" subscript is used to indicate that the $i^{t h}$ observation is omitted.

The leave-one-out predicted value for $Y _ {i}$ at $x=X _ {i}$ is $\widetilde{Y} _ {i}=\widetilde{m} _ {-i}\left(X _ {i}\right)$ and the leave-one-out prediction error is

$$
    \widetilde{e} _ {i}=Y _ {i}-\widetilde{Y} _ {i} . \qquad (19.10)
$$

**Note (printed slip).** The display for the leave-one-out Nadaraya-Watson estimator writes $\widetilde{Y} _ i = \widetilde{m} _ {-i}(x) = \dots$ at an arbitrary evaluation point $x$, whereas $\widetilde{Y} _ i = \widetilde{m} _ {-i}(X _ i)$ is defined at $x = X _ i$ immediately below; read $\widetilde{m} _ {-i}(x) = \dots$ in the display.

**Note (addendum).** Mathematical completion (leave-one-out leverage shortcut identity): Although computing $\widetilde{m} _ {-i}(X _ {i})$ appears to require $n$ separate nonparametric fits of size $n - 1$, every $\text{degree-}p$ local polynomial estimator ($p \ge 0$, including Nadaraya–Watson at $p = 0$ and local linear at $p = 1$) satisfies the exact finite-sample leverage shortcut $\widetilde{e} _ {i} = \frac{\widehat{e} _ {i}}{1 - w _ {ii}}$ from a single full-sample fit! *Proof*: Fix $i \in \lbrace1, \dots, n\rbrace$ and evaluate at $x = X _ {i}$. Writing $K _ {j i} := K((X _ {j} - X _ {i})/h)$ and $Z _ {ji} := (1, X _ {j} - X _ {i}, \dots, (X _ {j} - X _ {i})^{p}/p!)^{\prime}$, observe that at $j = i$ we have $X _ {i} - X _ {i} = 0$, so $Z _ {ii} = e _ {1} = (1, 0, \dots, 0)^{\prime}$ and $K _ {i i} = K(0)$. Thus the full-sample moment matrix $𝑴 _ {i} := \sum _ {j=1}^{n} K _ {ji}Z _ {ji}Z _ {ji}^{\prime}$ and leave-one-out moment matrix $𝑴 _ {i,-i} := \sum _ {j \ne i} K _ {ji}Z _ {ji}Z _ {ji}^{\prime}$ differ by the rank-one matrix $𝑴 _ {i} - 𝑴 _ {i,-i} = K(0)e _ {1}e _ {1}^{\prime}$, and the own-observation smoother weight (leverage) in $\widehat{m}(X _ {i}) = \sum _ {j=1}^{n} w _ {ij}Y _ {j}$ is $w _ {ii} = K(0)e _ {1}^{\prime}𝑴 _ {i}^{-1}e _ {1}$. By the matrix determinant lemma, $\det 𝑴 _ {i,-i} = (1 - w _ {ii})\det 𝑴 _ {i}$, so when $𝑴 _ {i} \gt 0$, $𝑴 _ {i,-i}$ is invertible if and only if $w _ {ii} \lt 1$. Whenever $𝑴 _ {i} \gt 0$ and $w _ {ii} \lt 1$, left-multiplying the normal-equation identity $𝑴 _ {i}\widehat{\beta} _ {\mathrm{LP}}(X _ {i}) = \sum _ {j \ne i} K _ {ji}Z _ {ji}Y _ {j} + K(0)e _ {1}Y _ {i} = (𝑴 _ {i} - K(0)e _ {1}e _ {1}^{\prime})\widetilde{\beta} _ {\mathrm{LP},-i}(X _ {i}) + K(0)e _ {1}Y _ {i}$ by $e _ {1}^{\prime}𝑴 _ {i}^{-1}$ yields $\widehat{m}(X _ {i}) = (1 - w _ {ii})\widetilde{m} _ {-i}(X _ {i}) + w _ {ii}Y _ {i}$; subtracting both sides from $Y _ {i}$ gives $\widehat{e} _ {i} = (1 - w _ {ii})\widetilde{e} _ {i}$, hence $\widetilde{e} _ {i} = \widehat{e} _ {i}/(1 - w _ {ii})$. For Nadaraya–Watson, $w _ {ii} = K(0)/\sum _ {j=1}^{n} K((X _ {j} - X _ {i})/h) \in [0, 1]$, which approaches ${1}$ as $h \to 0$ (for distinct $X _ {j}$, $K(0) \gt 0$, and $\lim _ {\vert u\vert\to\infty}K(u) = 0$), algebraically driving $\widehat{e} _ {i} = (1 - w _ {ii})\widetilde{e} _ {i} \to 0$ while leaving $\widetilde{e} _ {i}$ non-vanishing.

**Note.** Section 19.11 Nonparametric Residuals and Prediction Errors. Source passage: Ch_19/Ch_19.md, lines 453-467; manuscript p. 685.
