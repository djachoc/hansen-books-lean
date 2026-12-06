[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.2 binned means estimator)

**Depends on:** Definition (19.1 nonparametric regression model)

**Statement.**
For clarity, fix the point $x$ and consider estimation of $m(x)$. This is the expectation of $Y$ for random pairs $(Y, X)$ such that $X=x$. If the distribution of $X$ were discrete then we could estimate $m(x)$ by taking the average of the sub-sample of observations $Y _ {i}$ for which $X _ {i}=x$. But when $X$ is continuous then the probability is zero that $X$ exactly equals $x$. So there is no sub-sample of observations with $X=x$ and this estimation idea is infeasible. However, if $m(x)$ is continuous then it should be possible to get a good approximation by taking the average of the observations for which $X _ {i}$ is *close* to $x$, perhaps for the observations for which $\left\vert X _ {i}-x\right\vert \leq h$ for some small $h\gt0$. As for the case of density estimation we call $h$ a **bandwidth**. This **binned means estimator** can be written as

$$
    \widehat{m}(x)=\frac{\sum _ {i=1}^{n} \mathbb{1}\left\lbrace\left\vert X _ {i}-x\right\vert \leq h\right\rbrace Y _ {i}}{\sum _ {i=1}^{n} \mathbb{1}\left\lbrace\left\vert X _ {i}-x\right\vert \leq h\right\rbrace} . \qquad (19.1)
$$

This is an step function estimator of the regression function $m(x)$.

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 1$ and bandwidth $h \gt 0$. Because the denominator $N _ {n}(x, h) := \sum _ {i=1}^{n} \mathbb{1}\lbrace\vert X _ {i} - x\vert \le h\rbrace$ is random, $\widehat{m}(x)$ in (19.1) involves ${0}/0$ on the empty-bin event $\lbrace N _ {n}(x, h) = 0\rbrace$: whenever $p _ {h}(x) := ℙ(\vert X - x\vert \le h) \lt 1$, this event has strictly positive finite-sample probability $ℙ(N _ {n}(x, h) = 0) = (1 - p _ {h}(x))^{n} \gt 0$, so formalizing $\widehat{m}(x)$ as a total measurable random variable requires a deterministic convention (such as $\widehat{m}(x) := 0$) when $N _ {n}(x, h) = 0$. Under `Assumption 19.1` ($f$ continuous near $x$ with $f(x) \gt 0$, $h \to 0$, and $nh \to \infty$), $p _ {h}(x) = 2h f(x) + o(h)$, so $ℙ(N _ {n}(x, h) = 0) \le \exp(-n p _ {h}(x)) = \exp(-2nh f(x)(1 + o(1))) \to 0$ exponentially fast and $\widehat{m}(x)$ is well-defined with probability approaching ${1}$. Note also that (19.1) uses weak inequality $\vert X _ {i} - x\vert \le h$, whereas the normalized Rectangular kernel in Table 19.1 uses strict inequality $\vert u\vert \lt \sqrt{3}$; when $X$ has a Lebesgue density $f$, $ℙ(\vert X _ {i} - x\vert = h) = 0$, so the two conventions agree almost surely at any fixed $x$.

**Note.** Section 19.2 Binned Means Estimator. Source passage: Ch_19/Ch_19.md, lines 33-39; manuscript p. 671-672.
