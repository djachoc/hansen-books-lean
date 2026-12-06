[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.18 accelerated bias-corrected percentile interval)

**Depends on:** Definition (10.17 bias-corrected percentile interval), Definition (10.1 jackknife)

**Statement.**
A further improvement on the BC interval was made by Efron (1987) to account for the skewness in the sampling distribution, which can be modeled by specifying that the variance of the estimator depends on the parameter. The resulting **bootstrap accelerated bias-corrected percentile interval** $\left(\mathrm{BC} _ {a}\right)$ has improved performance on the BC interval, but requires a bit more computation and is less intuitive to understand.

The construction is a generalization of that for the BC intervals. The assumption is that there is an unknown but strictly increasing transformation $\psi(\theta)$ and unknown constants $a$ and $z _ {0}$ such that

$$
    Z=\frac{\psi(\widehat{\theta})-\psi(\theta)}{1+a \psi(\theta)}+z _ {0} \sim \mathrm{\nobreakspace N}(0,1) . \qquad (10.28)
$$

(As before, the assumption that $Z$ is normal could be replaced by any known symmetric and invertible distribution.)

The constant $z _ {0}$ is estimated by (10.23) just as for the BC interval. There are several possible estimators of $a$. Efron's suggestion is a scaled jackknife estimator of the skewness of $\widehat{\theta}$ :

$$
    \begin{aligned}
    \widehat{a} & =\frac{\sum _ {i=1}^{n}\left(\bar{\theta}-\widehat{\theta} _ {(-i)}\right)^{3}}{6\left(\sum _ {i=1}^{n}\left(\bar{\theta}-\widehat{\theta} _ {(-i)}\right)^{2}\right)^{3 / 2}} \cr
    \bar{\theta} & =\frac{1}{n} \sum _ {i=1}^{n} \widehat{\theta} _ {(-i)} .
    \end{aligned}
$$

The jackknife estimator of $\widehat{a}$ makes the $\mathrm{BC} _ {a}$ interval more computationally costly than other intervals.

Define for any $\alpha$ the adjusted version

$$
    x(\alpha)=\Phi\left(z _ {0}+\frac{z _ {\alpha}+z _ {0}}{1-a\left(z _ {\alpha}+z _ {0}\right)}\right) .
$$

The $\mathrm{BC} _ {a}$ percentile interval is

$$
    C^{\mathrm{bca}}=\left[q _ {x(\alpha / 2)}^{\ast}, q _ {x(1-\alpha / 2)}^{\ast}\right] .
$$

Note that $x(\alpha)$ simplifies to (10.24) and $C^{\mathrm{bca}}$ simplies to $C^{\mathrm{bc}}$ when $a=0$. While $C^{\mathrm{bc}}$ improves on $C^{\mathrm{pc}}$ by correcting the median bias, $C^{\mathrm{bca}}$ makes a further correction for skewness.

The $\mathrm{BC} _ {a}$ interval is only well-defined for values of $\alpha$ such that $a\left(z _ {\alpha}+z _ {0}\right)\lt1$. (Or equivalently, if $\alpha\lt\Phi\left(a^{-1}-z _ {0}\right)$ for $a\gt0$ and $\alpha\gt\Phi\left(a^{-1}-z _ {0}\right)$ for $a\lt0$.)

**Referenced equations:**

$$
    z _ {0}=\Phi^{-1}\left(p^{\ast}\right) . \qquad (10.23)
$$

$$
    x(\alpha)=\Phi\left(z _ {\alpha}+2 z _ {0}\right) . \qquad (10.24)
$$

**Note (addendum).** Mathematical completion: Well-posedness of Efron's jackknife acceleration estimator $\widehat{a}$ and adjusted quantile levels $x(\alpha)$ requires three finite-sample conditions: (i) every leave-one-out estimate $\widehat{\theta} _ {(-i)}$ ($i = 1, \dots, n$) exists and is not constant across $i$, so $\sum _ {i=1}^n (\bar{\theta} - \widehat{\theta} _ {(-i)})^2 \gt 0$ (otherwise ${0}/0$ arises; setting $\widehat{a} = 0$ reduces $C^{\mathrm{bca}}$ to $C^{\mathrm{bc}}$); (ii) $0 \lt p^\ast \lt 1$ so $z _ 0 = \Phi^{-1}(p^\ast) \in ℝ$ is finite; and (iii) the denominator condition $\widehat{a}(z _ {\alpha/2} + z _ 0) \lt 1$ and $\widehat{a}(z _ {1-\alpha/2} + z _ 0) \lt 1$ holds (under the smooth function model of `Theorem 10.7` with $𝔼[\Vert h(Y _ 1)\Vert^3] \lt \infty$ and $\sigma _ \theta^2 = 𝑮'\Sigma 𝑮 \gt 0$, $\bar{\theta} - \widehat{\theta} _ {(-i)} = \frac{1}{n-1}\psi _ i + o _ p(n^{-1})$ where $\psi _ i = 𝑮'(h(Y _ i) - \mu)$ is the influence function, so $\widehat{a} = \frac{1}{6 n^{1/2}} \frac{n^{-1}\sum _ {i=1}^n \psi _ i^3}{(n^{-1}\sum _ {i=1}^n \psi _ i^2)^{3/2}} + o _ p(n^{-1/2}) = O _ p(n^{-1/2}) \xrightarrow{p} 0$ while $z _ 0 = O _ p(n^{-1/2})$, guaranteeing $\widehat{a}(z _ \beta + z _ 0) \xrightarrow{p} 0 \lt 1$ for any fixed $\beta \in (0, 1){}$).

**Note.** Section 10.18 $\mathrm{BC} _ {a}$ Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 936-971; manuscript p. 281-282.

**Note (references).** (1) Efron, Bradley (1987): “Better bootstrap confidence intervals (with discussion)”, *Journal of the American Statistical Association*, 82, 171-200. · [Main article DOI 10.1080/01621459.1987.10478410](https://doi.org/10.1080/01621459.1987.10478410)
