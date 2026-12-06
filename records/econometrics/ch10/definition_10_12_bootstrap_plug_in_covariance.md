[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.12 bootstrap plug-in covariance)

**Depends on:** Definition (10.11 bootstrap sample mean)

**Statement.**
For some bootstrap applications we use bootstrap estimates of variance. The plug-in estimator of $𝑽 _ {\theta}$ is $\widehat{𝑽} _ {\theta}=\widehat{𝑮}^{\prime} \widehat{𝑽} \widehat{𝑮}$ where $\widehat{𝑮}=𝑮(\widehat{\mu})$ and

$$
    \widehat{𝑽}=\frac{1}{n} \sum _ {i=1}^{n}\left(h\left(Y _ {i}\right)-\widehat{\mu}\right)\left(h\left(Y _ {i}\right)-\widehat{\mu}\right)^{\prime} .
$$

The bootstrap version is

$$
    \begin{aligned}
    \widehat{𝑽} _ {\theta}^{\ast} & =\widehat{𝑮}^{\ast \prime} \widehat{𝑽}^{\ast} \widehat{𝑮}^{\ast} \cr
    \widehat{𝑮}^{\ast} & =𝑮\left(\widehat{\mu}^{\ast}\right) \cr
    \widehat{𝑽}^{\ast} & =\frac{1}{n} \sum _ {i=1}^{n}\left(h\left(Y _ {i}^{\ast}\right)-\widehat{\mu}^{\ast}\right)\left(h\left(Y _ {i}^{\ast}\right)-\widehat{\mu}^{\ast}\right)^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{𝑽} _ \theta^\ast$ requires $\widehat{\mu}^\ast \in U$, the domain on which $𝑮(x) = \frac{\partial}{\partial x} g(x)'$ is defined; on the finite-sample event $\lbrace\widehat{\mu}^\ast \notin U\rbrace$ (whose conditional probability $ℙ^\ast(\widehat{\mu}^\ast \notin U) \xrightarrow{p} 0$ whenever $\mu \in U^\circ$ and $𝔼[\Vert h(Y _ 1)\Vert] \lt \infty$ by `Theorem 10.2`), one sets $𝑮^\ast = 0$ (or $\widehat{𝑮}$) so $\widehat{𝑽} _ \theta^\ast = 𝑮^{\ast\prime}\widehat{\Sigma}^\ast 𝑮^\ast$ is globally Borel measurable and symmetric positive semidefinite for every bootstrap realization.

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 612-626; manuscript p. 273-274.
