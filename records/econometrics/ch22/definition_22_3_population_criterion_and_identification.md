[Econometrics: records](../README.md) / [`ch22`](README.md)

### Definition (22.3 population criterion and identification)

**Depends on:** Definition (22.1 m-estimator and criterion function)

**Statement.**
A parameter vector $\theta$ is **identified** if it is uniquely determined by the probability distribution of the observations. This is a property of the probability distribution, not of the estimator.

However, when discussing a specific estimator it is common to describe identification in terms of the criterion function. Assume $𝔼\vert\rho(Y, X, \theta)\vert\lt\infty$. Define

$$
    S(\theta)=𝔼\left[S _ {n}(\theta)\right]=𝔼[\rho(Y, X, \theta)]
$$

and its population minimizer

$$
    \theta _ {0}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} S(\theta) .
$$

We say that $\theta$ is **identified** (or **point identified**) by $S(\theta)$ if the minimizer $\theta _ {0}$ is unique.

**Note (addendum).** Mathematical completion: Well-posedness of $S(\theta) = 𝔼[\rho(Y, X, \theta)]$ on $\Theta$ requires $(y, x) \mapsto \rho(y, x, \theta)$ to be Borel measurable with $𝔼\vert\rho(Y, X, \theta)\vert \lt \infty$ for every $\theta \in \Theta$, and the identity $S(\theta) = 𝔼[S _ {n}(\theta)]$ assumes identically distributed observations $(Y _ {i}, X _ {i}) \stackrel{d}{=} (Y, X)$ (for non-identically distributed observations, $S _ {n}(\theta)$ centers around $\bar{S} _ {n}(\theta) = n^{-1}\sum _ {i=1}^{n}𝔼[\rho(Y _ {i}, X _ {i}, \theta)]$). Distinguish distributional identification ($\theta \ne \theta _ {0} \implies P _ {\theta} \ne P _ {\theta _ {0}}$) from criterion identification ($S(\theta) \gt S(\theta _ {0})$ for all $\theta \in \Theta \setminus \lbrace\theta _ {0}\rbrace$): for correctly specified conditional MLE ($\rho(Y, X, \theta) = -\log f(Y \mid X, \theta){}$), conditional Kullback–Leibler nonnegativity makes the two equivalent up to $P _ {X}$-a.s. equality of conditional densities, whereas under misspecification or non-likelihood losses $\theta _ {0}$ is the pseudo-true parameter induced by $\rho$.

**Note.** Numerical optimization methods for computing $\widehat{\theta}$ when $S _ n(\theta)$ has no closed-form minimizer are reviewed in Chapter 12 of *Probability and Statistics for Economists*. Section 22.3 Identification and Estimation. Source passage: Ch_22/Ch_22.md, lines 50-64; manuscript p. 762.
