[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition (18.8 Brownian bridge)

**Depends on:** Definition (18.6 stochastic process)

**Statement.**
An important special case occurs when $F(\theta)$ is the uniform distribution $U[0,1]$. Then the limit stochastic process has the distribution $B(\theta) \sim \mathrm{N}(0, \theta(1-\theta))$ with covariance function

$$
    𝔼\left[B\left(\theta _ {1}\right) B\left(\theta _ {2}\right)\right]=\theta _ {1} \wedge \theta _ {2}-\theta _ {1} \theta _ {2} .
$$

This stochastic process is known as a **Brownian bridge**.

**Note (addendum).** Mathematical completion: To define a standard Brownian bridge uniquely as a tight Borel random element of $(\ell^{\infty}([0, 1]), \rho)$, one requires $(B(\theta)) _ {\theta \in [0, 1]}$ to be a **jointly Gaussian** mean-zero process (all finite-dimensional marginals $(B(\theta _ {1}), \dots, B(\theta _ {m}))$ jointly multivariate normal with covariance $\theta _ {j} \wedge \theta _ {k} - \theta _ {j}\theta _ {k}$) possessing **almost surely continuous sample paths** $B \in C[0, 1]$ (with $B(0) = B(1) = 0$ a.s.). Explicitly, if $(W(\theta)) _ {\theta \in [0, 1]}$ is standard Brownian motion (`hansen_2022_econometrics :: Definition 16.1`), $B(\theta) := W(\theta) - \theta W(1)$ (`hansen_2022_econometrics :: Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge)`) is jointly Gaussian, continuous on $[0, 1]$, satisfies $𝔼[B(\theta _ {1})B(\theta _ {2})] = \theta _ {1} \wedge \theta _ {2} - \theta _ {1}\theta _ {2}$, and has Gaussian increment variance $\mathop{\mathrm{var}}\nolimits(B(\theta _ {1}) - B(\theta _ {2})) = \vert\theta _ {1} - \theta _ {2}\vert(1 - \vert\theta _ {1} - \theta _ {2}\vert) \le \vert\theta _ {1} - \theta _ {2}\vert$ (so $𝔼[(B(\theta _ {1}) - B(\theta _ {2}))^{4}] \le 3\vert\theta _ {1} - \theta _ {2}\vert^{2}$ also verifies Kolmogorov's continuity criterion directly).

**Note.** Section 18.8 Donsker's Theorem. Source passage: Ch_18/Ch_18.md, lines 395-401; manuscript p. 368.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
