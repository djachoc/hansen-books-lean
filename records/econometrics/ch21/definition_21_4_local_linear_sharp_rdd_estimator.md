[Econometrics: records](../README.md) / [`ch21`](README.md)

### Definition (21.4 local linear sharp RDD estimator)

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs), Definition 19.1

**Statement.**
To describe the estimator set

$$
    Z _ {i}(x)=\binom{1}{X _ {i}-x} .
$$

Let $K(u)$ be a kernel function and $h$ a bandwidth. The LL coefficient estimator for $x\lt c$ is

$$
    \widehat{\beta} _ {0}(x)=\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Z _ {i}(x)^{\prime} \mathbb{1}\left\lbrace X _ {i}\lt c\right\rbrace\right)^{-1}\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Y _ {i} \mathbb{1}\left\lbrace X _ {i}\lt c\right\rbrace\right)
$$

and for $x \geq c$ is

$$
    \widehat{\beta} _ {1}(x)=\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Z _ {i}(x)^{\prime} \mathbb{1}\left\lbrace X _ {i} \geq c\right\rbrace\right)^{-1}\left(\sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) Z _ {i}(x) Y _ {i} \mathbb{1}\left\lbrace X _ {i} \geq c\right\rbrace\right) .
$$

The estimator of the CEF is the first element of the coefficient vectors

$$
    \widehat{m}(x)=\left[\widehat{\beta} _ {0}(x)\right] _ {1} \mathbb{1}\lbrace x\lt c\rbrace+\left[\widehat{\beta} _ {1}(x)\right] _ {1} \mathbb{1}\lbrace x \geq c\rbrace .
$$

The estimator of $\bar{\theta}$ is the difference at $x=c$

$$
    \widehat{\theta}=\left[\widehat{\beta} _ {1}(c)\right] _ {1}-\left[\widehat{\beta} _ {0}(c)\right] _ {1}=\widehat{m}(c+)-\widehat{m}(c-) . \qquad (21.2)
$$

**Note (addendum).** Mathematical completion: Fix $h \gt 0$ and a nonnegative kernel $K \ge 0$ (`Definition 19.1`). Writing $w _ {0i}(x) := K((X _ {i} - x)/h)\mathbb{1}\lbrace X _ {i} \lt c\rbrace \ge 0$ and $𝑴 _ {0}(x) := \sum _ {i=1}^{n} w _ {0i}(x)Z _ {i}(x)Z _ {i}(x)^{\prime}$, Lagrange's identity yields $\det 𝑴 _ {0}(x) = \bigl(\sum _ {i=1}^{n} w _ {0i}(x)\bigr)\bigl(\sum _ {i=1}^{n} w _ {0i}(x)(X _ {i} - x)^{2}\bigr) - \bigl(\sum _ {i=1}^{n} w _ {0i}(x)(X _ {i} - x)\bigr)^{2} = \frac{1}{2}\sum _ {i=1}^{n}\sum _ {j=1}^{n} w _ {0i}(x)w _ {0j}(x)(X _ {i} - X _ {j})^{2}$, so $𝑴 _ {0}(x)$ (and analogously $𝑴 _ {1}(x)$ on $\lbrace X _ {i} \ge c\rbrace$) is symmetric positive definite and invertible if and only if at least two observations on that side of $c$ receive strictly positive kernel weight at distinct values $X _ {i} \ne X _ {j}$ (an event of probability tending to ${1}$ at $x = c$ whenever $f(c-), f(c+) \gt 0$, $h \to 0$, and $nh \to \infty$). Whenever $\det 𝑴 _ {1}(c) \gt 0$ and $\det 𝑴 _ {0}(c) \gt 0$, the effective linear-smoother weights $\ell _ {1i}(c) := e _ {1}^{\prime}𝑴 _ {1}(c)^{-1}Z _ {i}(c)K((X _ {i} - c)/h)\mathbb{1}\lbrace X _ {i} \ge c\rbrace$ in $\widehat{m}(c+) = \sum _ {i=1}^{n}\ell _ {1i}(c)Y _ {i}$ satisfy the exact finite-sample moment identities $\sum _ {i=1}^{n}\ell _ {1i}(c) = 1$ and $\sum _ {i=1}^{n}\ell _ {1i}(c)(X _ {i} - c) = 0$ (and likewise on $\lbrace X _ {i} \lt c\rbrace$; Ruppert and Wand (1994, Eq. 2.2)), reproducing affine functions on each side of $c$ without $O(h)$ boundary bias, while the second coordinate difference $[\widehat{\beta} _ {1}(c)] _ {2} - [\widehat{\beta} _ {0}(c)] _ {2} = \widehat{m}^{\prime}(c+) - \widehat{m}^{\prime}(c-)$ estimates the slope discontinuity for Regression Kink Designs.

**Note.** Section 21.4 Estimation. Source passage: Ch_21/Ch_21.md, lines 68-96; manuscript p. 749.

**Note (references).** (1) Ruppert, D. and M. P. Wand (1994), "Multivariate locally weighted least squares regression," The Annals of Statistics, 22(3), 1346-1370. · [DOI 10.1214/aos/1176325632](https://doi.org/10.1214/aos/1176325632)
