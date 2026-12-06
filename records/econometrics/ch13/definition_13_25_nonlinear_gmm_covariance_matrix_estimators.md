[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.25 nonlinear GMM covariance matrix estimators)

**Depends on:** Definition (13.25 nonlinear GMM estimator and efficient weight matrix)

**Statement.**
The asymptotic covariance matrices can be estimated by sample counterparts of the population matrices. For the case of a general weight matrix,

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1}\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{\Omega} \widehat{𝑾} \widehat{𝑸}\right)\left(\widehat{𝑸}^{\prime} \widehat{𝑾} \widehat{𝑸}\right)^{-1}
$$

where

$$
    \begin{gathered}
    \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n}\left(g _ {i}(\widehat{\beta})-\bar{g}\right)\left(g _ {i}(\widehat{\beta})-\bar{g}\right)^{\prime} \cr
    \bar{g}=n^{-1} \sum _ {i=1}^{n} g _ {i}(\widehat{\beta})
    \end{gathered}
$$

and

$$
    \widehat{𝑸}=\frac{1}{n} \sum _ {i=1}^{n} \frac{\partial}{\partial \beta^{\prime}} g _ {i}(\widehat{\beta}) .
$$

For the case of the iterated efficient weight matrix,

$$
    \widehat{𝑽} _ {\beta}=\left(\widehat{𝑸}^{\prime} \widehat{\Omega}^{-1} \widehat{𝑸}\right)^{-1} .
$$

**Note (addendum).** Mathematical completion: Under the regularity conditions of `Proposition 13.1` strengthened by the local quadratic envelope $𝔼[\sup _ {\beta \in \overline{B}(\beta _ {0}, r _ {0})}\Vert g _ {i}(\beta)\Vert^{2}] \lt \infty$, `Theorem 22.2` (ULLN) applied on $\overline{B}(\beta _ {0}, r _ {0})$ to $g _ {i}(\beta)g _ {i}(\beta)^{\prime}$, $g _ {i}(\beta)$, and $\frac{\partial}{\partial\beta^{\prime}}g _ {i}(\beta)$ together with $\widehat{\beta} \xrightarrow{p} \beta _ {0}$ yields $\widehat{\Omega} \xrightarrow{p} \Omega$ and $\widehat{𝑸} \xrightarrow{p} 𝑸$ (Newey and McFadden (1994, Theorem 4.5)). Whenever $𝑸^{\prime}𝑾𝑸$ is nonsingular (and ${\Omega \gt 0}$ for the efficient covariance $(\widehat{𝑸}^{\prime}\widehat{\Omega}^{-1}\widehat{𝑸})^{-1}$, which is valid for both two-step efficient and iterated GMM), $\widehat{𝑽} _ {\beta}$ is symmetric positive semidefinite and consistent for $𝑽 _ {\beta}$ w.p.a. 1.

**Note.** Section 13.25 Nonlinear GMM. Source passage: Ch_13/Ch_13.md, lines 751-776; manuscript p. 432-433.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
