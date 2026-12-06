[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.30 dynamic factor model)

**Depends on:** Definition (15.7 p-th order vector autoregression and characteristic roots)

**Statement.**
In Sections 11.13-11.16 we introduced the standard multi-factor model (11.23):

$$
    X _ {t}=\Lambda F _ {t}+u _ {t} \qquad (15.32)
$$

where $X _ {t}$ and $u _ {t}$ are $k \times 1, \Lambda$ is $k \times r$ with $r\lt k$, and $F _ {t}$ is $r \times 1$. The elements of $F _ {t}$ are called the common factors as they affect all elements of $X _ {t}$. The columns of $\Lambda$ are called the factor loadings. The variables $u _ {t}$ are called the idiosyncratic errors. It is often assumed that the elements of $X _ {t}$ have been transformed to be mean zero and have common variances.

In the time-series case it is natural to augment the model to allow for dynamic relationships. In particular we would like to allow $F _ {t}$ and $u _ {t}$ to be serially correlated. It is convenient to consider vector autoregressive models which can be written using lag operator notation as

$$
    𝑨(\mathrm{L}) F _ {t}=v _ {t} \qquad (15.33)
$$

$$
    𝑩(\mathrm{L}) u _ {t}=e _ {t} \qquad (15.34)
$$

where $𝑨(\mathrm{L})$ and $𝑩(\mathrm{L})$ are lag polynomials with $p$ and $q$ lags, respectively. Equations (15.32)-(15.33)-(15.34) together make the standard **dynamic factor model**. To simplify the model and aid identification, further restrictions are often imposed, in particular that the lag polynomial $𝑩(\mathrm{L})$ is diagonal.

Furthermore we may wish to generalize (15.32) to allow $F _ {t}$ to impact $X _ {t}$ via a distributed lag relationship. This generalization can be written as

$$
    X _ {t}=\Lambda(\mathrm{L}) F _ {t}+u _ {t} \qquad (15.35)
$$

where $\Lambda(\mathrm{L})$ is an $\ell^{th}$ order distributed lag of dimension $k \times r$. Equation (15.35), however, is not fundamentally different from (15.32). That is, if we define the stacked factor vector $\bar{F} _ {t}=\left(F _ {t}^{\prime}, F _ {t-1}^{\prime}, \ldots, F _ {t-\ell}^{\prime}\right)^{\prime}$ then (15.35) can be written in the form (15.32) with $\bar{F} _ {t}$ replacing $F _ {t}$ and the matrix $\Lambda$ replaced by $\left(\Lambda _ {1}, \Lambda _ {2}, \ldots, \Lambda _ {\ell}\right)$. Hence we will focus on the standard model (15.32)-(15.33)-(15.34).

**Referenced equations:**

$$
    X=\Lambda F+u \qquad (11.23)
$$

**Note (printed slip).** In rewriting the $\ell^{th}$-order distributed lag factor model (15.35) in the form (15.32) with $\bar{F} _ t = (F _ t^{\prime}, F _ {t-1}^{\prime}, \ldots, F _ {t-\ell}^{\prime})^{\prime}$, the loading matrix is printed as $(\Lambda _ 1, \Lambda _ 2, \ldots, \Lambda _ {\ell})$ with $\ell$ blocks; read $(\Lambda _ 0, \Lambda _ 1, \ldots, \Lambda _ {\ell})$ to match the $\ell + 1$ stacked factor blocks in $\bar{F} _ t$.

**Note (addendum).** Mathematical completion: In the dynamic factor system $X _ t = \Lambda F _ t + u _ t$, $𝑨(\mathrm{L})F _ t = v _ t$, $𝑩(\mathrm{L})u _ t = e _ t$ ($X _ t, u _ t, e _ t \in ℝ^k$, $F _ t, v _ t \in ℝ^r$ with $1 \le r \lt k$, $𝑨(z) = 𝑰 _ r - \sum _ {j=1}^p 𝑨 _ j z^j$, $𝑩(z) = 𝑰 _ k - \sum _ {j=1}^q 𝑩 _ j z^j$), existence of causal covariance-stationary factor and idiosyncratic processes requires all roots of $\det 𝑨(z) = 0$ and $\det 𝑩(z) = 0$ to lie strictly outside the unit circle ($\vert z\vert \gt 1$, `Theorem 15.7`), with white-noise innovations $(v _ t, e _ t)$ satisfying $𝔼[v _ t e _ s^{\prime}] = 𝟎$ for all $t, s \in ℤ$ so that common and idiosyncratic components are mutually orthogonal ($𝔼[F _ t u _ s^{\prime}] = 𝟎$ for all $t, s \in ℤ$). As in Chapter 11 (`Assumption 11.1`, `Theorem 11.9`), $(\Lambda, F _ t)$ is subject to rotational indeterminacy $\Lambda F _ t = (\Lambda 𝑹^{-1})(𝑹F _ t)$ for any nonsingular $𝑹 \in ℝ^{r \times r}$ (leaving $\mathop{\mathrm{span}}\nolimits(\Lambda)$ invariant while transforming $𝑨(z) \mapsto 𝑹𝑨(z)𝑹^{-1}$), requiring $r^2$ normalization restrictions (e.g., $\mathop{\mathrm{var}}\nolimits[F _ t] = 𝑰 _ r$ with diagonal positive-ordered $\Lambda^{\prime}\Lambda$, or unit lower-triangular leading $r \times r$ block of $\Lambda$) alongside diagonal or weakly cross-correlated $\Sigma _ e$ (Stock and Watson (2016)).

**Note.** Section 15.30 Dynamic Factor Models. Source passage: Ch_15/Ch_15.md, lines 1159-1185; manuscript p. 543.

**Note (references).** (1) Stock, James H. and Mark W. Watson (2016): “Factor models and structural vector autoregressions in macroeconomics,” in John B. Taylor and Harald Uhlig (editors), *Handbook of Macroeconomics*, Volume 2, Elsevier. · [DOI 10.1016/bs.hesmac.2016.04.002](https://doi.org/10.1016/bs.hesmac.2016.04.002)
