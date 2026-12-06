[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.30 static form of dynamic factor model)

**Depends on:** Definition (15.30 dynamic factor model)

**Statement.**
Define the inverse lag operators $𝑫(\mathrm{L})=𝑨(\mathrm{L})^{-1}$ and $𝑪(\mathrm{L})=𝑩(\mathrm{L})^{-1}$. Then by applying $𝑪(\mathrm{L})$ to (15.32) and $𝑫(\mathrm{L})$ to (15.33) we obtain

$$
    \begin{aligned}
    𝑪(\mathrm{L}) X _ {t} & =𝑪(\mathrm{L}) \Lambda F _ {t}+𝑪(\mathrm{L}) u _ {t} \cr
    & =𝑪(\mathrm{L}) \Lambda 𝑫(\mathrm{L}) v _ {t}+e _ {t} \cr
    & =\Lambda(\mathrm{L}) v _ {t}+e _ {t}
    \end{aligned}
$$

where $\Lambda(\mathrm{L})=𝑪(\mathrm{L}) \Lambda 𝑫(\mathrm{L})$. For simplicity treat this lag polynomial as if it has $\ell$ lags. Using the same stacking trick from the previous paragraph and defining $V _ {t}=\left(v _ {t}^{\prime}, v _ {t-1}^{\prime}, \ldots, v _ {t-\ell}^{\prime}\right)^{\prime}$ we find that this model can be written as

$$
    𝑪(\mathrm{L}) X _ {t}=𝑯 V _ {t}+e _ {t} \qquad (15.36)
$$

for some $k \times r \ell$ matrix $𝑯$. This is known as the **static form** of the dynamic factor model. It shows that $X _ {t}$ can be written as a function of its own lags plus a linear function of the serially uncorrelated factors $V _ {t}$ and a serially uncorrelated error $e _ {t}$.

The static form (15.36) is convenient as factor regression can be used for estimation. The model is identical to factor regression with additional regressors as described in Section 11.15. (The additional regressors are the lagged values of $X _ {t}$.) In that section it is described how to estimate the coefficients and factors by iterating between multivariate least squares and factor regression.

To estimate the explicit dynamic model (15.32)-(15.33)-(15.34) state-space methods are convenient. For details and references see Stock and Watson (2016).

The dynamic factor model (15.32)-(15.33)-(15.34) can be estimated in Stata using `dfactor`.

**Referenced equations:**

$$
    X _ {t}=\Lambda F _ {t}+u _ {t} \qquad (15.32)
$$

$$
    𝑨(\mathrm{L}) F _ {t}=v _ {t} \qquad (15.33)
$$

$$
    𝑩(\mathrm{L}) u _ {t}=e _ {t} \qquad (15.34)
$$

**Note (printed slip).** Following (15.36), the matrix $𝑯$ multiplying $V _ t = (v _ t^{\prime}, v _ {t-1}^{\prime}, \ldots, v _ {t-\ell}^{\prime})^{\prime}$ is stated to be $k \times r\ell$; read $k \times r(\ell + 1)$ since $V _ t$ stacks $\ell + 1$ vectors of dimension $r \times 1$.

**Note (addendum).** Mathematical completion: Note a key lag-operator correction in deriving (15.36) from (15.32)-(15.34): because (15.34) already specifies $𝑩(\mathrm{L})u _ t = e _ t$ (with $𝑩(z) = 𝑰 _ k - \sum _ {j=1}^q 𝑩 _ j z^j$ a finite $q$-th order polynomial), applying $𝑪(\mathrm{L}) = 𝑩(\mathrm{L})^{-1}$ to $u _ t$ would produce $𝑩(\mathrm{L})^{-1}u _ t = 𝑩(\mathrm{L})^{-2}e _ t \ne e _ t$; instead, premultiplying (15.32) $X _ t = \Lambda F _ t + u _ t$ directly by **$𝑩(\mathrm{L})$** (and substituting $F _ t = 𝑫(\mathrm{L})v _ t$ with $𝑫(\mathrm{L}) = 𝑨(\mathrm{L})^{-1}$ under causal stability $\det 𝑨(z) \ne 0$ on $\vert z\vert \le 1$) gives $𝑩(\mathrm{L})X _ t = 𝑩(\mathrm{L})\Lambda F _ t + 𝑩(\mathrm{L})u _ t = 𝑩(\mathrm{L})\Lambda 𝑫(\mathrm{L})v _ t + e _ t$, which has finitely many ($q$) lags of $X _ t$ on the left-hand side. Furthermore, observe the distinction between two static representations (Stock and Watson (2016)): (i) in terms of the *dynamic factor innovations* $v _ t$, $𝑫(\mathrm{L}) = 𝑨(\mathrm{L})^{-1} = \sum _ {j=0}^{\infty} 𝑫 _ j \mathrm{L}^j$ is an *infinite-order* lag polynomial whenever $p \ge 1$ and $𝑨(\mathrm{L})$ is not unimodular, so truncating $𝑩(\mathrm{L})\Lambda 𝑫(\mathrm{L})$ at lag $\ell$ in (15.36) with $V _ t = (v _ t^{\prime}, \dots, v _ {t-\ell}^{\prime})^{\prime} \in ℝ^{r(\ell+1)}$ and $𝑯 \in ℝ^{k \times r(\ell+1)}$ is a finite-lag approximation (exact when $p = 0$ so $𝑫(\mathrm{L}) = 𝑰 _ r$ and $\ell = q$); whereas (ii) stacking the *factors* $\widetilde{F} _ t := (F _ t^{\prime}, F _ {t-1}^{\prime}, \dots, F _ {t-q}^{\prime})^{\prime} \in ℝ^{r(q+1)}$ gives the **exact** finite-dimensional static representation $𝑩(\mathrm{L})X _ t = \widetilde{𝑯}\widetilde{F} _ t + e _ t$ with $\widetilde{𝑯} = [\Lambda, -𝑩 _ 1\Lambda, \dots, -𝑩 _ q\Lambda] \in ℝ^{k \times r(q+1)}$ without inverting $𝑨(\mathrm{L})$.

**Note.** Section 15.30 Dynamic Factor Models. Source passage: Ch_15/Ch_15.md, lines 1187-1209; manuscript p. 543-544.

**Note (references).** (1) Stock, James H. and Mark W. Watson (2016): “Factor models and structural vector autoregressions in macroeconomics,” in John B. Taylor and Harald Uhlig (editors), *Handbook of Macroeconomics*, Volume 2, Elsevier. · [DOI 10.1016/bs.hesmac.2016.04.002](https://doi.org/10.1016/bs.hesmac.2016.04.002)
