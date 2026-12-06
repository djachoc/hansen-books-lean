[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.22 invertible lag polynomial)

**Depends on:** Definition 14.7

**Statement.**
This illustrates another important concept. We say that a polynomial $\alpha(z)$ is **invertible** if

$$
    \alpha(z)^{-1}=\sum _ {j=0}^{\infty} a _ {j} z^{j}
$$

is absolutely convergent. In particular, the AR(1) autoregressive polynomial $\alpha(z)=1-\alpha _ {1} z$ is invertible if $\left\vert\alpha _ {1}\right\vert\lt1$. This is the same condition as for stationarity of the AR(1) process. Invertibility turns out to be a useful property.

**Note (addendum).** Mathematical completion: Under $\vert\alpha _ 1\vert \lt 1$, $(1 - \alpha _ 1 z)^{-1} = \sum _ {j=0}^\infty \alpha _ 1^j z^j$ converges absolutely in the Wiener algebra $𝒲 _ 0$ (`Theorem 14.19`) for all $\vert z\vert \le 1$. On the space of covariance-stationary $L^2$ processes (or strictly stationary $L^1$ processes, `Theorem 14.3`), the bounded linear operator $B := \sum _ {j=0}^\infty \alpha _ 1^j \mathrm{L}^j$ satisfies the exact two-sided operator inverse identity $B(1 - \alpha _ 1 \mathrm{L})Z _ t = \lim _ {N \to \infty} \sum _ {j=0}^N \alpha _ 1^j (Z _ {t-j} - \alpha _ 1 Z _ {t-j-1}) = Z _ t - \lim _ {N \to \infty} \alpha _ 1^{N+1}Z _ {t-N-1} = Z _ t$ and $(1 - \alpha _ 1 \mathrm{L})BZ _ t = Z _ t$ in $L^2$ (respectively $L^1$ and $ℙ$-a.s.), with constants transforming as $(1 - \alpha _ 1 \mathrm{L})^{-1}\alpha _ 0 = \big(\sum _ {j=0}^\infty \alpha _ 1^j\big)\alpha _ 0 = \frac{\alpha _ 0}{1 - \alpha _ 1}$.

**Note.** Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 943-949; manuscript p. 469.
