[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.10 boundary projected kernel and moments)

**Depends on:** Definition 19.1

**Statement.**
Define the kernel moments $\nu _ {j}=\int _ {0}^{\infty} u^{j} K(u) d u, \pi _ {j}=\int _ {0}^{\infty} u^{j} K(u)^{2} d u$, and projected kernel

$$
    K^{\ast}(u)=\left[\begin{array}{ll}
    1 & 0
    \end{array}\right]\left[\begin{array}{cc}
    \nu _ {0} & \nu _ {1} \cr
    \nu _ {1} & \nu _ {2}
    \end{array}\right]^{-1}\left[\begin{array}{c}
    1 \cr
    u
    \end{array}\right] K(u)=\frac{\nu _ {2}-\nu _ {1} u}{\nu _ {0} \nu _ {2}-\nu _ {1}^{2}} K(u) .
$$

Define its second moment

$$
    \sigma _ {K^{\ast}}^{2}=\int _ {0}^{\infty} u^{2} K^{\ast}(u) d u=\frac{\nu _ {2}^{2}-\nu _ {1} \nu _ {3}}{\nu _ {0} \nu _ {2}-\nu _ {1}^{2}}
$$

and roughness

$$
    R _ {K}^{\ast}=\int _ {0}^{\infty} K^{\ast}(u)^{2} d u=\frac{\nu _ {2}^{2} \pi _ {0}-2 \nu _ {1} \nu _ {2} \pi _ {1}+\nu _ {1}^{2} \pi _ {2}}{\left(\nu _ {0} \nu _ {2}-\nu _ {1}^{2}\right)^{2}} .
$$

**Note (addendum).** Mathematical completion: Under `Definition 19.1`, all half-line moments $\nu _ {j} = \int _ {0}^{\infty} u^{j}K(u)\thinspace du$ ($j \ge 0$, with $\nu _ {0} = \frac{1}{2}$) and $\pi _ {j} = \int _ {0}^{\infty} u^{j}K(u)^{2}\thinspace du \le \bar{K}\nu _ {j}$ are finite, and the matrix

$$
    𝑵 _ {0} := \begin{pmatrix} \nu _ {0} & \nu _ {1} \cr \nu _ {1} & \nu _ {2} \end{pmatrix}
$$

is strictly positive definite for *every* kernel satisfying `Definition 19.1`: since $K \ge 0$ and $\nu _ {0} = \frac{1}{2} \gt 0$, $K$ cannot vanish a.e. or concentrate on a single point, so strict Cauchy–Schwarz on $([0, \infty), K(u)\thinspace du)$ gives $\det 𝑵 _ {0} = \nu _ {0}\nu _ {2} - \nu _ {1}^{2} = \frac{1}{2}\int _ {0}^{\infty}\int _ {0}^{\infty}(u - v)^{2}K(u)K(v)\thinspace du\thinspace dv \gt 0$, ensuring $K^{\ast}(u)$, $\sigma _ {K^{\ast}}^{2}$, and $R _ {K}^{\ast} \gt 0$ are always well-defined without division by zero. On $[0, \infty)$, the projected equivalent kernel $K^{\ast}(u)$ satisfies $\int _ {0}^{\infty} K^{\ast}(u)\thinspace du = \frac{\nu _ {2}\nu _ {0} - \nu _ {1}^{2}}{\nu _ {0}\nu _ {2} - \nu _ {1}^{2}} = 1$ and $\int _ {0}^{\infty} u K^{\ast}(u)\thinspace du = \frac{\nu _ {2}\nu _ {1} - \nu _ {1}\nu _ {2}}{\nu _ {0}\nu _ {2} - \nu _ {1}^{2}} = 0$ (hence takes negative values for $u \gt \nu _ {2}/\nu _ {1}$ on $\mathop{\mathrm{supp}}\nolimits(K){}$). Crucially for Lean formalization, despite the squared-looking symbol $\sigma _ {K^{\ast}}^{2}$, the quantity $\sigma _ {K^{\ast}}^{2} = \int _ {0}^{\infty} u^{2}K^{\ast}(u)\thinspace du = \frac{\nu _ {2}^{2} - \nu _ {1}\nu _ {3}}{\nu _ {0}\nu _ {2} - \nu _ {1}^{2}}$ is **strictly negative** for every kernel satisfying `Definition 19.1`, because strict Cauchy–Schwarz applied to $u^{1/2}$ and $u^{3/2}$ under $K(u)\thinspace du$ gives $\nu _ {2} = \int _ {0}^{\infty} u^{1/2}\cdot u^{3/2}K(u)\thinspace du \lt (\int _ {0}^{\infty} u K(u)\thinspace du)^{1/2}(\int _ {0}^{\infty} u^{3}K(u)\thinspace du)^{1/2} = (\nu _ {1}\nu _ {3})^{1/2}$, i.e. $\nu _ {2}^{2} - \nu _ {1}\nu _ {3} \lt 0$ (for instance, $\sigma _ {K^{\ast}}^{2} = -\frac{1}{2}$ for Rectangular, $-\frac{3}{5}$ for Triangular, $-\frac{11}{19}$ for Epanechnikov, and $\frac{\pi - 4}{\pi - 2} \approx -0.7519$ for Gaussian).

**Note.** Section 19.10 Estimation at a Boundary. Source passage: Ch_19/Ch_19.md, lines 411-435; manuscript p. 684.
