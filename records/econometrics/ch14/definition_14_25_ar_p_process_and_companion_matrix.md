[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.25 AR(p) process and companion matrix)

**Depends on:** Definition 14.2, Definition 14.6, Definition 14.7, Definition (14.7 ergodicity), Definition (14.18 infinite-order autoregressive representation and polynomial roots)

**Statement.**
The **p**$^{t h}$**-order autoregressive process**, denoted **AR(p)**, is

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t} \qquad (14.38)
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process.

Using the lag operator,

$$
    Y _ {t}-\alpha _ {1} \mathrm{\nobreakspace L} Y _ {t}-\alpha _ {2} \mathrm{\nobreakspace L}^{2} Y _ {t}-\cdots-\alpha _ {p} \mathrm{\nobreakspace L}^{p} Y _ {t}=\alpha _ {0}+e _ {t},
$$

or $\alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+e _ {t}$ where

$$
    \alpha(\mathrm{L})=1-\alpha _ {1} \mathrm{\nobreakspace L}-\alpha _ {2} \mathrm{\nobreakspace L}^{2}-\cdots-\alpha _ {p} \mathrm{\nobreakspace L}^{p} . \qquad (14.39)
$$

We call $\alpha(z)$ the autoregressive polynomial of $Y _ {t}$.

We find conditions for the stationarity of $Y _ {t}$ by a technique similar to that used for the AR(2) process. Set $\widetilde{Y} _ {t}=\left(Y _ {t}, Y _ {t-1}, \ldots, Y _ {t-p+1}\right)^{\prime}$ and $\widetilde{e} _ {t}=\left(a _ {0}+e _ {t}, 0, \ldots, 0\right)^{\prime}$. Equation (14.38) implies that $\widetilde{Y} _ {t}$ satisfies the VAR(1) equation (14.33) with

$$
    𝑨=\left(\begin{array}{ccccc}
    \alpha _ {1} & \alpha _ {2} & \cdots & \alpha _ {p-1} & \alpha _ {p} \cr
    1 & 0 & \cdots & 0 & 0 \cr
    0 & 1 & \cdots & 0 & 0 \cr
    \vdots & \vdots & \ddots & \vdots & \vdots \cr
    0 & 0 & \cdots & 1 & 0
    \end{array}\right) . \qquad (14.40)
$$

As shown in the proof of Theorem 14.23 below, the eigenvalues $\lambda _ {j}$ of $𝑨$ are the reciprocals of the roots $r _ {j}$ of the autoregressive polynomial (14.39). The roots $r _ {j}$ are the solutions to $\alpha\left(r _ {j}\right)=0$. Theorem 15.6 shows that stationarity of $\widetilde{Y} _ {t}$ holds if the eigenvalues $\lambda _ {j}$ are less than one in absolute value, or equivalently when the roots $r _ {j}$ are greater than one in absolute value. For complex numbers the equation $\vert z\vert=1$ defines the **unit circle** (the circle with radius of unity). We therefore say that $\text{"}z$ lies outside the unit circle" if $\vert z\vert\gt1$.

**Referenced equations:**

$$
    \widetilde{Y} _ {t}=𝑨 \widetilde{Y} _ {t-1}+\widetilde{e} _ {t} \qquad (14.33)
$$

**Note (printed slip).** The companion innovation vector prints Latin italic $a _ {0}$ in $\widetilde{e} _ {t}=(a _ {0}+e _ {t},0,\ldots,0)^{\prime}$; read $\alpha _ {0}$, the intercept of (14.38).

**Note (addendum).** Mathematical completion: To verify the fundamental companion-matrix determinant identities in Lean 4 (`Matrix.charpoly` in `Mathlib`; Horn and Johnson (2012, Section 3.3.2), Lütkepohl (2005, Equation 2.1.9)), let $𝑨 \in ℝ^{p \times p}$ be (14.40) and prove by induction on $p \ge 1$ that $\det(𝑰 _ p - 𝑨z) = 1 - \alpha _ 1 z - \cdots - \alpha _ p z^p = \alpha(z)$ for all $z \in ℂ$. For $p = 1$, $\det(1 - \alpha _ 1 z) = 1 - \alpha _ 1 z$. For $p \ge 2$, expand $\det(𝑰 _ p - 𝑨z)$ by cofactors along the last column: the $(1, p)$ entry is $-\alpha _ p z$, whose $(1, p)$ minor is lower-triangular with diagonal $(-z, -z, \dots, -z) \in ℂ^{p-1}$ and determinant $(-z)^{p-1}$, contributing $(-1)^{1+p}(-\alpha _ p z)(-z)^{p-1} = -\alpha _ p z^p$; the $(p, p)$ entry is ${1}$, whose $(p, p)$ minor is $𝑰 _ {p-1} - 𝑨 _ {[1:p-1]}z$ with determinant $1 - \alpha _ 1 z - \cdots - \alpha _ {p-1}z^{p-1}$ by the inductive hypothesis; all other entries in column $p$ are ${0}$, summing to $\alpha(z)$. Substituting $z = \lambda^{-1}$ for ${\lambda \ne 0}$ and multiplying by $\lambda^p$ (and extending to $\lambda = 0$ by polynomial continuity) yields the characteristic polynomial $\det(\lambda 𝑰 _ p - 𝑨) = \lambda^p - \alpha _ 1 \lambda^{p-1} - \cdots - \alpha _ p$.

**Note.** Section 14.25 AR(p) Processes. Source passage: Ch_14/Ch_14.md, lines 1081-1115; manuscript p. 474.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)
