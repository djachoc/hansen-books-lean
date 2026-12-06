[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition (16.12 unit root AR(p) reparameterization)

**Depends on:** none

**Statement.**
Assume that $Y _ {t}$ satisfies $a(\mathrm{\nobreakspace L}) \Delta Y _ {t}=e _ {t}$ where $a(z)$ is a $p-1$ order invertible lag polynomial and $e _ {t}$ is a stationary MDS with finite variance $\sigma^{2}$. Then $Y _ {t}$ can be written as the AR(p) process

$$
    Y _ {t}=a _ {1} Y _ {t-1}+\cdots+a _ {p} Y _ {t-p}+e _ {t} \qquad (16.6)
$$

where the coefficients satisfy $a _ {1}+\cdots+a _ {p}=1$. Let $\widehat{a}$ be the least squares estimator of $a=\left(a _ {1}, \ldots, a _ {p}\right)$. We now describe its sampling distribution.

Let $B$ be the $p \times p$ matrix which transforms $\left(Y _ {t-1}, \ldots, Y _ {t-p}\right)$ to $\left(Y _ {t-1}, \Delta Y _ {t-1}, \ldots, \Delta Y _ {t-p+1}\right)$, for example when $p=3$ then

$$
    B=\left[\begin{array}{ccc}1 & 0 & 0 \cr 1 & -1 & 0 \cr 0 & 1 & -1\end{array}\right] .
$$

Make the partition $B^{-1 \prime} a=(\rho, \beta)$ where $\rho \in ℝ$ and $\beta \in ℝ^{p-1}$. Then the AR(p) model can be written as

$$
    Y _ {t}=\rho Y _ {t-1}+\beta^{\prime} X _ {t-1}+e _ {t} \qquad (16.7)
$$

where $X _ {t-1}=\left(\Delta Y _ {t-1}, \ldots, \Delta Y _ {t-p+1}\right)$. The leading coefficient is $\rho=a _ {1}+\cdots+a _ {p}=1$. This transformation separates the regressors into the unit root component $Y _ {t-1}$ and the stationary component $X _ {t-1}$.

**Note (addendum).** Mathematical completion: For general order $p \ge 1$, let $Z _ {t-1} := (Y _ {t-1}, Y _ {t-2}, \dots, Y _ {t-p})^{\prime} \in ℝ^{p}$ and $W _ {t-1} := (Y _ {t-1}, \Delta Y _ {t-1}, \dots, \Delta Y _ {t-p+1})^{\prime} \in ℝ^{p}$ (for $p = 1$, $X _ {t-1}$ is empty and $B = [1]$). The $p \times p$ lower-bidiagonal matrix $B$ with entries $B _ {1,1} = 1$, $B _ {i,i-1} = 1$ and $B _ {i,i} = -1$ for $2 \le i \le p$, and ${0}$ elsewhere satisfies $W _ {t-1} = B Z _ {t-1}$ and $\det(B) = (-1)^{p-1} \ne 0$. Its inverse is the lower-triangular matrix $(B^{-1}) _ {i,1} = 1$ ($1 \le i \le p$), $(B^{-1}) _ {i,j} = -1$ ($2 \le j \le i \le p$), and ${0}$ for $j \gt i$, so its inverse transpose $B^{-1\prime}$ is upper-triangular with first row $(1, 1, \dots, 1)$ and $k$-th row $(0, \dots, 0, -1, \dots, -1)$ starting at column $k$ ($2 \le k \le p$). Consequently $Z _ {t-1}^{\prime}a = (BZ _ {t-1})^{\prime}(B^{-1\prime}a) = W _ {t-1}^{\prime}(\rho, \beta^{\prime})^{\prime}$ holds identically with exact closed-form coefficients $\rho = \sum _ {j=1}^{p}a _ {j}$ and $\beta _ {k} = -\sum _ {j=k+1}^{p}a _ {j}$ ($k = 1, \dots, p - 1$), and $a = B^{\prime}(\rho, \beta^{\prime})^{\prime}$. Expanding $a(\mathrm{L})\Delta Y _ {t} = (1 - \sum _ {k=1}^{p-1}\beta _ {k}\mathrm{L}^{k})(Y _ {t} - Y _ {t-1}) = e _ {t}$ shows directly that $a(z) = 1 - \sum _ {k=1}^{p-1}\beta _ {k}z^{k}$ and $1 - \sum _ {j=1}^{p}a _ {j}z^{j} = (1 - z)a(z) + (1 - \rho)z$, so $\rho = 1$ if and only if $1 - \sum _ {j=1}^{p}a _ {j}z^{j}$ has a root at $z = 1$, and $a(1) = 1 - \sum _ {k=1}^{p-1}\beta _ {k} \gt 0$ because real-coefficient $a(z)$ satisfies $a(0) = 1 \gt 0$ and has no roots on $[0, 1]$ by invertibility.

**Note.** Defines the unit-root levels AR(p) model $Y _ t = a _ 1 Y _ {t-1} + \dots + a _ p Y _ {t-p} + e _ t$ (16.6) with $a _ 1 + \dots + a _ p = 1$ and its nonsingular linear reparameterization $Y _ t = \rho Y _ {t-1} + \beta' X _ {t-1} + e _ t$ (16.7) separating the unit-root regressor $Y _ {t-1}$ ($\rho = a _ 1 + \dots + a _ p = 1$) from the stationary lagged differences $X _ {t-1} = (\Delta Y _ {t-1}, \dots, \Delta Y _ {t-p+1})$. Section 16.12 AR(p) Models with a Unit Root. Source passage: Ch_16/Ch_16.md, lines 563-577; manuscript p. 565.
