[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.24 AR(2) process and companion VAR(1) form)

**Depends on:** Definition 14.2, Definition 14.6, Definition 14.7, Definition (14.7 ergodicity)

**Statement.**
The **second-order autoregressive process**, denoted **AR(2)**, is

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+e _ {t} \qquad (14.31)
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process. The dynamic patterns of an AR(2) process are more complicated than an AR(1) process.

Using the lag operator we can write (14.31) as

$$
    Y _ {t}-\alpha _ {1} \mathrm{\nobreakspace L} Y _ {t}-\alpha _ {2} \mathrm{\nobreakspace L}^{2} Y _ {t}=\alpha _ {0}+e _ {t},
$$

or $\alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+e _ {t}$ where $\alpha(\mathrm{L})=1-\alpha _ {1} \mathrm{\nobreakspace L}-\alpha _ {2} \mathrm{\nobreakspace L}^{2}$. We call $\alpha(z)$ the **autoregressive polynomial** of $Y _ {t}$.

We would like to find the conditions for the stationarity of $Y _ {t}$. It turns out that it is convenient to transform the process (14.31) into a VAR(1) process (to be studied in the next chapter). Set $\widetilde{Y} _ {t}=\left(Y _ {t}, Y _ {t-1}\right)^{\prime}$, which is stationary if and only if $Y _ {t}$ is stationary. Equation (14.31) implies that $\widetilde{Y} _ {t}$ satisfies

$$
    \binom{Y _ {t}}{Y _ {t-1}}=\left(\begin{array}{cc}
    \alpha _ {1} & \alpha _ {2} \cr
    1 & 0
    \end{array}\right)\binom{Y _ {t-1}}{Y _ {t-2}}+\binom{a _ {0}+e _ {t}}{0}
$$

or

$$
    \widetilde{Y} _ {t}=𝑨 \widetilde{Y} _ {t-1}+\widetilde{e} _ {t} \qquad (14.33)
$$

where

$$
    𝑨=\left(\begin{array}{cc}\alpha _ {1} & \alpha _ {2} \cr 1 & 0\end{array}\right)
$$

and $\widetilde{e} _ {t}=\left(a _ {0}+e _ {t}, 0\right)^{\prime}$.

**Note (printed slip).** The companion VAR(1) display and the inline definition of $\widetilde{e} _ {t}$ print Latin italic $a _ {0}$ in $(a _ {0}+e _ {t}, 0)^{\prime}$; read $\alpha _ {0}$, the intercept of (14.31).

**Note (addendum).** Mathematical completion: The scalar $\mathop{\mathrm{AR}}\nolimits(2)$ equation $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + \alpha _ 2 Y _ {t-2} + e _ t$ is algebraically equivalent to the 2-dimensional companion $\mathop{\mathrm{VAR}}\nolimits(1)$ system $\widetilde{Y} _ t = \widetilde{a} + 𝑨\widetilde{Y} _ {t-1} + \widetilde{e} _ t$ for $\widetilde{Y} _ t = (Y _ t, Y _ {t-1})'$, $\widetilde{a} = (\alpha _ 0, 0)'$, $\widetilde{e} _ t = (e _ t, 0)'$, and

$$
    𝑨 = \begin{pmatrix} \alpha _ 1 & \alpha _ 2 \cr 1 & 0 \end{pmatrix}
$$

because the first row reproduces $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + \alpha _ 2 Y _ {t-2} + e _ t$ and the second row is the tautology $Y _ {t-1} = Y _ {t-1}$. Expanding

$$
    \det(\lambda 𝑰 _ 2 - 𝑨) = \det\begin{pmatrix} \lambda - \alpha _ 1 & -\alpha _ 2 \cr -1 & \lambda \end{pmatrix} = \lambda^2 - \alpha _ 1\lambda - \alpha _ 2
$$

and $\det(𝑰 _ 2 - 𝑨z) = 1 - \alpha _ 1 z - \alpha _ 2 z^2 = \alpha(z)$ confirms that for ${\lambda \ne 0}$, $\lambda$ is an eigenvalue of $𝑨$ iff $z = \lambda^{-1}$ is a root of $\alpha(z) = 0$ (and when $\alpha _ 2 = 0$, $𝑨$ has eigenvalues $\lbrace\alpha _ 1, 0\rbrace$ while $\alpha(z) = 1 - \alpha _ 1 z$ has degree ${1}$).

**Note.** Section 14.24 Second-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 982-988, 998-1004, 1006-1021; manuscript p. 471.
