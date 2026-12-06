[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.2 vector autoregressive model)

**Depends on:** none

**Statement.**
The above derivation assumed a single lag. If the equations include $p$ lags of each variable we obtain the $p^{t h}$ order **vector autoregressive (VAR)** model

$$
    Y _ {t}=a _ {0}+𝑨 _ {1} Y _ {t-1}+𝑨 _ {2} Y _ {t-2}+\cdots+𝑨 _ {p} Y _ {t-p}+e _ {t} . \qquad (15.1)
$$

Furthermore, there is nothing special about the two variable case. The notation in (15.1) allows $Y _ {t}=$ $\left(Y _ {1 t}, \ldots, Y _ {m t}\right)^{\prime}$ to be a vector of dimension $m$ in which case the matrices $𝑨 _ {\ell}$ are $m \times m$ and the error $e _ {t}$ is $m \times 1$. We will denote the elements of $𝑨 _ {\ell}$ using the notation

$$
    𝑨 _ {\ell}=\left[\begin{array}{cccc}
    a _ {11, \ell} & a _ {12, \ell} & \cdots & a _ {1 m, \ell} \cr
    a _ {21, \ell} & a _ {22, \ell} & \cdots & a _ {2 m, \ell} \cr
    \vdots & \vdots & & \vdots \cr
    a _ {m 1, \ell} & a _ {m 2, \ell} & \cdots & a _ {m m, \ell}
    \end{array}\right] .
$$

The error $e _ {t}=\left(e _ {1 t}, \ldots, e _ {m t}\right)^{\prime}$ is the component of $Y _ {t}$ which is unforecastable at time $t-1$. However, the components of $Y _ {t}$ are contemporaneously correlated. Therefore the contemporaneous covariance matrix $\Sigma=𝔼\left[e e^{\prime}\right]$ is non-diagonal.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$, let $(Y _ t) _ {t \in ℤ}$ and $(e _ t) _ {t \in ℤ}$ be $(ℱ, ℬ(ℝ^m))$-measurable random vectors ($m \ge 1, p \ge 1$), $a _ 0 \in ℝ^m$, and $𝑨 _ 1, \dots, 𝑨 _ p \in ℝ^{m \times m}$. Existence of a finite time-invariant contemporaneous covariance matrix $\Sigma = 𝔼[e _ t e _ t^{\prime}] \in ℝ^{m \times m}$ (printed without subscript $t$) requires $𝔼\Vert e _ t\Vert^2 = \mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$ and $𝔼[e _ t] = 0$, under which $\Sigma$ is symmetric positive semidefinite ($\Sigma^{\prime} = \Sigma \ge 0$, since $v^{\prime}\Sigma v = 𝔼[(v^{\prime}e _ t)^2] \ge 0$ for all $v \in ℝ^m$). Calling $e _ t$ unforecastable at time $t - 1$ corresponds either to linear projection orthogonality $𝔼[e _ t] = 0$ and $𝔼[e _ t Y _ {t-k}^{\prime}] = 𝟎$ for all $k \ge 1$ (`Theorem 15.1`) or, for nonlinear forecast optimality in $L^2$, to the martingale difference condition $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ with $ℱ _ {t-1} = \sigma(Y _ {t-1}, Y _ {t-2}, \dots)$ (`Theorem 15.10`); furthermore, because every equation in (15.1) shares the identical regressor vector $(1, Y _ {t-1}^{\prime}, \dots, Y _ {t-p}^{\prime})^{\prime}$, the system is a common-regressor multivariate linear model in the sense of Zyskind (1967, Theorem 1).

**Note.** Motivated by stacking single-equation autoregressive distributed lag models from Section 14.41; falls in the class of multivariate regression models studied in Chapter 11. Section 15.2 Multiple Equation Time Series Models. Source passage: Ch_15/Ch_15.md, lines 35-52; manuscript p. 512-513.

**Note (references).** (1) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)
