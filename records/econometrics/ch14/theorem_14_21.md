[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.21

**Depends on:** Definition 14.2, Definition 14.3, Definition 14.6, Definition 14.7, Definition (14.7 ergodicity), Definition (14.22 AR(1) process and autoregressive polynomial), Theorem 14.3, Theorem 14.5, Theorem 14.6, Theorem 14.20

**Regime.** AR(1) process (14.25) with strictly stationary and ergodic white noise e_t, E&#124;e_t&#124; < infty, and &#124;alpha_1&#124; < 1

**Delivers.** convergent MA(infty) representation Y_t = mu + sum\_{j=0}^infty alpha_1^j e\_{t-j} with mu = alpha_0/(1 - alpha_1), plus strict stationarity and ergodicity

**Statement.**
**Theorem 14.21** If $𝔼\left\vert e _ {t}\right\vert\lt\infty$ and $\left\vert\alpha _ {1}\right\vert\lt1$ then the AR(1) process (14.25) has the convergent representation

$$
    Y _ {t}=\mu+\sum _ {j=0}^{\infty} \alpha _ {1}^{j} e _ {t-j} \qquad (14.27)
$$

where $\mu=\alpha _ {0} /\left(1-\alpha _ {1}\right)$. The AR(1) process $Y _ {t}$ is strictly stationary and ergodic.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+e _ {t} \qquad (14.25)
$$

$$
    \left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right) Y _ {t}=\alpha _ {0}+e _ {t} . \qquad (14.28)
$$

**Proof.**
Our first goal is to obtain conditions under which (14.25) is stationary. We can do so by showing that $Y _ {t}$ can be written as a convergent linear process and then appealing to Theorem 14.5. To find a linear process representation for $Y _ {t}$ we can use backward recursion. Notice that $Y _ {t}$ in (14.25) depends on its previous value $Y _ {t-1}$. If we take (14.25) and lag it one period we find $Y _ {t-1}=\alpha _ {0}+\alpha _ {1} Y _ {t-2}+e _ {t-1}$. Substituting this into (14.25) we find

$$
    \begin{aligned}
    Y _ {t} & =\alpha _ {0}+\alpha _ {1}\left(\alpha _ {0}+\alpha _ {1} Y _ {t-2}+e _ {t-1}\right)+e _ {t} \cr
    & =\alpha _ {0}+\alpha _ {1} \alpha _ {0}+\alpha _ {1}^{2} Y _ {t-2}+\alpha _ {1} e _ {t-1}+e _ {t} .
    \end{aligned}
$$

Similarly we can lag (14.31) twice to find $Y _ {t-2}=\alpha _ {0}+\alpha _ {1} Y _ {t-3}+e _ {t-2}$ and can be used to substitute out $Y _ {t-2}$. Continuing recursively $t$ times, we find

$$
    \begin{aligned}
    Y _ {t} & =\alpha _ {0}\left(1+\alpha _ {1}+\alpha _ {1}^{2}+\cdots+\alpha _ {1}^{t-1}\right)+\alpha _ {1}^{t} Y _ {0}+\alpha _ {1}^{t-1} e _ {1}+\alpha _ {1}^{t-2} e _ {2}+\cdots+e _ {t} \cr
    & =\alpha _ {0} \sum _ {j=0}^{t-1} \alpha _ {1}^{j}+\alpha _ {1}^{t} Y _ {0}+\sum _ {j=0}^{t-1} \alpha _ {1}^{j} e _ {t-j} . \qquad (14.26)
    \end{aligned}
$$

Thus $Y _ {t}$ equals an intercept plus the scaled initial condition $\alpha _ {1}^{t} Y _ {0}$ and the moving average $\sum _ {j=0}^{t-1} \alpha _ {1}^{j} e _ {t-j}$.

Now suppose we continue this recursion into the infinite past. By Theorem 14.3 this converges if $\sum _ {j=0}^{\infty}\left\vert\alpha _ {1}\right\vert^{j}\lt\infty$. The limit is provided by the following well-known result.

Thus the intercept in (14.26) converges to $\alpha _ {0} /\left(1-\alpha _ {1}\right)$. We deduce the following:

This suggests an alternative way of obtaining the representation (14.27). We can invert the operator $\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)$ to write $Y _ {t}$ as a function of lagged $e _ {t}$. That is, suppose that the inverse operator $\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}$ exists. Then we can use this operator on (14.28) to find

$$
    Y _ {t}=\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right) Y _ {t}=\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}\left(\alpha _ {0}+e _ {t}\right) . \qquad (14.29)
$$

What is the operator $\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}$ ? Recall from Theorem 14.20 that for $\vert x\vert\lt1$,

$$
    \sum _ {j=0}^{\infty} x^{j}=\frac{1}{1-x}=(1-x)^{-1} .
$$

Evaluate this expression at $x=\alpha _ {1} z$. We find

$$
    \left(1-\alpha _ {1} z\right)^{-1}=\sum _ {j=0}^{\infty} \alpha _ {1}^{j} z^{j} . \qquad (14.30)
$$

Setting $z=\mathrm{L}$ this is

$$
    \left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}=\sum _ {j=0}^{\infty} \alpha _ {1}^{j} \mathrm{\nobreakspace L}^{j} .
$$

Substituted into (14.29) we obtain

$$
    \begin{aligned}
    Y _ {t} & =\left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)^{-1}\left(\alpha _ {0}+e _ {t}\right) \cr
    & =\left(\sum _ {j=0}^{\infty} \alpha^{j} \mathrm{\nobreakspace L}^{j}\right)\left(\alpha _ {0}+e _ {t}\right) \cr
    & =\sum _ {j=0}^{\infty} \alpha _ {1}^{j} \mathrm{\nobreakspace L}^{j}\left(\alpha _ {0}+e _ {t}\right) \cr
    & =\sum _ {j=0}^{\infty} \alpha _ {1}^{j}\left(\alpha _ {0}+e _ {t-j}\right) \cr
    & =\frac{\alpha _ {0}}{1-\alpha _ {1}}+\sum _ {j=0}^{\infty} \alpha _ {1}^{j} e _ {t-j}
    \end{aligned}
$$

which is (14.27). This is valid for $\left\vert\alpha _ {1}\right\vert\lt1$.

**Note (printed slip).** In the backward-recursion derivation, 'Similarly we can lag (14.31) twice' misnumbers the AR(1) equation; read '(14.25)'.

**Note (printed slip).** In the lag-operator derivation following (14.30), the second line of the aligned display prints $\alpha^{j} \mathrm{L}^{j}$ without the subscript; read $\alpha _ {1}^{j} \mathrm{L}^{j}$.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.21): Assume $(e _ t) _ {t \in ℤ}$ is strictly stationary and ergodic with $𝔼\vert e _ t\vert \lt \infty$, and $\vert\alpha _ 1\vert \lt 1$ (Brockwell and Davis (1991, Theorem 3.1.1)). (1) *Existence, strict stationarity, and ergodicity*: Because $\vert\alpha _ 1\vert \lt 1$, the geometric weights $a _ k := \alpha _ 1^k$ satisfy $\sum _ {k=0}^\infty \vert a _ k\vert = \frac{1}{1 - \vert\alpha _ 1\vert} \lt \infty$. By `Theorem 14.6`, the series $U _ t := \sum _ {k=0}^\infty \alpha _ 1^k e _ {t-k}$ converges absolutely on a single shift-invariant full-measure event $\Omega^\ast = \bigcap _ {t \in ℤ}\lbrace\sum _ {k=0}^\infty \vert\alpha _ 1\vert^k \vert e _ {t-k}\vert \lt \infty\rbrace$ ($ℙ(\Omega^\ast) = 1$) and in $L^1(\Omega, ℱ, ℙ)$, and $(U _ t) _ {t \in ℤ}$ is strictly stationary and ergodic. Adding the constant $\mu := \frac{\alpha _ 0}{1 - \alpha _ 1}$ via the measurable bijection $u \mapsto \mu + u$ (`Theorem 14.5`) shows $Y _ t := \mu + U _ t$ is strictly stationary and ergodic. Moreover, on $\Omega^\ast$, $\alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t = \alpha _ 0 + \frac{\alpha _ 1\alpha _ 0}{1 - \alpha _ 1} + e _ t + \sum _ {k=0}^\infty \alpha _ 1^{k+1}e _ {t-1-k} = \frac{\alpha _ 0}{1 - \alpha _ 1} + \sum _ {j=0}^\infty \alpha _ 1^j e _ {t-j} = Y _ t$, confirming $Y _ t$ solves (14.25) $ℙ$-a.s. for all $t \in ℤ$. (2) *Uniqueness in the class of strictly stationary processes*: Suppose $(\widetilde{Y} _ t) _ {t \in ℤ}$ is ANY strictly stationary process solving $\widetilde{Y} _ t = \alpha _ 0 + \alpha _ 1 \widetilde{Y} _ {t-1} + e _ t$ $ℙ$-a.s. for all $t \in ℤ$ (even without assuming $𝔼\vert\widetilde{Y} _ t\vert \lt \infty$ or joint stationarity of $(\widetilde{Y} _ t, Y _ t){}$). Setting $D _ t := \widetilde{Y} _ t - Y _ t$, marginal stationarity $\widetilde{Y} _ {t-N-1} \stackrel{d}{=} \widetilde{Y} _ 0$ and $Y _ {t-N-1} \stackrel{d}{=} Y _ 0$ implies $\vert D _ {t-N-1}\vert \le \vert\widetilde{Y} _ {t-N-1}\vert + \vert Y _ {t-N-1}\vert = O _ p(1)$ as $N \to \infty$, while $D _ t = \alpha _ 1 D _ {t-1} = \cdots = \alpha _ 1^{N+1}D _ {t-N-1}$ $ℙ$-a.s. for every $N \ge 0$; since $\vert\alpha _ 1\vert^{N+1} \to 0$, $\alpha _ 1^{N+1}D _ {t-N-1} \xrightarrow{p} 0$, forcing $D _ t = 0$ $ℙ$-a.s. for each $t \in ℤ$ and hence $ℙ(\forall t \in ℤ,\thinspace \widetilde{Y} _ t = Y _ t) = 1$! At the unit-root boundary $\vert\alpha _ 1\vert = 1$ with i.i.d. non-degenerate $e _ t$ (or $\alpha _ 0 \ne 0$ when $\alpha _ 1 = 1$), NO strictly stationary solution exists at all: if $Y _ t = Y _ {t-1} + \alpha _ 0 + e _ t$ were strictly stationary, iterating $n$ times would give $Y _ n - Y _ 0 = n\alpha _ 0 + \sum _ {t=1}^n e _ t$, where the left-hand side is tight ($O _ p(1){}$) as $n \to \infty$ while $\vert 𝔼[e^{is(n\alpha _ 0 + \sum _ {t=1}^n e _ t)}]\vert = \vert\varphi _ e(s)\vert^n \to 0$ for small $s \ne 0$, contradicting tightness by Lévy's continuity theorem (for $\alpha _ 1 = -1$, apply the same argument to $W _ t := (-1)^t(Y _ t - \alpha _ 0/2)$, which satisfies $W _ t = W _ {t-1} + (-1)^t e _ t$ and $\vert W _ t\vert = \vert Y _ t - \alpha _ 0/2\vert$, so $W _ n - W _ 0 = \sum _ {t=1}^n (-1)^t e _ t$ has characteristic function of modulus $\vert\varphi _ e(s)\vert^n$)!

**Note.** Derived in Section 14.22 first by backward recursion prior to Theorem 14.20 and then alternatively by inverting the lag-operator polynomial (1 - alpha_1 L) in (14.28)-(14.30). Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 839-845; proof lines 805-825, 837-837, 905-941; manuscript p. 468.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Autoregression.lean#L103-L150)
