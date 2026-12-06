[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.2

**Depends on:** Assumption 16.1, Theorem 15.4

**Regime.** Unit root process $Y _ t$ whose first difference $\Delta Y _ t$ satisfies Assumption 16.1.

**Delivers.** Beveridge-Nelson polynomial factorization $\Theta(z) = \Theta(1) + (1 - z)\Theta^\ast(z)$ with $\sum _ {j=0}^\infty \Vert\Theta _ j^\ast\Vert \lt \infty$ and permanent-transitory decomposition $Y _ t = S _ t + U _ t + V _ 0$.

**Statement.**
**Theorem 16.2** Under Assumption 16.1 then (16.2)-(16.4) holds with $\sum _ {j=0}^{\infty}\left\Vert\Theta _ {j}^{\ast}\right\Vert\lt\infty$. The process $\Delta Y _ {t}$ satisfies

$$
    \Delta Y _ {t}=\xi _ {t}+U _ {t}-U _ {t-1}
$$

and

$$
    Y _ {t}=S _ {t}+U _ {t}+V _ {0}
$$

where $S _ {t}=\sum _ {i=1}^{t} \xi _ {t}$ is a random walk, $\xi _ {t}$ is white noise with variance $\Theta(1) \Sigma \Theta(1)^{\prime}$, $U _ {t}$ is strictly stationary, and $V _ {0}$ is an initial condition.

**Referenced equations:**

$$
    \sum _ {j=0}^{\infty}\left\Vert\sum _ {\ell=j+1}^{\infty} \Theta _ {\ell}\right\Vert\lt\infty . \qquad (16.1)
$$

**Proof.**
Consider the following factorization of the lag polynomial

$$
    \Theta(z)=\Theta(1)+(1-z) \Theta^{\ast}(z) \qquad (16.2)
$$

where $\Theta(1)=\sum _ {\ell=0}^{\infty} \Theta _ {\ell}$ and $\Theta^{\ast}(z)$ is the lag polynomial

$$
    \begin{aligned}
    \Theta^{\ast}(z) & =\sum _ {j=0}^{\infty} \Theta _ {j}^{\ast} z^{j}  \qquad (16.3)
    \end{aligned}
$$

$$
    \begin{aligned}
    \Theta _ {j}^{\ast} & =-\sum _ {\ell=j+1}^{\infty} \Theta _ {\ell} . \qquad (16.4)
    \end{aligned}
$$

At the end of this section we demonstrate (16.2)-(16.4). Assumption (16.1) is the same as $\sum _ {j=0}^{\infty}\left\Vert\Theta _ {j}^{\ast}\right\Vert\lt\infty$, which implies that $U _ {t}=\Theta^{\ast}(\mathrm{\nobreakspace L}) e _ {t}$ is convergent, strictly stationary, and ergodic (by Theorem 15.4).

The factorization (16.2) means that we can write

$$
    \Delta Y _ {t}=\xi _ {t}+U _ {t}-U _ {t-1} .
$$

where $\xi _ {t}=\Theta(1) e _ {t}$. This decomposes $\Delta Y _ {t}$ into the innovation $e _ {t}$ plus the first-difference of the stochastic process $U _ {t}$. Summing the differences we find

$$
    Y _ {t}=S _ {t}+U _ {t}+V _ {0}
$$

where $S _ {t}=\sum _ {i=1}^{t} \xi _ {t}$ and $V _ {0}=Y _ {0}-U _ {0}$. This decomposes the unit root process $Y _ {t}$ into the random walk $S _ {t}$, the stationary process $U _ {t}$, and an initial condition $V _ {0}$.

We close this section by verifying (16.2)-(16.4). Observe that the right-side of (16.2) is

$$
    \begin{aligned}
    \sum _ {j=0}^{\infty} \Theta _ {j}-\sum _ {j=0}^{\infty} \sum _ {\ell=j+1}^{\infty} \Theta _ {\ell} z^{j}(1-z) & =\sum _ {j=0}^{\infty} \Theta _ {j}-\sum _ {j=0}^{\infty} \sum _ {\ell=j+1}^{\infty} \Theta _ {\ell} z^{j}+\sum _ {j=0}^{\infty} \sum _ {\ell=j+1}^{\infty} \Theta _ {\ell} z^{j+1} \cr
    & =\Theta _ {0}-\sum _ {j=1}^{\infty} \sum _ {\ell=j+1}^{\infty} \Theta _ {\ell} z^{j}+\sum _ {j=1}^{\infty} \sum _ {\ell=j}^{\infty} \Theta _ {\ell} z^{j} \cr
    & =\Theta _ {0}+\sum _ {j=1}^{\infty} \Theta _ {j} z^{j}
    \end{aligned}
$$

which is $\Theta(z)$ as claimed.

**Note (printed slip).** Both the statement and the preceding derivation print $S _ t = \sum _ {i=1}^t \xi _ t$ with summand subscript $t$ instead of the summation index $i$; read $S _ t = \sum _ {i=1}^t \xi _ i$.

**Note (addendum).** Mathematical completion: Assume in addition to (16.1) that $\sum _ {\ell=0}^{\infty}\Theta _ {\ell}$ converges (which holds automatically under 1-summability $\sum _ {\ell=1}^{\infty}\ell\Vert\Theta _ {\ell}\Vert \lt \infty$, or follows from $\Theta _ {0} + \sum _ {\ell=1}^{\infty}\Theta _ {\ell} = \Theta _ {0} - \Theta _ {0}^{\ast}$ once the telescoping tail $\Theta _ {0}^{\ast} = -\sum _ {\ell=1}^{\infty}\Theta _ {\ell}$ converges!). To justify the formal lag-operator algebra (16.2)–(16.4) rigorously in $L^{2}(\Omega; ℝ^{m})$ (and $ℙ$-a.s.): because $\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert \lt \infty$ and $𝔼\Vert e _ {t}\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$, Minkowski's inequality gives $\sum _ {j=0}^{\infty}(𝔼\Vert\Theta _ {j}^{\ast}e _ {t-j}\Vert^{2})^{1/2} \le \mathop{\mathrm{tr}}\nolimits(\Sigma)^{1/2}\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert _ {\mathrm{op}} \lt \infty$ and $𝔼\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}e _ {t-j}\Vert \le (\mathop{\mathrm{tr}}\nolimits\Sigma)^{1/2}\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert _ {\mathrm{op}} \lt \infty$, so $U _ {t} := \sum _ {j=0}^{\infty}\Theta _ {j}^{\ast}e _ {t-j}$ converges both in $L^{2}$ and $ℙ$-a.s., and is strictly stationary with finite covariance (and ergodic when $(e _ {t})$ is ergodic, by `Theorem 15.4`). For any $N \ge 1$, the finite partial sum satisfies $\Theta(1)e _ {t} + \sum _ {j=0}^{N}\Theta _ {j}^{\ast}(e _ {t-j} - e _ {t-j-1}) = (\Theta(1) + \Theta _ {0}^{\ast})e _ {t} + \sum _ {j=1}^{N}(\Theta _ {j}^{\ast} - \Theta _ {j-1}^{\ast})e _ {t-j} - \Theta _ {N}^{\ast}e _ {t-N-1} = \sum _ {j=0}^{N}\Theta _ {j}e _ {t-j} - \Theta _ {N}^{\ast}e _ {t-N-1}$; since $\Vert\Theta _ {N}^{\ast}\Vert \to 0$ (from $\sum _ {j=0}^{\infty}\Vert\Theta _ {j}^{\ast}\Vert \lt \infty$) implies $𝔼\Vert\Theta _ {N}^{\ast}e _ {t-N-1}\Vert^{2} \le \Vert\Theta _ {N}^{\ast}\Vert _ {\mathrm{op}}^{2}\mathop{\mathrm{tr}}\nolimits(\Sigma) \to 0$ and $\sum _ {j=0}^{N}\Theta _ {j}e _ {t-j} \to \Delta Y _ {t}$ in $L^{2}$ by the Wold representation (`Theorem 15.2`), taking $L^{2}$ limits yields $\Delta Y _ {t} = \xi _ {t} + U _ {t} - U _ {t-1}$ a.s. with $\xi _ {t} = \Theta(1)e _ {t}$ and $S _ {t} = \sum _ {i=1}^{t}\xi _ {i}$ (Phillips and Solo (1992, Theorem 3.1)). Note that in the Beveridge–Nelson decomposition the permanent shock $\xi _ {t} = \Theta(1)e _ {t}$ and transitory component $U _ {t} = \Theta^{\ast}(\mathrm{L})e _ {t}$ are driven by the *same* innovation $e _ {t}$ (perfectly correlated when $m = 1$), whereas unobserved-components models with orthogonal trend/cycle shocks impose a different identification restriction (Morley, Nelson, and Zivot (2003)).

**Note.** Derived in the text immediately preceding the theorem box, with the polynomial factorization identity (16.2)-(16.4) verified algebraically at the close of Section 16.3. Beveridge and Nelson (1981) call the random walk $S _ t$ the permanent (trend) component of $Y _ t$ and the stationary linear process $U _ t = \Theta^\ast(\mathrm{L}) e _ t$ the transitory component. Section 16.3 Beveridge-Nelson Decomposition. Source passage: Ch_16/Ch_16.md, lines 144-156; proof lines 106-140, 164-174; manuscript p. 552.

**Note (references).** (1) Beveridge, Stephen, and Charles R. Nelson (1981): “A new approach to the decomposition of economic time series into permanent and transitory components with particular attention to measurement of the business cycle,” *Journal of Monetary Economics*, 7, 151-174. · [DOI 10.1016/0304-3932(81)90040-4](https://doi.org/10.1016/0304-3932%2881%2990040-4) (2) Morley, James C., Charles R. Nelson, and Eric Zivot (2003): “Why are the Beveridge-Nelson and unobserved-components decompositions of GDP so different?” *Review of Economics and Statistics*, 85, 235-243. · [DOI 10.1162/003465303765299765](https://doi.org/10.1162/003465303765299765) (3) Phillips, Peter C. B. and Victor Solo (1992): “Asymptotics for linear processes,” *The Annals of Statistics*, 20, 971-1001. · [DOI 10.1214/aos/1176348666](https://doi.org/10.1214/aos/1176348666)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/BeveridgeNelsonDecomposition.lean#L144-L182)
