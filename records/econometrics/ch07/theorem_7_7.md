[Econometrics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.7

**Depends on:** Assumption 7.2, Definition (7.9 scaled HC1 HC2 and HC3 estimators), Theorem 7.6, Theorem 7.17

**Regime.** i.i.d. observations, finite fourth moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.2.

**Delivers.** Consistency of both adjusted score covariance estimators and the HC1, HC2 and HC3 covariance estimators.

**Statement.**
**Theorem 7.7** Under Assumption 7.2, as $n \rightarrow \infty, \widetilde{\Omega} \underset{p}{\longrightarrow} \Omega, \bar{\Omega} \underset{p}{\longrightarrow} \Omega, \widehat{𝑽} _ {\beta}^{\mathrm{HC1}} \xrightarrow[p]{ }$ $𝑽 _ {\beta}, \widehat{𝑽} _ {\beta}^{\mathrm{HC} 2} \underset{p}{\longrightarrow} 𝑽 _ {\beta}$, and $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 3} \xrightarrow[p]{ } 𝑽 _ {\beta}$.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}=\widehat{𝑸} _ {X X}^{-1} \widehat{\Omega} \widehat{𝑸} _ {X X}^{-1} . \qquad (7.19)
$$

$$
    \Vert 𝑨+𝑩\Vert \leq\Vert 𝑨\Vert+\Vert 𝑩\Vert . \qquad (\text{B.16})
$$

**Proof.**
First, consider $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 1}$. Notice that $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 1}=n \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}=\frac{n}{n-k} \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}$ where $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}$ was defined in (7.19) and shown consistent for $𝑽 _ {\beta}$ in Theorem 7.6. If $k$ is fixed as $n \rightarrow \infty$, then $\frac{n}{n-k} \rightarrow 1$ and thus

$$
    \widehat{𝑽} _ {\beta}^{\mathrm{HC} 1}=(1+o(1)) \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0} \underset{p}{\longrightarrow} 𝑽 _ {\beta} .
$$

Thus $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 1}$ is consistent for $𝑽 _ {\beta}$.

To show that these estimators also consistent for $𝑽 _ {\beta}$ given $\widehat{\Omega} \xrightarrow[p]{} \Omega$ it is sufficient to show that the differences $\widetilde{\Omega}-\widehat{\Omega}$ and $\bar{\Omega}-\widehat{\Omega}$ converge in probability to zero as $n \rightarrow \infty$.

The trick is the fact that the leverage values are asymptotically negligible:

$$
    h _ {n}^{\ast}=\max _ {1 \leq i \leq n} h _ {i i}=o _ {p}(1) . \qquad (7.24)
$$

(See Theorem 7.17 in Section 7.21.) Then using the triangle inequality (B.16)

$$
    \begin{aligned}
    \Vert\bar{\Omega}-\widehat{\Omega}\Vert & \leq \frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i} X _ {i}^{\prime}\right\Vert \widehat{e} _ {i}^{2}\left\vert\left(1-h _ {i i}\right)^{-1}-1\right\vert \cr
    & \leq\left(\frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i}\right\Vert^{2} \widehat{e} _ {i}^{2}\right)\left\vert\left(1-h _ {n}^{\ast}\right)^{-1}-1\right\vert .
    \end{aligned}
$$

The sum in parenthesis can be shown to be $O _ {p}(1)$ under Assumption 7.2 by the same argument as in in the proof of Theorem 7.6. (In fact, it can be shown to converge in probability to $𝔼\left[\Vert X\Vert^{2} e^{2}\right]$.) The term in absolute values is $o _ {p}(1)$ by (7.24). Thus the product is $o _ {p}(1)$ which means that $\bar{\Omega}=\widehat{\Omega}+o _ {p}(1) \xrightarrow[p]{ } \Omega$.

Similarly,

$$
    \begin{aligned}
    \Vert\widetilde{\Omega}-\widehat{\Omega}\Vert & \leq \frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i} X _ {i}^{\prime}\right\Vert \hat{e} _ {i}^{2}\left\vert\left(1-h _ {i i}\right)^{-2}-1\right\vert \cr
    & \leq\left(\frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i}\right\Vert^{2} \widehat{e} _ {i}^{2}\right)\left\vert\left(1-h _ {n}^{\ast}\right)^{-2}-1\right\vert \cr
    & =o _ {p}(1) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Complete verification of each step: (1) *W.p.a. 1 leverage guard and monotonicity*: Under `Assumption 7.2` (in fact under `Assumption 7.1` alone, $r = 2$), `Theorem 7.1` and `Theorem 7.17` give $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) \to 1$ and $h _ {n}^{\ast} := \max _ {1 \le i \le n} h _ {ii} = o _ {p}(1)$ ($o _ {p}(n^{-1/2})$ at $r = 4$), so $A _ {n} := \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k,\thinspace h _ {n}^{\ast} \le 1/2\rbrace$ satisfies $ℙ(A _ {n}) \to 1$. On $A _ {n}$, every $h _ {ii} \in [0, h _ {n}^{\ast}] \subseteq [0, 1/2]$, and strict monotonicity of $u \mapsto (1 - u)^{-m} - 1$ ($m \in \lbrace1, 2\rbrace$) on $[0, 1/2]$ gives $0 \le (1 - h _ {ii})^{-m} - 1 \le (1 - h _ {n}^{\ast})^{-m} - 1$ without division by zero, while `Theorem 6.6` gives $(1 - h _ {n}^{\ast})^{-m} - 1 \xrightarrow{p} 0$. (2) *Proof of parenthetical limit*: By cyclic trace (`Theorem A.1`), $n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}\widehat{e} _ {i}^{2} = \mathop{\mathrm{tr}}\nolimits(\widehat{\Omega})$; since $\mathop{\mathrm{tr}}\nolimits$ is linear and continuous, `Theorem 7.6` and `Theorem 6.6` immediately yield $n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}\widehat{e} _ {i}^{2} = \mathop{\mathrm{tr}}\nolimits(\widehat{\Omega}) \xrightarrow{p} \mathop{\mathrm{tr}}\nolimits(\Omega) = 𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ (hence $O _ {p}(1){}$), proving $\bar{\Omega} - \widehat{\Omega} \xrightarrow{p} 0$ and $\widetilde{\Omega} - \widehat{\Omega} \xrightarrow{p} 0$, and sandwiching with $\widehat{𝑸} _ {XX}^{-1} \xrightarrow{p} 𝑸 _ {XX}^{-1}$ via `Theorem 6.6` yields consistency of $\widehat{𝑽} _ {\beta}^{\mathrm{HC2}}$ and $\widehat{𝑽} _ {\beta}^{\mathrm{HC3}}$ (remarkably, the minimal i.i.d. conditions $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, $𝔼[X e] = 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ already suffice for all of HC0–HC3). Asymptotic negligibility $h _ {n}^{\ast} = o _ {p}(1)$ and $k/n \to 0$ are essential: when $k _ {n}/n \to \gamma \in (0, 1)$, HC0–HC3 diverge to distinct limits and can be inconsistent (Cattaneo, Jansson, and Newey (2018)).

**Note.** Section 7.9 first handles the HC1 scale factor, then bounds the HC2 and HC3 adjustments by the largest leverage. The powers and accent conventions for the two adjusted score covariance estimates are printed immediately before (7.24). Section 7.9 Alternative Covariance Matrix Estimators. Source passage: Ch_07/Ch_07.md, lines 621-621; proof lines 571-577, 592-619; manuscript p. 174.

**Note (references).** (1) Cattaneo, Matias D., Michael Jansson, and Whitney K. Newey (2018): “Inference in linear regression models with many covariates and heteroscedasticity,” *Journal of the American Statistical Association*, 113, 1350-1361. · [DOI 10.1080/01621459.2017.1328360](https://doi.org/10.1080/01621459.2017.1328360)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L2229-L2481)
