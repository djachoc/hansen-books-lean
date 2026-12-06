[Econometrics: records](../README.md) / [`ch28`](../ch28.md) / part 4 of 7

### Definition (28.13 prediction risk optimal model and asymptotic optimality)

**Depends on:** Definition (28.6 Mallows criterion), Definition (28.6 prediction accuracy and adjusted Mallows criterion)

**Statement.**
Our analysis will be in the homoskedastic regression model conditioning on the regressor matrix $𝑿$. We write the regression model as

$$
    \begin{aligned}
    Y & =m+e \cr
    m & =\sum _ {j=1}^{\infty} X _ {j} \beta _ {j} \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2}
    \end{aligned}
$$

where $X=\left(X _ {1}, X _ {2}, \ldots\right)$. We can also write the regression equation in matrix notation as $𝒀=𝒎+𝒆$.

The $K^{t h}$ regression model uses the first $K$ regressors $X _ {K}=\left(X _ {1}, X _ {2}, \ldots, X _ {K}\right)$. The least squares estimates in matrix notation are

$$
    𝒀=𝑿 _ {K} \widehat{\beta} _ {K}+\widehat{𝒆} _ {K} .
$$

As in Section 28.6 define the fitted values $\widehat{𝒎}=𝑿 _ {K} \widehat{\beta} _ {K}$ and regression fit (sum of expected squared prediction errors) as

$$
    R _ {n}(K)=𝔼\left[(\widehat{𝒎}-𝒎)^{\prime}(\widehat{𝒎}-𝒎) \mid 𝑿\right] \qquad (28.17)
$$

though now we index $R$ by sample size $n$ and model $K$.

In any sample there is an optimal model $K$ which minimizes $R _ {n}(K)$ :

$$
    K _ {n}^{\mathrm{opt}}=\underset{K}{\mathop{\mathrm{argmin}}\nolimits} R _ {n}(K) .
$$

Model $K _ {n}^{\text {opt }}$ obtains the minimized value of $R _ {n}(K)$

$$
    R _ {n}^{\mathrm{opt}}=R _ {n}\left(K _ {n}^{\mathrm{opt}}\right)=\min _ {K} R _ {n}(K) .
$$

Now consider model selection using the Mallow's criterion for regression models

$$
    C _ {p}(K)=\widehat{𝒆} _ {K}^{\prime} \widehat{𝒆} _ {K}+2 \sigma^{2} K
$$

where we explicitly index by $K$, and for simplicity we assume the error variance $\sigma^{2}$ is known. (The results are unchanged if it is replaced by a consistent estimator.) Let the selected model be

$$
    \widehat{K} _ {n}=\underset{K}{\mathop{\mathrm{argmin}}\nolimits} C _ {p}(K) .
$$

Prediction accuracy using the Mallows-selected model is $R _ {n}\left(\widehat{K} _ {n}\right)$. We say that a selection procedure is **asymptotically optimal** if the prediction accuracy is asymptotically equivalent with the infeasible optimum. This can be written as

$$
    \frac{R _ {n}\left(\widehat{K} _ {n}\right)}{R _ {n}^{\text {opt }}} \xrightarrow[p]{ } 1 . \qquad (28.18)
$$

**Note (addendum).** Mathematical completion: Well-posedness at sample size $n$ requires: (1) $m(X) = \sum _ {j=1}^{\infty}X _ {j}\beta _ {j}$ converges in $L^{2}(P _ {X})$ ($𝔼[m(X)^{2}] \lt \infty$, so $𝒎^{\prime}𝒎 \lt \infty$ $ℙ$-a.s.); (2) $K$ ranges over a nonempty finite candidate set $𝒦 _ {n} = \lbrace1, \dots, \overline{K} _ {n}\rbrace$ with $1 \le \overline{K} _ {n} \le n$ and $ℙ[\mathop{\mathrm{rank}}\nolimits(𝑿 _ {\overline{K} _ {n}}) = \overline{K} _ {n}] = 1$ (OLS projection $𝑷 _ {K} = 𝑿 _ {K}(𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}𝑿 _ {K}^{\prime}$ of rank $K$ cannot be formed for $K \gt n$), ensuring both $K _ {n}^{\mathrm{opt}} \in \mathop{\mathrm{argmin}}\nolimits _ {K \in 𝒦 _ {n}}R _ {n}(K)$ and $\widehat{K} _ {n} \in \mathop{\mathrm{argmin}}\nolimits _ {K \in 𝒦 _ {n}}C _ {p}(K)$ exist and $R _ {n}^{\mathrm{opt}} \ge \sigma^{2} \gt 0$ when $\sigma^{2} \gt 0$; and (3) $R _ {n}(\widehat{K} _ {n})$ denotes the random variable obtained by evaluating the $\sigma(𝑿)$-measurable function $K \mapsto R _ {n}(K) = 𝔼[\Vert\widehat{𝒎} _ {K} - 𝒎\Vert^{2} \mid 𝑿]$ at $K = \widehat{K} _ {n}$ (not $𝔼[\Vert\widehat{𝒎} _ {\widehat{K} _ {n}} - 𝒎\Vert^{2} \mid 𝑿]$), while Li (1987, Theorem 2.1) also proves loss optimality $\Vert\widehat{𝒎} _ {\widehat{K} _ {n}} - 𝒎\Vert^{2} / \min _ {K \in 𝒦 _ {n}}\Vert\widehat{𝒎} _ {K} - 𝒎\Vert^{2} \xrightarrow{p} 1$.

**Note.** Sets up the infinite-order homoskedastic regression model, conditional prediction risk $R _ n(K)$ (28.17), infeasible optimal model $K _ n^{\mathrm{opt}}$ and optimal risk $R _ n^{\mathrm{opt}}$, Mallows-selected model $\widehat{K} _ n$, and asymptotic optimality $R _ n(\widehat{K} _ n)/R _ n^{\mathrm{opt}}\xrightarrow{p}1$ (28.18). Section 28.13 Asymptotic Selection Optimality. Source passage: Ch_28/Ch_28.md, lines 612-667; manuscript p. 885-886.

**Note (references).** (1) Li, Ker-Chau (1987): “Asymptotic optimality for $C _ p$, $C _ L$, cross-validation and generalized cross-validation: Discrete Index Set,” *Annals of Statistics*, 15, 958-975. · [DOI 10.1214/aos/1176350486](https://doi.org/10.1214/aos/1176350486)

---

### Assumption 28.1

**Depends on:** Definition (28.13 prediction risk optimal model and asymptotic optimality)

**Statement.**
**Assumption 28.1**

1. The observations $\left(Y _ {i}, X _ {𝒊}\right), i=1, \ldots, n$, are independent and identically distributed.
2. $𝔼[e \mid X]=0$.
3. $𝔼\left[e^{2} \mid X\right]=\sigma^{2}$.
4. $𝔼\left[\vert e\vert^{4 r} \mid X\right] \leq B\lt\infty$ for some $r\gt1$.
5. $R _ {n}^{\text {opt }} \rightarrow \infty$ as $n \rightarrow \infty$.
6. The estimated models are nested.

**Referenced equations:**

$$
    R _ {n}(K)=𝔼\left[(\widehat{𝒎}-𝒎)^{\prime}(\widehat{𝒎}-𝒎) \mid 𝑿\right] \qquad (28.17)
$$

**Note (addendum).** Mathematical completion: Under random i.i.d. regressors (part 1 of `Assumption 28.1`), $R _ {n}^{\mathrm{opt}} = \min _ {K \in 𝒦 _ {n}}(𝒎^{\prime}𝑴 _ {K}𝒎 + \sigma^{2}K)$ is a $\sigma(𝑿)$-measurable *random variable*, so part 5 must be read as $R _ {n}^{\mathrm{opt}} \xrightarrow{p} \infty$ (or $R _ {n}^{\mathrm{opt}} \to \infty$ $ℙ$-a.s.), alongside $\sigma^{2} \gt 0$, $𝔼[m(X _ {i})^{2}] \lt \infty$, and $ℙ[\mathop{\mathrm{rank}}\nolimits(𝑿 _ {\overline{K} _ {n}}) = \overline{K} _ {n}] = 1$ on $𝒦 _ {n} = \lbrace1, \dots, \overline{K} _ {n}\rbrace$ ($\overline{K} _ {n} \le n$). Note a minor slip in the text's commentary after `Assumption 28.1`: if $m _ {i} = \sum _ {j=1}^{K _ {0}}X _ {ji}\beta _ {j}$ holds for a finite $K _ {0}$, then for $K \ge K _ {0}$ we have $𝑴 _ {K}𝒎 = 0$ so $R _ {n}(K) = \sigma^{2}K$ (increasing linearly in $K$, not equal to $R _ {n}(K _ {0}) = \sigma^{2}K _ {0}$), and part 5 fails because $R _ {n}^{\mathrm{opt}} \le R _ {n}(K _ {0}) = \sigma^{2}K _ {0} \lt \infty$ remains bounded in $n$. For arbitrary non-nested model collections $ℳ _ {n}$, Li (1987, Theorem 2.1) replaces parts 5 and 6 with the single summability condition $\sum _ {m \in ℳ _ {n}}R _ {n}(m)^{-r} \xrightarrow{p} 0$ (which itself forces $\min _ {m \in ℳ _ {n}}R _ {n}(m) \xrightarrow{p} \infty$).

**Note.** Regularity conditions of Li (1987) for asymptotic optimality of Mallows model selection, including conditional homoskedasticity, bounded ${4}r$-th conditional error moments ($r\gt1$), diverging optimal risk $R _ n^{\mathrm{opt}}\to\infty$ (ruling out any finite-dimensional exact specification), and nested candidate models. Section 28.13 Asymptotic Selection Optimality. Source passage: Ch_28/Ch_28.md, lines 673-680; manuscript p. 886.

**Note (references).** (1) Li, Ker-Chau (1987): “Asymptotic optimality for $C _ p$, $C _ L$, cross-validation and generalized cross-validation: Discrete Index Set,” *Annals of Statistics*, 15, 958-975. · [DOI 10.1214/aos/1176350486](https://doi.org/10.1214/aos/1176350486)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/Criteria.lean#L46-L68)

---

### Theorem 28.9

**Depends on:** Definition (28.13 prediction risk optimal model and asymptotic optimality), Assumption 28.1, Result (Boole's Inequality (Union Bound) B.24), Result (Whittle's Inequalities B.48)

**Regime.** i.i.d. observations with conditionally homoskedastic errors, $𝔼[\vert e\vert^{4r}\mid X]\leq B\lt\infty$ ($r\gt1$), $R _ n^{\mathrm{opt}}\to\infty$, nested least squares models, and known $\sigma^2$; inherited: Assumption 28.1.

**Delivers.** Asymptotic prediction-risk optimality $R _ n(\widehat{K} _ n)/R _ n^{\mathrm{opt}}\xrightarrow{p}1$ of Mallows model selection.

**Statement.**
**Theorem 28.9** Assumption 28.1 implies (28.18). Thus Mallows selection is asymptotically equivalent to using the infeasible optimal model.

**Referenced equations:**

$$
    R _ {n}(K)=𝔼\left[(\widehat{𝒎}-𝒎)^{\prime}(\widehat{𝒎}-𝒎) \mid 𝑿\right] \qquad (28.17)
$$

$$
    \frac{R _ {n}\left(\widehat{K} _ {n}\right)}{R _ {n}^{\text {opt }}} \xrightarrow[p]{ } 1 . \qquad (28.18)
$$

$$
    ℙ[A \cup B] \leq ℙ[A]+ℙ[B] . \qquad (\text{B.24})
$$

$$
    𝔼\left\vert\sum _ {i=1}^{n} a _ {i} X _ {i}\right\vert^{r} \leq C _ {1 r}\left\vert\sum _ {i=1}^{n} \mkern0mu a _ {i}^{2}\right\vert^{r / 2} . \qquad (\text{B.48})
$$

$$
    𝔼\left\vert X^{\prime} 𝑨 X-𝔼\left[X^{\prime} 𝑨 X\right]\right\vert^{r} \leq C _ {2 r} \mathop{\mathrm{tr}}\nolimits\left(𝑨^{\prime} 𝑨\right)^{r / 2} . \qquad (\text{B.49})
$$

**Proof.**
First, we examine $R _ {n}(K)$. Write the predicted values in matrix notation as $\widehat{𝒎} _ {K}=$ $𝑿 _ {K} \widehat{\beta} _ {K}=𝑷 _ {K} 𝒀$ where $𝑷 _ {K}=𝑿 _ {K}\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1} 𝑿 _ {K}^{\prime}$. It is useful to observe that $𝒎-\widehat{𝒎} _ {K}=𝑴 _ {K} 𝒎-𝑷 _ {K} 𝒆$ where $𝑴 _ {K}=𝑰 _ {K}-𝑷 _ {K}$. We find that the prediction risk equals

$$
    \begin{aligned}
    R _ {n}(K) & =𝔼\left[\left(𝒎-\hat{𝒎} _ {K}\right)^{\prime}\left(𝒎-\hat{𝒎} _ {K}\right) \mid 𝑿\right] \cr
    & =𝔼\left[\left(𝑴 _ {K} 𝒎-𝑷 _ {K} 𝒆\right)^{\prime}\left(𝑴 _ {K} 𝒎-𝑷 _ {K} 𝒆\right) \mid 𝑿\right] \cr
    & =𝒎^{\prime} 𝑴 _ {K} 𝒎+𝔼\left[𝒆^{\prime} 𝑷 _ {K} 𝒆 \mid 𝑿\right] \cr
    & =𝒎^{\prime} 𝑴 _ {K} 𝒎+\sigma^{2} K .
    \end{aligned}
$$

The choice of regressors affects $R _ {n}(K)$ through the two terms in the final line. The first term $𝒎^{\prime} 𝑴 _ {K} 𝒎$ is the squared bias due to omitted variables. As $K$ increases this term decreases reflecting reduced omitted variables bias. The second term $\sigma^{2} K$ is estimation variance. It is increasing in the number of regressors. Increasing the number of regressors affects the quality of out-of-sample prediction by reducing the bias but increasing the variance.

We next examine the adjusted Mallows criterion. We find that

$$
    \begin{aligned}
    C _ {n}^{\ast}(K) & =\widehat{𝒆} _ {K}^{\prime} \widehat{𝒆} _ {K}+2 \sigma^{2} K-𝒆^{\prime} 𝒆 \cr
    & =(𝒎+𝒆)^{\prime} 𝑴 _ {K}(𝒎+𝒆)+2 \sigma^{2} K-𝒆^{\prime} 𝒆 \cr
    & =𝒎^{\prime} 𝑴 _ {K} 𝒎+2 𝒎^{\prime} 𝑴 _ {K} 𝒆-𝒆^{\prime} 𝑷 _ {K} 𝒆+2 \sigma^{2} K .
    \end{aligned}
$$

The next step is to show that

$$
    \sup _ {K}\left\vert\frac{C _ {n}^{\ast}(K)-R _ {n}(K)}{R _ {n}(K)}\right\vert \underset{p}{\rightarrow} 0 \qquad (28.36)
$$

as $n \rightarrow \infty$. To establish (28.36), observe that

$$
    C _ {n}^{\ast}(K)-R _ {n}(K)=2 𝒎^{\prime} 𝑴 _ {K} 𝒆-𝒆^{\prime} 𝑷 _ {K} 𝒆+\sigma^{2} K .
$$

Pick ${\epsilon\gt0}$ and some sequence $B _ {n} \rightarrow \infty$ such that $B _ {n} /\left(R _ {n}^{\text {opt }}\right)^{r} \rightarrow 0$. (This is feasible by Assumption 28.1.5.) By Boole's inequality (B.24), Whittle's inequality (B.48), the facts that $𝒎^{\prime} 𝑴 _ {K} 𝒎 \leq R _ {n}(K)$ and $R _ {n}(K) \geq \sigma^{2} K$, $B _ {n} /\left(R _ {n}^{\text {opt }}\right)^{r} \rightarrow 0$, and $\sum _ {K=1}^{\infty} K^{-r}\lt\infty$

$$
    \begin{aligned}
    ℙ\left[\left.\sup _ {K}\left\vert\frac{𝒎^{\prime} 𝑴 _ {K} 𝒆}{R _ {n}(K)}\right\vert\gt\epsilon \right\rvert\thinspace 𝑿\right] & \leq \sum _ {K=1}^{\infty} ℙ\left[\left.\left\vert\frac{𝒎^{\prime} 𝑴 _ {K} 𝒆}{R _ {n}(K)}\right\vert\gt\epsilon \right\rvert\thinspace 𝑿\right] \cr
    & \leq \frac{C _ {1 r}}{\epsilon^{2 r}} \sum _ {K=1}^{\infty} \frac{\left\vert 𝒎^{\prime} 𝑴 _ {K} 𝒎\right\vert^{r}}{R _ {n}(K)^{2 r}} \cr
    & \leq \frac{C _ {1 r}}{\epsilon^{2 r}} \sum _ {K=1}^{\infty} \frac{1}{R _ {n}(K)^{r}} \cr
    & =\frac{C _ {1 r}}{\epsilon^{2 r}} \sum _ {K=1}^{B _ {n}} \frac{1}{R _ {n}(K)^{r}}+\frac{C _ {1 r}}{\epsilon^{2 r}} \sum _ {K=B _ {n}+1}^{\infty} \frac{1}{R _ {n}(K)^{r}} \cr
    & \leq \frac{C _ {1 r}}{\epsilon^{2 r}} \frac{B _ {n}}{\left(R _ {n}^{\mathrm{opt}}\right)^{r}}+\frac{C _ {1 r}}{\epsilon^{2 r} \sigma^{2 r}} \sum _ {K=B _ {n}+1}^{\infty} \frac{1}{K^{r}} \cr
    & \rightarrow 0 .
    \end{aligned}
$$

By a similar argument but using Whittle's inequality (B.49), $\mathop{\mathrm{tr}}\nolimits\left(𝑷 _ {K} 𝑷 _ {K}\right)=\mathop{\mathrm{tr}}\nolimits\left(𝑷 _ {K}\right)=K$, and $K \leq \sigma^{-2} R _ {n}(K)$

$$
    \begin{aligned}
    ℙ\left[\left.\sup _ {K}\left\vert\frac{𝒆^{\prime} 𝑷 _ {K} 𝒆-\sigma^{2} K}{R _ {n}(K)}\right\vert\gt\epsilon \right\rvert\thinspace 𝑿\right] & \leq \sum _ {K=1}^{\infty} ℙ\left[\left.\left\vert\frac{𝒆^{\prime} 𝑷 _ {K} 𝒆-𝔼\left(𝒆^{\prime} 𝑷 _ {K} 𝒆\right)}{R _ {n}(K)}\right\vert\gt\epsilon \right\rvert\thinspace 𝑿\right] \cr
    & \leq \frac{C _ {2 r}}{\epsilon^{2 r}} \sum _ {K=1}^{\infty} \frac{\mathop{\mathrm{tr}}\nolimits\left(𝑷 _ {K} 𝑷 _ {K}\right)^{r}}{R _ {n}(K)^{2 r}} \cr
    & =\frac{C _ {2 r}}{\epsilon^{2 r}} \sum _ {K=1}^{\infty} \frac{K^{r}}{R _ {n}(K)^{2 r}} \cr
    & \leq \frac{C _ {1 r}}{\epsilon^{2 r} \sigma^{2 r}} \sum _ {K=1}^{\infty} \frac{1}{R _ {n}(K)^{r}} \cr
    & \rightarrow 0 .
    \end{aligned}
$$

Together these imply (28.36).

Finally we show that (28.36) implies (28.18). The argument is similar to the standard consistency proof for nonlinear estimators. (28.36) states that $C _ {n}^{\ast}(K)$ converges uniformly in probability to $R _ {n}(K)$. This implies that the minimizer of $C _ {n}^{\ast}(K)$ converges in probability to that of $R _ {n}(K)$. Formally, because $K _ {n}^{\text {opt }}$ minimizes $R _ {n}(K)$

$$
    \begin{aligned}
    0 & \leq \frac{R _ {n}\left(\widehat{K} _ {n}\right)-R _ {n}\left(K _ {n}^{\mathrm{opt}}\right)}{R _ {n}\left(\widehat{K} _ {n}\right)} \cr
    & =\frac{C _ {n}^{\ast}\left(\widehat{K} _ {n}\right)-R _ {n}\left(K _ {n}^{\mathrm{opt}}\right)}{R _ {n}\left(\widehat{K} _ {n}\right)}-\frac{C _ {n}^{\ast}\left(\widehat{K} _ {n}\right)-R _ {n}\left(\widehat{K} _ {n}\right)}{-R _ {n}\left(\widehat{K} _ {n}\right)} \cr
    & \leq \frac{C _ {n}^{\ast}\left(\widehat{K} _ {n}\right)-R _ {n}\left(K _ {n}^{\mathrm{opt}}\right)}{R _ {n}\left(\widehat{K} _ {n}\right)}+o _ {p}(1) \cr
    & \leq \frac{C _ {n}^{\ast}\left(K _ {n}^{\mathrm{opt}}\right)-R _ {n}\left(K _ {n}^{\mathrm{opt}}\right)}{R _ {n}\left(K _ {n}^{\mathrm{opt}}\right)}+o _ {p}(1) \cr
    & \leq o _ {p}(1) .
    \end{aligned}
$$

The second inequality is (28.36). The following uses the facts that $\widehat{K} _ {n}$ minimizes $C _ {n}^{\ast}(K)$ and $K _ {n}^{\text {opt }}$ minimizes $R _ {n}(K)$. The final is (28.36). This is (28.18).

**Note (printed slip).** In the proof, the residual-maker matrix is written $𝑴 _ K=𝑰 _ K-𝑷 _ K$ instead of $𝑴 _ K=𝑰 _ n-𝑷 _ K$, and the second line of the final inequality chain prints $-\frac{C _ n^\ast(\widehat{K} _ n)-R _ n(\widehat{K} _ n)}{-R _ n(\widehat{K} _ n)}$ with an extraneous minus sign in the denominator (read $+R _ n(\widehat{K} _ n)$ in the denominator).

**Note (addendum).** Mathematical completion (complete audit and repair of the proof of Li (1987, Theorem 2.1)): Five mathematical points make the printed proof completely rigorous under `Assumption 28.1` with $\sigma^{2} \gt 0$ and candidate set $𝒦 _ {n} = \lbrace1, \dots, \overline{K} _ {n}\rbrace$ ($\overline{K} _ {n} \le n$, $ℙ[\mathop{\mathrm{rank}}\nolimits(𝑿 _ {\overline{K} _ {n}}) = \overline{K} _ {n}] = 1$): (1) *Finite candidate sums*: Replace $\sup _ {K}$ and $\sum _ {K=1}^{\infty}$ by $\max _ {K \in 𝒦 _ {n}}$ and $\sum _ {K \in 𝒦 _ {n}}$ (since $𝑷 _ {K}$ requires $K \le n$). (2) *Exact Whittle moment orders*: Conditional on $𝑿$, $e _ {1}, \dots, e _ {n}$ are independent with $𝔼[e _ {i} \mid 𝑿] = 0$ and $𝔼[\vert e _ {i}\vert^{4r} \mid 𝑿] \le B$ ($r \gt 1$, so $2r \gt 2$). Applying conditional Markov's inequality at exponent ${2}r$ and `Result (Whittle's Inequalities B.48)` at order ${2}r$ (using $𝔼[\vert e _ {i}\vert^{2r} \mid 𝑿] \le B^{1/2}$ by `Result (Lyapunov's Inequality B.35)` and $\Vert 𝑴 _ {K}𝒎\Vert^{2} = 𝒎^{\prime}𝑴 _ {K}𝒎$) gives constant $C _ {1,2r}$ (printed as $C _ {1r}$); similarly, applying (B.49) in `Result (Whittle's Inequalities B.48)` at order ${2}r$ to $𝒆^{\prime}𝑷 _ {K}𝒆 - \sigma^{2}K$ uses the full ${4}r$-th moment $𝔼[\vert e _ {i}\vert^{4r} \mid 𝑿] \le B$ and gives constant $C _ {2,2r}$ (printed as $C _ {2r}$ and then $C _ {1r}$). (3) *Tail sum for random* $R _ {n}^{\mathrm{opt}}$ *and unconditioning*: For any fixed integer $B _ {0} \ge 1$, $R _ {n}(K) \ge \max(R _ {n}^{\mathrm{opt}}, \sigma^{2}K)$ yields $\sum _ {K \in 𝒦 _ {n}}R _ {n}(K)^{-r} \le B _ {0}(R _ {n}^{\mathrm{opt}})^{-r} + \sigma^{-2r}\sum _ {K=B _ {0}+1}^{\infty}K^{-r}$; since $R _ {n}^{\mathrm{opt}} \xrightarrow{p} \infty$ and $\sum _ {K=1}^{\infty}K^{-r} \lt \infty$ ($r \gt 1$), letting $n \to \infty$ then $B _ {0} \to \infty$ gives $\sum _ {K \in 𝒦 _ {n}}R _ {n}(K)^{-r} \xrightarrow{p} 0$, and because conditional probabilities lie in $[0, 1]$, $ℙ[A _ {n} \mid 𝑿] \xrightarrow{p} 0$ implies $ℙ[A _ {n}] = 𝔼[ℙ[A _ {n} \mid 𝑿]] \to 0$ by the Bounded Convergence Theorem, establishing (28.36). (4) *Repairing the invalid inequality in the final display*: The step $\frac{C _ {n}^{\ast}(\widehat{K} _ {n}) - R _ {n}(K _ {n}^{\mathrm{opt}})}{R _ {n}(\widehat{K} _ {n})} \le \frac{C _ {n}^{\ast}(K _ {n}^{\mathrm{opt}}) - R _ {n}(K _ {n}^{\mathrm{opt}})}{R _ {n}(K _ {n}^{\mathrm{opt}})}$ *fails* whenever $C _ {n}^{\ast}(K _ {n}^{\mathrm{opt}}) - R _ {n}(K _ {n}^{\mathrm{opt}}) \lt 0$ and $R _ {n}(\widehat{K} _ {n}) \gt R _ {n}(K _ {n}^{\mathrm{opt}})$ (dividing a negative numerator by the smaller positive denominator $R _ {n}(K _ {n}^{\mathrm{opt}})$ makes the fraction strictly more negative!). Instead, take absolute values before reducing the denominator: $\frac{C _ {n}^{\ast}(\widehat{K} _ {n}) - R _ {n}(K _ {n}^{\mathrm{opt}})}{R _ {n}(\widehat{K} _ {n})} \le \frac{C _ {n}^{\ast}(K _ {n}^{\mathrm{opt}}) - R _ {n}(K _ {n}^{\mathrm{opt}})}{R _ {n}(\widehat{K} _ {n})} \le \frac{\vert C _ {n}^{\ast}(K _ {n}^{\mathrm{opt}}) - R _ {n}(K _ {n}^{\mathrm{opt}})\vert}{R _ {n}(K _ {n}^{\mathrm{opt}})} \le \max _ {K \in 𝒦 _ {n}}\frac{\vert C _ {n}^{\ast}(K) - R _ {n}(K)\vert}{R _ {n}(K)} = o _ {p}(1)$, so $1 - R _ {n}^{\mathrm{opt}}/R _ {n}(\widehat{K} _ {n}) \xrightarrow{p} 0$ and `Theorem 6.6` gives $R _ {n}(\widehat{K} _ {n})/R _ {n}^{\mathrm{opt}} \xrightarrow{p} 1$. (5) *Loss optimality and estimated* $\sigma^{2}$: Since $𝑴 _ {K}𝑷 _ {K} = 0$, $L _ {n}(K) := \Vert\widehat{𝒎} _ {K} - 𝒎\Vert^{2} = 𝒎^{\prime}𝑴 _ {K}𝒎 + 𝒆^{\prime}𝑷 _ {K}𝒆$ satisfies $L _ {n}(K) - R _ {n}(K) = 𝒆^{\prime}𝑷 _ {K}𝒆 - \sigma^{2}K$, so the second Whittle bound also yields $\max _ {K \in 𝒦 _ {n}}\vert L _ {n}(K)/R _ {n}(K) - 1\vert \xrightarrow{p} 0$ and $L _ {n}(\widehat{K} _ {n})/\min _ {K \in 𝒦 _ {n}}L _ {n}(K) \xrightarrow{p} 1$ (Li (1987, Theorem 2.1)); replacing $\sigma^{2}$ by any $\widetilde{\sigma}^{2} \xrightarrow{p} \sigma^{2}$ adds $2(\widetilde{\sigma}^{2} - \sigma^{2})K/R _ {n}(K) = o _ {p}(1)$ uniformly since $K/R _ {n}(K) \le \sigma^{-2}$.

**Note.** Section 28.13 Asymptotic Selection Optimality. Source passage: Ch_28/Ch_28.md, lines 685-685; proof lines 1756-1830; manuscript p. 887.

**Note (references).** (1) Li, Ker-Chau (1987): “Asymptotic optimality for $C _ p$, $C _ L$, cross-validation and generalized cross-validation: Discrete Index Set,” *Annals of Statistics*, 15, 958-975. · [DOI 10.1214/aos/1176350486](https://doi.org/10.1214/aos/1176350486)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/MallowsSelection.lean#L513-L546). Proved: the result, given a conditional law of the error vector with independence and moment bounds. Not proved: that the book's assumption on the errors given the regressors supplies this law. Also: [`theorem_28_9`](../../../lean/Hansen_METRICS/Ch28/MallowsSelection.lean#L459-L509)

---

### Definition (28.14 Focused Information Criterion)

**Depends on:** none

**Statement.**
Claeskens and Hjort (2003) introduced the **Focused Information Criterion (FIC)** as an estimator of the MSE of a scalar parameter. The criterion is appropriate in correctly-specified likelihood models when one of the estimated models nests the other models. Let $f(y, \theta)$ be a parametric model density with a $K \times 1$ parameter $\theta$.

The class of models (sub-models) allowed are those defined by a set of differentiable restrictions $r(\theta)=0$. Let $\widetilde{\theta}$ be the restricted MLE which maximizes the likelihood subject to $r(\theta)=0$.

A key feature of the FIC is that it focuses on a real-valued parameter $\mu=g(\theta)$ where $g$ is some differentiable function. Claeskens and Hjort call $\mu$ the **target parameter**. The choice of $\mu$ is made by the researcher and is a critical choice. In most applications $\mu$ is the key coefficient in the application (for example, the returns to schooling in a wage regression). The unrestricted MLE for $\mu$ is $\widehat{\mu}=g(\widehat{\theta})$, the restricted MLE is $\widetilde{\mu}=g(\widetilde{\theta})$.

Estimation accuracy is measured by the MSE of the estimator of the target parameter, which is the squared bias plus the variance:

$$
    \mathop{\mathrm{mse}}\nolimits[\widetilde{\mu}]=𝔼\left[(\widetilde{\mu}-\mu)^{2}\right]=(𝔼[\widetilde{\mu}]-\mu)^{2}+\mathop{\mathrm{var}}\nolimits[\widetilde{\mu}] .
$$

It turns out to be convenient to normalize the MSE by that of the unrestricted estimator. We define this as the **Focus**

$$
    \mathrm{F}=\mathop{\mathrm{mse}}\nolimits[\tilde{\mu}]-\mathop{\mathrm{mse}}\nolimits[\widehat{\mu}] .
$$

The Claeskens-Hjort FIC is an estimator of F. Specifically,

$$
    \mathrm{FIC}=(\widetilde{\mu}-\widehat{\mu})^{2}-2 \widehat{𝑮}^{\prime} \widehat{𝑽} _ {\widehat{\theta}} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\theta}} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\theta}} \widehat{𝑮}
$$

where $\widehat{𝑽} _ {\widehat{\theta}}, \widehat{𝑮}$ and $\widehat{𝑹}$ are estimators of $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}], 𝑮=\frac{\partial}{\partial \theta^{\prime}} g(\theta)$ and $𝑹=\frac{\partial}{\partial \theta^{\prime}} r(\theta)$.

In a least squares regression $𝒀=𝑿 \beta+𝒆$ with a linear restriction $𝑹^{\prime} \beta=0$ and linear parameter of interest $\mu=𝑮^{\prime} \beta$ the FIC equals

$$
    \begin{aligned}
    \mathrm{FIC} & =\left(𝑮^{\prime} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} \widehat{\beta}\right)^{2} \cr
    & -2 \widehat{\sigma}^{2} 𝑮^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left(𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right)^{-1} 𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑮 .
    \end{aligned}
$$

Computationally it may be convenient to implement the FIC using an alternative formulation. Define the adjusted focus

$$
    \mathrm{F}^{\ast}=n(\mathrm{\nobreakspace F}+2 \mathop{\mathrm{mse}}\nolimits[\widehat{\mu}])=n(\mathop{\mathrm{mse}}\nolimits[\widetilde{\mu}]+\mathop{\mathrm{mse}}\nolimits[\widehat{\mu}]) .
$$

This adds the same quantity to all models and therefore does not alter the minimizing model. Multiplication by $n$ puts the FIC in units which are easier for reporting. The estimate of the adjusted focus is an adjusted FIC and can be written as

$$
    \begin{aligned}
    \mathrm{FIC}^{\ast} & =n(\widetilde{\mu}-\widehat{\mu})^{2}+2 n \widehat{𝑽} _ {\widetilde{\mu}}  \qquad (28.19)
    \end{aligned}
$$

$$
    \begin{aligned}
    & =n(\widetilde{\mu}-\widehat{\mu})^{2}+2 n s(\widetilde{\mu})^{2} \qquad (28.20)
    \end{aligned}
$$

where

$$
    \widehat{𝑽} _ {\widetilde{\mu}}=\widehat{𝑮}^{\prime}\left(𝑰 _ {k}-\widehat{𝑽} _ {\widehat{\theta}} \widehat{𝑹}\left(\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\theta}} \widehat{𝑹}\right)^{-1} \widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\theta}}\right) \widehat{𝑮}
$$

is an estimator of $\mathop{\mathrm{var}}\nolimits[\widetilde{\mu}]$ and $s(\widetilde{\mu})=\widehat{𝑽} _ {\widetilde{\mu}}^{1 / 2}$ is a standard error for $\widetilde{\mu}$.

This means that $\mathrm{FIC}^{\ast}$ can be easily calculated using conventional software without additional programming. The estimator $\widehat{\mu}$ can be calculated from the full model (the long regression) and the estimator $\widetilde{\mu}$ and its standard error $s(\widetilde{\mu})$ from the restricted model (the short regression). The formula (28.20) can then be applied to obtain $\mathrm{FIC}^{\ast}$.

The formula (28.19) also provides an intuitive understanding of the FIC. When we minimize $\mathrm{FIC}^{\ast}$ we are minimizing the variance of the estimator of the target parameter $\left(\widehat{𝑽} _ {\widetilde{\mu}}\right)$ while not altering the estimate $\widetilde{\mu}$ too much from the unrestricted estimate $\widehat{\mu}$.

When selecting from amongst just two models, the FIC selects the restricted model if $(\widetilde{\mu}-\widehat{\mu})^{2}+2 \widehat{𝑽} _ {\widetilde{\mu}}\lt$ 0 which is the same as $(\widetilde{\mu}-\widehat{\mu})^{2} / \widehat{𝑽} _ {\widetilde{\mu}}\lt2$. The statistic to the left of the inequality is the squared t-statistic in the restricted model for testing the hypothesis that $\mu$ equals the unrestricted estimator $\widehat{\mu}$ but ignoring the estimation error in the latter. Thus a simple implementation (when just comparing two models) is to estimate the long and short regressions, take the difference in the two estimates of the coefficient of interest, and compute a t-ratio using the standard error from the short (restricted) regression. If this t-ratio exceeds 1.4 the FIC selects the long regression estimate. If the t-ratio is smaller than 1.4 the FIC selects the short regression estimate.

**Note (printed slip).** In the least squares regression display for $\mathrm{FIC}$, the squared-bias term prints $(𝑮'𝑹(𝑹'(𝑿'𝑿)^{-1}𝑹)^{-1}𝑹'(𝑿'𝑿)^{-1}\widehat{\beta})^2$, which misplaces $(𝑿'𝑿)^{-1}$ after $𝑹'$ rather than after $𝑮'$; read $(𝑮'(𝑿'𝑿)^{-1}𝑹(𝑹'(𝑿'𝑿)^{-1}𝑹)^{-1}𝑹'\widehat{\beta})^2$.

**Note (printed slip).** In the display defining $\widehat{𝑽} _ {\widetilde{\mu}}$ after (28.20), the leading term inside the parentheses prints $𝑰 _ k$ instead of the unrestricted covariance matrix $\widehat{𝑽} _ {\widehat{\theta}}$; read $\widehat{𝑽} _ {\widetilde{\mu}}=\widehat{𝑮}'( \widehat{𝑽} _ {\widehat{\theta}}-\widehat{𝑽} _ {\widehat{\theta}}\widehat{𝑹}(\widehat{𝑹}'\widehat{𝑽} _ {\widehat{\theta}}\widehat{𝑹})^{-1}\widehat{𝑹}'\widehat{𝑽} _ {\widehat{\theta}})\widehat{𝑮}$.

**Note (addendum).** In the two-model comparison paragraph, the text states that FIC selects the restricted model if $(\widetilde{\mu}-\widehat{\mu})^2+2\widehat{𝑽} _ {\widetilde{\mu}}\lt0$, 'which is the same as $(\widetilde{\mu}-\widehat{\mu})^2/\widehat{𝑽} _ {\widetilde{\mu}}\lt2$', and instructs dividing $\widetilde{\mu}-\widehat{\mu}$ by the short-regression standard error. Because squares and variances are non-negative, $(\widetilde{\mu}-\widehat{\mu})^2+2\widehat{𝑽} _ {\widetilde{\mu}}\lt0$ cannot hold; comparing $\mathrm{FIC}^\ast$ of the restricted model against $\mathrm{FIC}^\ast=2n\widehat{𝑽} _ {\widehat{\mu}}$ of the unrestricted model (equivalently $\mathrm{FIC}\lt0$) yields $(\widetilde{\mu}-\widehat{\mu})^2+2\widehat{𝑽} _ {\widetilde{\mu}}\lt2\widehat{𝑽} _ {\widehat{\mu}}$, i.e. $(\widetilde{\mu}-\widehat{\mu})^2/(\widehat{𝑽} _ {\widehat{\mu}}-\widehat{𝑽} _ {\widetilde{\mu}})\lt2$, so the denominator uses $(\widehat{𝑽} _ {\widehat{\mu}}-\widehat{𝑽} _ {\widetilde{\mu}})^{1/2}$ rather than $s(\widetilde{\mu})=\widehat{𝑽} _ {\widetilde{\mu}}^{1/2}$.

**Note (addendum).** Mathematical completion: Complementing the printed-slip notes and addenda, algebraic well-posedness of $\mathrm{FIC}$ and $\mathrm{FIC}^{\ast}$ requires $g : \Theta \to ℝ$ and $r : \Theta \to ℝ^{q}$ ($1 \le q \le K$) to be $C^{1}$ near $\theta$, with conformable column-oriented derivatives $𝑮 = \frac{\partial}{\partial\theta}g(\theta) \in ℝ^{K \times 1}$ and $𝑹 = \frac{\partial}{\partial\theta}r(\theta)^{\prime} \in ℝ^{K \times q}$ (the prose prints $\frac{\partial}{\partial\theta^{\prime}}g(\theta)$ and $\frac{\partial}{\partial\theta^{\prime}}r(\theta)$, which would be $1 \times K$ and $q \times K$, incompatible with $\widehat{𝑮}^{\prime}\widehat{𝑽} _ {\widehat{\theta}}\widehat{𝑹}$), together with $\widehat{𝑽} _ {\widehat{\theta}} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{𝑹}) = q$ so $\widehat{𝑹}^{\prime}\widehat{𝑽} _ {\widehat{\theta}}\widehat{𝑹} \gt 0$ is invertible (and $\mathop{\mathrm{rank}}\nolimits(𝑿) = K, \mathop{\mathrm{rank}}\nolimits(𝑹) = q$ in the OLS display). Adding $2\widehat{𝑽} _ {\widehat{\mu}} = 2\widehat{𝑮}^{\prime}\widehat{𝑽} _ {\widehat{\theta}}\widehat{𝑮}$ to $\mathrm{FIC}$ and multiplying by $n$ yields (28.19) once $𝑰 _ {k}$ is corrected to $\widehat{𝑽} _ {\widehat{\theta}}$ in $\widehat{𝑽} _ {\widetilde{\mu}}$.

**Note.** Defines the target parameter $\mu=g(\theta)$, Focus $\mathrm{F}=\mathop{\mathrm{mse}}\nolimits[\widetilde{\mu}]-\mathop{\mathrm{mse}}\nolimits[\widehat{\mu}]$, Claeskens-Hjort Focused Information Criterion (FIC), and rescaled criterion $\mathrm{FIC}^\ast$ in (28.19)-(28.20). Section 28.14 Focused Information Criterion. Source passage: Ch_28/Ch_28.md, lines 695-728, 734-766; manuscript p. 887-888.

**Note (references).** (1) Claeskens, Gerda and Nils Lid Hjort (2003): “The focused information criterion,” *Journal of the American Statistical Association*, 98, 900-945. · [DOI 10.1198/016214503000000819](https://doi.org/10.1198/016214503000000819)

---

[Previous part](part_03.md) · [Next part](part_05.md)
