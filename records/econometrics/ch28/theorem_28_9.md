[Econometrics: records](../README.md) / [`ch28`](README.md)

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
