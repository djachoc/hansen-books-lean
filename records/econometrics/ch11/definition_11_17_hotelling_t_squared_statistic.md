[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.17 Hotelling T-squared statistic)

**Depends on:** Definition (11.17 bias-corrected sample covariance matrix)

**Statement.**
To test hypotheses about $\mu$ a classical statistic is known as **Hotelling's** $T^{2}$ :

$$
    T^{2}=n(\bar{Y}-\mu)^{\prime} \widehat{\Sigma}^{-1}(\bar{Y}-\mu) .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $T^{2}$ requires $n \gt m$ (i.e. $n \ge m + 1$) and nonsingular $\widehat{\Sigma}$ (which holds with probability ${1}$ when $(Y _ {1}, \dots, Y _ {n})$ has a joint Lebesgue density on $ℝ^{n m}$ and $n \gt m$, whereas for $n \le m$, $\mathop{\mathrm{rank}}\nolimits(\widehat{\Sigma}) \le n - 1 \lt m$ forces $\det\widehat{\Sigma} = 0$ identically). At $m = 1$, $T^{2} = n(\bar{Y} - \mu)^{2}/\widehat{\sigma}^{2} = t^{2}$ reduces to the square of Student's one-sample $t$-statistic, and for general $m \ge 1$, $T^{2}$ is strictly invariant under nonsingular affine transformations $Y _ {i} \mapsto 𝑨Y _ {i} + b$, $\mu \mapsto 𝑨\mu + b$ ($\det 𝑨 \ne 0$).

**Note.** Section 11.17 Multivariate Normal. Source passage: Ch_11/Ch_11.md, lines 1134-1138; manuscript p. 329.
