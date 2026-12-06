[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.7 ergodicity)

**Depends on:** none

**Statement.**
A time series $Y _ {t}$ is **ergodic** if all invariant events are trivial, meaning that any event which is unaffected by time-shifts has probability either zero or one. This definition is rather abstract and difficult to grasp but fortunately it is not needed by most economists.

**Note (addendum).** Mathematical completion: Equation (14.5), $\lim _ {n \to \infty} \frac{1}{n}\sum _ {k=1}^n \vert\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-k})\vert = 0$, requires finite second moments $𝔼[Y _ t^2] \lt \infty$ (`Definition 14.1`) to be well-posed and is properly termed *Cesàro autocovariance decay* (a sufficient condition for *mean-square ergodicity* $\mathop{\mathrm{var}}\nolimits[\bar{Y} _ n] \to 0$, as proved in `Result (14.8 variance of sample mean under stationarity)`), whereas true measure-theoretic *ergodicity* (`Definition (14.7 time-shift invariant and trivial events)`) requires NO second moments and instead demands that every shift-invariant event in $\sigma(Y _ t : t \in ℤ)$ have probability ${0}$ or ${1}$—equivalently, by `Theorem 14.7` and `Theorem 14.8`, that Cesàro covariance vanishing hold across *all* bounded Borel cylinder transformations $g(Y _ t, \dots, Y _ {t-\ell})$, not merely the linear identity $g(y) = y$. In particular, (14.5) alone does NOT imply measure-theoretic ergodicity: let $Z \sim \mathrm{U}[1, 2]$ be independent of $\varepsilon _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$ and set $Y _ t := Z\varepsilon _ t$; then $Y _ t$ is strictly and covariance stationary with $\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-k}) = 0$ for all $k \ge 1$, so (14.5) holds identically (${0} = 0$), yet $(Y _ t) _ {t \in ℤ}$ is NOT ergodic because $\frac{1}{n}\sum _ {t=1}^n Y _ t^2 \overset{\text{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z^2$, a non-degenerate random variable!

**Note.** Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 192-192; manuscript p. 451.
