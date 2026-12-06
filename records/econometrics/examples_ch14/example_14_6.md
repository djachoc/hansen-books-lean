[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example 14.6

**Depends on:** Definition 14.2

**Statement.**
**Example 14.6** $Y _ {t}=\cos (\theta t)$.

**Note (addendum).** Mathematical completion: Non-stationarity of deterministic $Y _ t = \cos(\theta t)$ holds if and only if $\theta \notin 2\pi ℤ$: if $\theta = 2\pi m$ for some $m \in ℤ$, then $Y _ t = \cos(2\pi m t) = 1$ for all $t \in ℤ$, which IS strictly and covariance stationary; whereas if $\theta \notin 2\pi ℤ$, then $𝔼[Y _ 0] = \cos(0) = 1 \gt \cos(\theta) = 𝔼[Y _ 1]$, so the mean and point-mass marginal law $\delta _ {\cos(\theta t)}$ vary with $t$, violating both `Definition 14.1` and `Definition 14.2`.

**Note.** Illustrates a non-stationary scalar process (for non-trivial frequency theta). Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 147-147; manuscript p. 449.
