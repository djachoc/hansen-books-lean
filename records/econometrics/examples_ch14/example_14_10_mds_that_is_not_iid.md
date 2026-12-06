[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (14.10 MDS that is not iid)

**Depends on:** Definition 14.4, Definition (14.9 information set and conditional expectation)

**Statement.**
To show that the reverse is not true let $u _ {t}$ be i.i.d. $\mathrm{N}(0,1)$ and set

$$
    e _ {t}=u _ {t} u _ {t-1} . \qquad (14.11)
$$

By the conditioning theorem

$$
    𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=u _ {t-1} 𝔼\left[u _ {t} \mid ℱ _ {t-1}\right]=0
$$

so $e _ {t}$ is a MDS. The process (14.11) is not, however, i.i.d. One way to see this is to calculate the first autocovariance of $e _ {t}^{2}$, which is

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits\left(e _ {t}^{2}, e _ {t-1}^{2}\right) & =𝔼\left[e _ {t}^{2} \mkern0mu e _ {t-1}^{2}\right]-𝔼\left[e _ {t}^{2}\right] 𝔼\left[e _ {t-1}^{2}\right] \cr
    & =𝔼\left[u _ {t}^{2}\right] 𝔼\left[u _ {t-1}^{4}\right] 𝔼\left[u _ {t-2}^{2}\right]-1 \cr
    & =2 \neq 0 .
    \end{aligned}
$$

Since the covariance is non-zero, $e _ {t}$ is not an independent sequence. Thus $e _ {t}$ is a MDS but not i.i.d.

**Note (addendum).** Mathematical completion: Here $ℱ _ {t-1} := \sigma(u _ {t-1}, u _ {t-2}, \dots)$. Because $u _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $u _ {t-1}$ is $ℱ _ {t-1}$-measurable, $u _ t$ is independent of $ℱ _ {t-1}$, and $𝔼\vert e _ t\vert = (𝔼\vert u _ 0\vert)^2 = 2/\pi \lt \infty$, so pull-out of $ℱ _ {t-1}$-measurable factors gives $𝔼[e _ t \mid ℱ _ {t-1}] = u _ {t-1}𝔼[u _ t \mid ℱ _ {t-1}] = u _ {t-1}𝔼[u _ t] = 0$ $ℙ$-a.s. (and by the tower property, $𝔼[e _ t \mid \sigma(e _ {t-1}, e _ {t-2}, \dots)] = 0$ also holds). Using the fourth moment $𝔼[u _ {t-1}^4] = 3$ of $\mathrm{N}(0, 1)$ and mutual independence of $(u _ t, u _ {t-1}, u _ {t-2})$, $𝔼[e _ t^2] = 𝔼[u _ t^2]𝔼[u _ {t-1}^2] = 1$ and $𝔼[e _ t^2 e _ {t-1}^2] = 𝔼[u _ t^2 u _ {t-1}^4 u _ {t-2}^2] = 1 \cdot 3 \cdot 1 = 3$, confirming $\mathop{\mathrm{cov}}\nolimits(e _ t^2, e _ {t-1}^2) = 3 - 1 = 2 \ne 0$.

**Note.** Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 333-355; manuscript p. 455.
