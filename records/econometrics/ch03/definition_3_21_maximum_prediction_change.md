[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.21 maximum prediction change)

**Depends on:** Definition (3.21 influential observation), Definition (3.19 leverage value), Definition (3.20 leave-one-out prediction and residual)

**Statement.**
A simple diagnostic for influential observations is to calculate

$$
    \text { Influence }=\max _ {1 \leq i \leq n}\left\vert\widehat{Y} _ {i}-\widetilde{Y} _ {i}\right\vert=\max _ {1 \leq i \leq n}\left\vert h _ {i i} \widetilde{e} _ {i}\right\vert .
$$

This is the largest (absolute) change in the predicted value due to a single observation. If this diagnostic is large relative to the distribution of $Y$ it may indicate that that observation is influential.

**Note (addendum).** Mathematical completion: Well-posedness of $\text{Influence} = \max _ {1 \le i \le n}\vert\widehat{Y} _ {i} - \widetilde{Y} _ {i}\vert = \max _ {1 \le i \le n}\frac{h _ {ii}}{1 - h _ {ii}}\vert\widehat{e} _ {i}\vert$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ (if $h _ {i i} = 1$, $\widehat{e} _ {i} = 0$ by `Theorem 3.6`, leaving $\widetilde{Y} _ {i}$ and $\widetilde{e} _ {i}$ undefined because $𝑿 _ {(-i)}$ is rank-deficient).

**Note.** Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1204-1210; manuscript p. 85-86.
