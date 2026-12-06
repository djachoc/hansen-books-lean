[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (14.16 oscillatory deterministic component)

**Depends on:** Definition 14.2, Definition (14.16 deterministic component and non-deterministic process)

**Statement.**
However, it is possible for stationary processes to have more substantive deterministic components. An example is

$$
    \mu _ {t}=\left\lbrace\begin{array}{cr}
    (-1)^{t} & \text { with probability } 1 / 2 \cr
    (-1)^{t+1} & \text { with probability } 1 / 2 .
    \end{array}\right.
$$

This series is strictly stationary, mean zero, and variance one. However, it is perfectly predictable given the previous history as it simply oscillates between -1 and 1.

**Note (addendum).** Mathematical completion: Explicitly, let $\xi \in \lbrace-1, 1\rbrace$ be a Rademacher random variable ($ℙ(\xi = 1) = ℙ(\xi = -1) = 1/2$) on $(\Omega, ℱ, ℙ)$ and set $\mu _ t := (-1)^t \xi$ for $t \in ℤ$. By `Example 14.3` ($\xi \stackrel{d}{=} -\xi$), $(\mu _ t) _ {t \in ℤ}$ is strictly stationary with $𝔼[\mu _ t] = 0$, $\mathop{\mathrm{var}}\nolimits[\mu _ t] = 1$, and $\gamma(k) = (-1)^k$. For every $m \ge 1$, $\mu _ t = (-1)^m \mu _ {t-m} \in ℳ _ {t-m}$, so $𝒫 _ {t-m}[\mu _ t] = \mu _ t$ for all $m \ge 1$, $e _ t = \mu _ t - 𝒫 _ {t-1}[\mu _ t] = 0$ ($\sigma^2 = 0$), and $\mu _ t \in ℳ _ {-\infty}$ is purely deterministic. Notably, on its two-point canonical path space $\lbrace\omega _ +, \omega _ -\rbrace$ ($\omega _ \pm = (\pm(-1)^t) _ {t \in ℤ}$, each of probability ${1}/2$), the shift $T$ swaps $\omega _ + \leftrightarrow \omega _ -$, so the only $T$-invariant events are $\emptyset$ and $\lbrace\omega _ +, \omega _ -\rbrace$—hence $(\mu _ t)$ IS ergodic ($\bar{\mu} _ n = O(n^{-1}) \to 0$) yet NOT strong mixing ($\alpha(\ell) = \vert ℙ(\mu _ t = 1, \mu _ {t-\ell} = (-1)^\ell) - \frac{1}{4}\vert = \frac{1}{4} \not\to 0$).

**Note.** Section 14.16 The Wold Decomposition. Source passage: Ch_14/Ch_14.md, lines 628-637; manuscript p. 462.
