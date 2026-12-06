[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.19 maximum leverage)

**Depends on:** Definition (3.19 leverage value)

**Statement.**
The leverage value $h _ {i i}$ measures how unusual the $i^{t h}$ observation $X _ {i}$ is relative to the other observations in the sample. A large $h _ {i i}$ occurs when $X _ {i}$ is quite different from the other sample values. A measure of overall unusualness is the maximum leverage value

$$
    \bar{h}=\max _ {1 \leq i \leq n} h _ {i i} . \qquad (3.41)
$$

**Note (addendum).** Mathematical completion: For any $n \times k$ design $𝑿$ with $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, averaging $h _ {ii} \le \bar{h}$ across $i = 1, \dots, n$ and applying parts 1 and 3 of `Theorem 3.6` yields the sharp universal bounds $\frac{k}{n} = \frac{1}{n}\sum _ {i=1}^{n} h _ {ii} \le \bar{h} \le 1$, with $\bar{h} = k/n$ if and only if $h _ {11} = \dots = h _ {nn} = k/n$.

**Note.** Section 3.19 Leverage Values. Source passage: Ch_03/Ch_03.md, lines 1049-1053; manuscript p. 82.
