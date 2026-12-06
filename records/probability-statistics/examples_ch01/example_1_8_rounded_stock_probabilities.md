[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.8 rounded stock probabilities)

**Depends on:** Example (1.7 returns given past returns), Definition 1.4, Theorem 1.4

**Statement.**
Consider the stock index illustration. We found that $ℙ\left[U _ {t} \mid U _ {t-1}\right]=0.57$ and $ℙ\left[U _ {t} \mid D _ {t-1}\right]=0.57$. This means that the probability of an increase is unaffected by the outcome from the previous week. This satisfies the definition of independence. It follows that the events $U _ {t}$ and $U _ {t-1}$ are independent.

**Note (addendum).** Mathematical completion: In the unrounded table of `Example (1.6 consecutive stock returns)`, $ℙ[U _ {t} \cap U _ {t-1}] = 0.322 \ne 0.321489 = 0.567^{2} = ℙ[U _ {t}]ℙ[U _ {t-1}]$ (and $ℙ[U _ {t} \mid U _ {t-1}] = 0.322/0.567 \approx 0.5679$ vs. $ℙ[U _ {t} \mid D _ {t-1}] = 0.245/0.433 \approx 0.5658$), so independence holds only approximately after two-decimal rounding. When $ℙ[U _ {t} \mid U _ {t-1}] = ℙ[U _ {t} \mid D _ {t-1}] = c$ holds exactly with $D _ {t-1} = U _ {t-1}^{c}$ and $0 \lt ℙ[U _ {t-1}] \lt 1$, Theorem 1.5 gives $ℙ[U _ {t}] = c\thinspace ℙ[U _ {t-1}] + c\thinspace ℙ[D _ {t-1}] = c(ℙ[U _ {t-1}] + 1 - ℙ[U _ {t-1}]) = c$, whence $ℙ[U _ {t} \cap U _ {t-1}] = ℙ[U _ {t} \mid U _ {t-1}]ℙ[U _ {t-1}] = c\thinspace ℙ[U _ {t-1}] = ℙ[U _ {t}]ℙ[U _ {t-1}]$ (Definition 1.4).

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 227-227; manuscript p. 8.
