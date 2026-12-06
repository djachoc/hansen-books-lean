[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition 14.4

**Depends on:** Definition (14.9 information set and conditional expectation), Definition (14.10 natural filtration and martingale)

**Statement.**
**Definition 14.4** The process $\left(e _ {t}, ℱ _ {t}\right)$ is a **Martingale Difference Sequence (MDS)** if $e _ {t}$ is adapted to $ℱ _ {t}, 𝔼\left\vert e _ {t}\right\vert\lt\infty$, and $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0$.

**Note (addendum).** Mathematical completion: In full `Mathlib` generality (`MeasureTheory.Martingale`), a pair $(e _ t, ℱ _ t) _ {t \in ℤ}$ on $(\Omega, ℱ, ℙ)$ with $e _ t \in ℝ^m$ is a *martingale difference sequence* (MDS) with respect to $(ℱ _ t)$ iff: (1) $(ℱ _ t)$ is a filtration ($ℱ _ {t-1} \subseteq ℱ _ t \subseteq ℱ$ for all $t$), (2) $e _ t$ is adapted ($(ℱ _ t, ℬ(ℝ^m))$-measurable for all $t$), (3) $e _ t$ is integrable ($𝔼\Vert e _ t\Vert \lt \infty$ for all $t$, required so $𝔼[e _ t \mid ℱ _ {t-1}]$ exists in $L^1$), and (4) $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ $ℙ$-a.s. When no filtration is specified ($e _ t$ is a MDS), $ℱ _ t$ defaults to the natural filtration $ℱ _ t^e := \sigma(e _ s : s \le t)$; note that by the tower property, if $(e _ t, ℱ _ t)$ is an MDS for any filtration $(ℱ _ t)$ to which $e _ t$ is adapted, then $ℱ _ {t-1}^e \subseteq ℱ _ {t-1}$ implies $𝔼[e _ t \mid ℱ _ {t-1}^e] = 𝔼[𝔼[e _ t \mid ℱ _ {t-1}] \mid ℱ _ {t-1}^e] = 0$ $ℙ$-a.s., so $e _ t$ is automatically an MDS with respect to its natural filtration as well.

**Note.** Iterated expectations implies E[e_t] = 0 for any MDS. Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 323-323; manuscript p. 455.
