[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.10 natural filtration and martingale)

**Depends on:** Definition (14.9 information set and conditional expectation)

**Statement.**
A MDS $e _ {t}$ is defined with respect to a specific sequence of information sets $ℱ _ {t}$. Most commonly the latter are the **natural filtration** $ℱ _ {t}=\sigma\left(e _ {t}, e _ {t-1}, \ldots\right)$ (the past history of $e _ {t}$ ) but it could be a larger information set. The only requirement is that $e _ {t}$ is adapted to $ℱ _ {t}$, meaning that $𝔼\left[e _ {t} \mid ℱ _ {t}\right]=e _ {t}$.

The term "martingale difference sequence" refers to the fact that the summed process $S _ {t}=\sum _ {j=1}^{t} e _ {j}$ is a martingale and $e _ {t}$ is its first-difference. A **martingale** $S _ {t}$ is a process which has a finite mean and $𝔼\left[S _ {t} \mid ℱ _ {t-1}\right]=S _ {t-1}$.

**Note (addendum).** Mathematical completion: For $(Y _ t) _ {t \in ℤ}$ in $ℝ^m$, the natural filtration is $ℱ _ t := \sigma(Y _ s : s \le t) \subseteq ℱ$, which automatically satisfies adaptedness ($Y _ t$ is $ℱ _ t$-measurable) and nestedness ($ℱ _ {t-1} \subseteq ℱ _ t$). A sequence $(Y _ t, ℱ _ t)$ is a *martingale* iff (i) $ℱ _ {t-1} \subseteq ℱ _ t$, (ii) $Y _ t$ is $ℱ _ t$-measurable, (iii) $𝔼\Vert Y _ t\Vert \lt \infty$ for all $t$, and (iv) $𝔼[Y _ t \mid ℱ _ {t-1}] = Y _ {t-1}$ $ℙ$-a.s.; by induction and the tower property of conditional expectation ($ℱ _ t \subseteq ℱ _ {t+h-1}$), any martingale satisfies multi-horizon forecast invariance $𝔼[Y _ {t+h} \mid ℱ _ t] = Y _ t$ $ℙ$-a.s. for all $h \ge 1$, and its first differences $e _ t := \Delta Y _ t = Y _ t - Y _ {t-1}$ form a martingale difference sequence (`Definition 14.4`).

**Note.** Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 321-321, 329-329; manuscript p. 455.
