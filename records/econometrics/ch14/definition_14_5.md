[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition 14.5

**Depends on:** Definition 14.4

**Statement.**
**Definition 14.5** The MDS $\left(e _ {t}, ℱ _ {t}\right)$ is a **Homoskedastic Martingale Difference Sequence** if $𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right]=\sigma^{2}$.

**Note (addendum).** Mathematical completion: Well-posedness of a conditionally homoskedastic MDS $(e _ t, ℱ _ t)$ in $ℝ^m$ requires square-integrability $𝔼\Vert e _ t\Vert^2 \lt \infty$ for all $t \in ℤ$ in addition to `Definition 14.4` ($ℱ _ {t-1} \subseteq ℱ _ t$, $e _ t$ $ℱ _ t$-measurable, $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ $ℙ$-a.s.), together with existence of a non-random constant matrix $\Sigma \in ℝ^{m \times m}$ (automatically symmetric positive semidefinite since $v'\Sigma v = 𝔼[(v'e _ t)^2 \mid ℱ _ {t-1}] \ge 0$ $ℙ$-a.s. and taking expectations gives $v'\Sigma v = 𝔼[(v'e _ t)^2] \ge 0$) such that $𝔼[e _ t e _ t' \mid ℱ _ {t-1}] = \Sigma$ $ℙ$-a.s. for all $t$; by `Theorem 14.10`, every conditionally homoskedastic MDS is automatically covariance-stationary weak white noise (`Definition 14.6` / `Definition 15.1`).

**Note.** Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 391-391; manuscript p. 456.
