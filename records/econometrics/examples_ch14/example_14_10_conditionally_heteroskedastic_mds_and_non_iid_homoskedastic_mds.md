[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (14.10 conditionally heteroskedastic MDS and non-iid homoskedastic MDS)

**Depends on:** Definition 14.4, Definition 14.5, Example (14.10 MDS that is not iid)

**Statement.**
The reverse is not the case. First, a MDS is not necessarily conditionally homoskedastic. Consider the example $e _ {t}=u _ {t} u _ {t-1}$ given previously which we showed is a MDS. It is not conditionally homoskedastic, however, because

$$
    𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right]=u _ {t-1}^{2} 𝔼\left[u _ {t}^{2} \mid ℱ _ {t-1}\right]=u _ {t-1}^{2}
$$

which is time-varying. Thus this MDS $e _ {t}$ is conditionally heteroskedastic.
Second, a homoskedastic MDS is not necessarily i.i.d. Consider the following example. Set $e _ {t}=\sqrt{1-2 / \eta _ {t-1}} T _ {t}$, where $T _ {t}$ is distributed as student $t$ with degree of freedom parameter $\eta _ {t-1}=2+e _ {t-1}^{2}$. This is scaled so that $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0$ and $𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right]=1$, and is thus a homoskedastic MDS. The conditional distribution of $e _ {t}$ depends on $e _ {t-1}$ through the degree of freedom parameter. Hence $e _ {t}$ is not an independent sequence.

**Note (addendum).** Mathematical completion: In the second construction $e _ t = \sqrt{1 - 2/\eta _ {t-1}}\thinspace T _ t$ where $T _ t \mid ℱ _ {t-1} \sim t(\eta _ {t-1})$ with $\eta _ {t-1} = 2 + e _ {t-1}^2$, note the boundary point $e _ {t-1} = 0$ ($\eta _ {t-1} = 2$): a $\text{Student-}t(\nu)$ variable has finite variance $\mathop{\mathrm{var}}\nolimits[t(\nu)] = \frac{\nu}{\nu - 2}$ if and only if ${\nu \gt 2}$ (at $\nu = 2$, $𝔼[T _ t^2 \mid e _ {t-1} = 0] = \infty$, creating ${0 \cdot \infty}$ in $\sqrt{1 - 2/\eta _ {t-1}}\thinspace T _ t$). Because $t(\nu)$ is absolutely continuous with respect to Lebesgue measure, initializing on $e _ 0 \ne 0$ (or on the stationary Markov distribution) ensures $ℙ(e _ {t-1} = 0) = 0$ for all $t \ge 1$ so $\eta _ {t-1} \gt 2$ $ℙ$-a.s., where $𝔼[e _ t^2 \mid ℱ _ {t-1}] = \big(1 - \frac{2}{\eta _ {t-1}}\big)\frac{\eta _ {t-1}}{\eta _ {t-1} - 2} = 1$ $ℙ$-a.s.; even simpler for everywhere-defined Lean 4 formalization, setting $\eta _ {t-1} := 3 + e _ {t-1}^2 \ge 3 \gt 2$ guarantees $\mathop{\mathrm{var}}\nolimits[T _ t \mid ℱ _ {t-1}] = \frac{\eta _ {t-1}}{\eta _ {t-1} - 2} \in (1, 3]$ pointwise on all of $\Omega$, $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, and $𝔼[e _ t^2 \mid ℱ _ {t-1}] = 1$ everywhere while fourth conditional moments $𝔼[e _ t^4 \mid ℱ _ {t-1}]$ (finite only when $\eta _ {t-1} \gt 4$, i.e., $\vert e _ {t-1}\vert \gt 1$) vary with $e _ {t-1}^2$, proving non-independence.

**Note.** Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 397-404; manuscript p. 456.
