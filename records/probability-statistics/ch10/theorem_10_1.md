[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.1

**Depends on:** Definition 10.4, Definition 10.5

**Regime.** Deterministic likelihood maximization with a monotone logarithm, no moment condition.

**Delivers.** The likelihood and log-likelihood have the same maximizer.

**Statement.**
**Theorem 10.1** $\widehat{\theta}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}(\theta)$.

**Proof.**
The maximizer of the likelihood and log-likelihood function are the same, since the logarithm is a monotonically increasing function.

**Note (addendum).** Mathematical completion: Extending $\log : [0, \infty) \to [-\infty, \infty)$ via $\log 0 := -\infty$ gives a strictly increasing order isomorphism (`Theorem A.8` on $(0, \infty)$ extended by $-\infty \lt \log v$ for all $v \gt 0$), meaning $u \le v \iff \log u \le \log v$ for all $u, v \in [0, \infty)$. Because $0 \le f(X _ {i} \mid \theta) \lt \infty$ ensures $L _ {n}(\theta) \in [0, \infty)$ and $\ell _ {n}(\theta) = \log L _ {n}(\theta)$ in $[-\infty, \infty)$ for every $\theta \in \Theta$, the maximizer sets $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} L _ {n}(\theta)$ and $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} \ell _ {n}(\theta)$ coincide identically as subsets of $\Theta$ for every sample realization (including when both are empty or multi-valued).

**Note.** The sentence immediately before the theorem gives the monotonicity argument. Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 124-124; proof lines 122-122; manuscript p. 195.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L183-L190). Also: [`theorem_10_1_argmax`](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L192-L199)
