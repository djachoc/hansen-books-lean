[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.3

**Depends on:** Definition 10.4

**Regime.** Deterministic likelihood maximization under a transformation of a finite-dimensional parameter, no moment condition.

**Delivers.** The MLE of a transformed parameter is the transformation of the MLE.

**Statement.**
**Theorem 10.3** If $\widehat{\theta}$ is the MLE of $\theta \in ℝ^{m}$ then for any transformation $\beta=h(\theta) \in ℝ^{\ell}$ the MLE of $\beta$ is $\widehat{\beta}=$ $h(\widehat{\theta})$.

**Proof.**
We can write the likelihood for the transformed parameter as

$$
    L _ {n}^{\ast}(\beta)=\max _ {h(\theta)=\beta} L _ {n}(\theta) .
$$

The MLE for $\beta$ maximizes $L _ {n}^{\ast}(\beta)$. Evaluating $L _ {n}^{\ast}(\beta)$ at $h(\widehat{\theta})$ we find

$$
    L _ {n}^{\ast}(h(\widehat{\theta}))=\max _ {h(\theta)=h(\widehat{\theta})} L _ {n}(\theta)=L _ {n}(\widehat{\theta}) .
$$

The final equality holds because $\theta=\widehat{\theta}$ satisfies $h(\theta)=h(\widehat{\theta})$ and maximizes $L _ {n}(\widehat{\theta})$ so is the solution. This shows that $L _ {n}^{\ast}(h(\widehat{\theta}))$ achieves the maximized likelihood. This means that $h(\widehat{\theta})=\widehat{\beta}$ is the MLE for $\beta$.

**Note (printed slip).** The proof says θ̂ maximizes Lₙ(θ̂), where the objective as a function of its argument is Lₙ(θ).

**Note (addendum).** Mathematical completion: Let $h : \Theta \to ℬ := h(\Theta) \subseteq ℝ^{\ell}$ be any map onto its image $ℬ$ (so every fiber $h^{-1}(\lbrace\beta\rbrace) = \lbrace\theta \in \Theta : h(\theta) = \beta\rbrace$ is non-empty for $\beta \in ℬ$). When $h$ is bijective, $L _ {n}^{\ast}(\beta) = L _ {n}(h^{-1}(\beta))$ is the genuine reparameterized likelihood; when $h$ is non-injective, $P _ {\theta}$ is not determined by $\beta = h(\theta)$ alone, and Zehna's induced (profile) likelihood (Zehna (1966, Theorem 1)) replaces $\max$ by the supremum $L _ {n}^{\ast}(\beta) := \sup _ {\theta \in \Theta : h(\theta) = \beta} L _ {n}(\theta) \in [0, \infty]$ because a non-compact fiber need not attain its maximum. Assuming $\widehat{\theta} \in \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} L _ {n}(\theta)$ exists, $\widehat{\theta} \in h^{-1}(\lbrace h(\widehat{\theta})\rbrace)$ gives $L _ {n}^{\ast}(h(\widehat{\theta})) \ge L _ {n}(\widehat{\theta})$, while $L _ {n}(\theta) \le L _ {n}(\widehat{\theta})$ for all $\theta \in \Theta$ gives both $L _ {n}^{\ast}(h(\widehat{\theta})) \le L _ {n}(\widehat{\theta})$ (hence $L _ {n}^{\ast}(h(\widehat{\theta})) = L _ {n}(\widehat{\theta}){}$) and—supplying the global comparison across $\beta \in ℬ$ omitted in the printed proof—for every $\beta \in ℬ$, $L _ {n}^{\ast}(\beta) = \sup _ {\theta \in h^{-1}(\lbrace\beta\rbrace)} L _ {n}(\theta) \le L _ {n}(\widehat{\theta}) = L _ {n}^{\ast}(h(\widehat{\theta}))$, proving $h(\widehat{\theta}) \in \mathop{\mathrm{argmax}}\nolimits _ {\beta \in ℬ} L _ {n}^{\ast}(\beta)$ (in fact $h(\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} L _ {n}(\theta)) \subseteq \mathop{\mathrm{argmax}}\nolimits _ {\beta \in ℬ} L _ {n}^{\ast}(\beta)$, with set equality whenever $L _ {n}$ attains its supremum on every fiber, e.g., when $\Theta$ is compact, $L _ {n}$ is upper semicontinuous, and $h$ is continuous, or whenever $h$ is injective; on non-compact fibers another $\beta _ {1} \ne h(\widehat{\theta})$ can tie $L _ {n}^{\ast}(\beta _ {1}) = L _ {n}(\widehat{\theta})$ via an unattained supremum at infinity).

**Note.** Section 10.5 Invariance Property. Source passage: Ch_10/Ch_10.md, lines 230-230; proof lines 1141-1153; manuscript p. 197.

**Note (references).** (1) Zehna, Peter W. (1966): “Invariance of maximum likelihood estimators,” *The Annals of Mathematical Statistics*, 37, 744. · [DOI 10.1214/aoms/1177699475](https://doi.org/10.1214/aoms/1177699475)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L315-L339). Also: [`theorem_10_3_image_argmax`](../../../lean/Hansen_PSE/Ch10/BasicAndScore.lean#L384-L418)
