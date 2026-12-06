[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition 10.9

**Depends on:** Definition 10.8

**Statement.**
**Definition 10.9** An estimator $\widetilde{\theta}$ is **Cramér-Rao efficient** if it is unbiased for $\theta$ and $\mathop{\mathrm{var}}\nolimits[\widetilde{\theta}]=\left(n ℐ _ {\theta}\right)^{-1}$.

**Note (addendum).** Mathematical completion: Requires $ℐ _ {\theta} \gt 0$ and $𝔼 _ {\theta}\Vert\widetilde{\theta}\Vert^{2} \lt \infty$. Under the regularity conditions of `Theorem 10.6`, the projection identity $\mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\theta} - \theta _ {0} - (nℐ _ {\theta})^{-1}S _ {n}(\theta _ {0})] = \mathop{\mathrm{var}}\nolimits _ {\theta _ {0}}[\widetilde{\theta}] - (nℐ _ {\theta})^{-1}$ implies that an unbiased estimator $\widetilde{\theta}$ is Cramér-Rao efficient at $\theta _ {0}$ if and only if $\widetilde{\theta} - \theta _ {0} = (nℐ _ {\theta})^{-1}S _ {n}(\theta _ {0})$ $P _ {\theta _ {0}}$-almost surely; furthermore, an estimator $\widetilde{\theta}$ attains the Cramér-Rao lower bound uniformly across an open neighborhood $U \subseteq \Theta$ iff $\nabla _ {\theta}\log f _ {n}(X \mid \theta) = nℐ _ {\theta}(\theta)(\widetilde{\theta}(X) - \theta)$ a.e., which characterizes linear exponential families parameterized by their mean (Gourieroux, Monfort, and Trognon (1984, Definition 1), Gourieroux, Monfort, and Trognon (1984, Property 3)).

**Note.** Section 10.9 Cramér-Rao Lower Bound. Source passage: Ch_10/Ch_10.md, lines 668-668; manuscript p. 207.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471)
