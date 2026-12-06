[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.13

**Depends on:** Definition 10.2, Theorem 10.12

**Regime.** A parametric density equals the true density at the stated parameter, no moment condition stated.

**Delivers.** The true parameter minimizes Kullback-Leibler divergence over the family.

**Statement.**
**Theorem 10.13** If $f(x)=f\left(x \mid \theta _ {0}\right)$ for some $\theta \in \Theta _ {0}$ then

$$
    \theta _ {0}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{KLIC}}\nolimits\left(f, f _ {\theta}\right) .
$$

**Proof.**
Let $f _ {\theta}=f(x \mid \theta)$ be a parametric family with $\theta \in \Theta$. From part 3 of the above theorem we deduce that $\theta _ {0}$ minimizes the KLIC divergence between $f$ and $f _ {\theta}$.

This simply points out that since the KLIC divergence is minimized by setting the densities equal, the KLIC divergence is minimized by setting the parameter equal to the true value.

**Note (printed slip).** In 'for some θ ∈ Θ₀', read 'for some θ₀ ∈ Θ'.

**Note (addendum).** Mathematical completion: Under $f(x) = f(x \mid \theta _ {0})$ $\mu$-almost everywhere for $\theta _ {0} \in \Theta$, `Theorem 10.12` gives $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) \ge 0 = \mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta _ {0}})$ for all $\theta \in \Theta$ (without any finite-entropy hypothesis, unlike `Theorem 10.2`), so $\theta _ {0} \in \mathop{\mathrm{argmin}}\nolimits _ {\theta \in \Theta}\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta})$. For $\theta _ {0}$ to be the *unique* minimizer ($\lbrace\theta _ {0}\rbrace = \mathop{\mathrm{argmin}}\nolimits _ {\theta \in \Theta}\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}){}$), one must additionally assume point identification (`Definition 10.2`, Newey and McFadden (1994, Lemma 2.2)): $f(x \mid \theta) = f(x \mid \theta _ {0})$ $\mu$-a.e. implies $\theta = \theta _ {0}$ (without point identification, as in `Example (10.2 normal mixture identification)` where $f = \phi$, every parameter $\theta = (p, 0, 1, 0, 1)$ achieves $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) = 0$).

**Note.** The paragraphs before and after the theorem apply part 3 of Theorem 10.12. Section 10.16 Kullback-Leibler Divergence. Source passage: Ch_10/Ch_10.md, lines 999-1003; proof lines 997-997, 1005-1005; manuscript p. 214.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/KullbackLeibler.lean#L76-L94)
