[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.12 mean-variance representation)

**Depends on:** Definition (2.8 CEF error), Definition (2.12 rescaled error)

**Regime.** Population CEF model with the rescaled error of Eq. 2.11.

**Delivers.** An additive representation with a conditional standard deviation multiplying the rescaled error.

**Statement.**

$$
    Y=m(X)+\sigma(X) u .
$$

This is an alternative (mean-variance) representation of the CEF equation.

**Referenced equations:**

$$
    u=\frac{e}{\sigma(X)} . \qquad (2.11)
$$

$$
    Y=m(X)+e . \qquad (2.9)
$$

**Proof.**
Notice that (2.11) can be rewritten as

$$
    e=\sigma(X) u .
$$

and substituting this for $e$ in the CEF equation (2.9), we find that

$$
    Y=m(X)+\sigma(X) u .
$$

**Note (addendum).** Mathematical completion: Under $𝔼\vert Y\vert \lt \infty$, $𝔼[e^{2}] \lt \infty$, and $\sigma(X) \gt 0$ $ℙ$-almost surely, $u = e/\sigma(X)$ satisfies $e = \sigma(X)u$ and $Y = m(X) + \sigma(X)u$ $ℙ$-almost surely with $𝔼[u \mid X] = 0$ and $\mathop{\mathrm{var}}\nolimits[u \mid X] = 1$ $ℙ$-a.s. (even when $ℙ[\sigma(X) = 0] \gt 0$, since $e = 0$ $ℙ$-a.s. on $\lbrace\sigma(X) = 0\rbrace$, setting $u := (e/\sigma(X))\mathbb{1}\lbrace\sigma(X) \gt 0\rbrace + \zeta\thinspace\mathbb{1}\lbrace\sigma(X) = 0\rbrace$ for an independent $\zeta \sim \mathrm{N}(0, 1)$ on an enlarged probability space preserves $Y = m(X) + \sigma(X)u$, $𝔼[u \mid X] = 0$, and $\mathop{\mathrm{var}}\nolimits[u \mid X] = 1$ $ℙ$-a.s.). Note that this representation is a purely moment-based identity, *not* a location-scale independence model: $𝔼[u \mid X] = 0$ and $\mathop{\mathrm{var}}\nolimits[u \mid X] = 1$ do not imply $u {\mkern5mu\mathrlap{\bot}\mkern5mu\bot\mkern5mu} X$ (for instance, if $u \mid X = x$ is Rademacher ${\pm 1}$ for $x \lt 0$ and $\mathrm{N}(0, 1)$ for $x \ge 0$, $𝔼[u^{4} \mid X = x] = 1 + 2\mathbb{1}\lbrace x \ge 0\rbrace$ still depends on $X$).

**Note.** Section 2.12 rewrites the rescaling and substitutes it in the CEF equation. Section 2.12 Conditional Variance. Source passage: Ch_02/Ch_02.md, lines 627-631; proof lines 619-629; manuscript p. 27.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L997-L1043). Also: [`result_2_12_mean_variance_representation`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L588-L608)
