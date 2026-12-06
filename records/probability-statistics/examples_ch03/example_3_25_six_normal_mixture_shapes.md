[Probability and Statistics: records](../README.md) / [`examples_ch03`](README.md)

### Example (3.25 six normal mixture shapes)

**Depends on:** Definition (3.25 mixture of normals)

**Statement.**
To illustrate the flexibility which can be obtained by mixtures of normals, Figure 3.7 plots six examples of mixture normal density $\text{functions}{ }^{1}$. All are normalized to have mean zero and variance one. The labels are descriptive, not formal names.

*[Figure 3.7: image not reproduced; see manuscript p. 69.]*

(a) Skewed

(b) Strongly Skewed

(c) Kurtotic

(d) Bimodal

(e) Skewed Bimodal

(f) Claw

Figure 3.7: Mixture of Normals Densities

${ }^{1}$ These are constructed based on examples presented in Marron and Wand (1992), Figure 1 and Table 1.

**Note (addendum).** Mathematical completion: For any nondegenerate mixture $Y$ with weights $p _ {m} \ge 0$ ($\sum _ {m=1}^{M} p _ {m} = 1$, at least one $p _ {m} \gt 0$), means $\tilde{\mu} _ {m} \in ℝ$, and variances $\tilde{\sigma} _ {m}^{2} \gt 0$ (such as the benchmark densities in Marron and Wand (1992, Table 1)), the mixture mean is $\bar{\mu} = \sum _ {m=1}^{M} p _ {m}\tilde{\mu} _ {m}$ and the mixture variance is $\bar{v} = \sum _ {m=1}^{M} p _ {m}(\tilde{\sigma} _ {m}^{2} + (\tilde{\mu} _ {m} - \bar{\mu})^{2}) \gt 0$; the standardized variable $X = (Y - \bar{\mu})/\sqrt{\bar{v}}$ remains in the `Definition (3.25 mixture of normals)` family with weights $p _ {m}$, means $\mu _ {m} = (\tilde{\mu} _ {m} - \bar{\mu})/\sqrt{\bar{v}}$, and variances $\sigma _ {m}^{2} = \tilde{\sigma} _ {m}^{2}/\bar{v}$, satisfying $𝔼[X] = \sum _ {m=1}^{M} p _ {m}\mu _ {m} = 0$ and $\mathop{\mathrm{var}}\nolimits[X] = \sum _ {m=1}^{M} p _ {m}(\sigma _ {m}^{2} + \mu _ {m}^{2}) = 1$ (also illustrating multimodal non-convexity in `Example (12.5 multiple local minima)`).

**Note.** Section 3.25 Mixtures of Normals. Source passage: Ch_03/Ch_03.md, lines 640-656, 848-848; manuscript p. 68-69.

**Note (references).** (1) Marron, James S. and Matt P. Wand (1992): “Exact mean integrated squared error,” *The Annals of Statistics*, 20, 712-736. · [DOI 10.1214/aos/1176348653](https://doi.org/10.1214/aos/1176348653)
