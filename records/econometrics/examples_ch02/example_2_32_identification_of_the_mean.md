[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.32 identification of the mean)

**Depends on:** Definition 2.10

**Statement.**
Take, for example, the expectation $\mu=𝔼[Y]$. It is uniquely determined if $𝔼\vert Y\vert\lt\infty$, so $\mu$ is identified for the set $ℱ=\lbrace F: 𝔼\vert Y\vert\lt\infty\rbrace$.

**Note (addendum).** Mathematical completion: On $ℱ = \lbrace F \text{ on } ℝ : \int _ {ℝ} \vert y\vert\thinspace dF(y) \lt \infty\rbrace$ (where $Y$ itself is fully observed, so $M(F) = F$), Dynkin's $\pi\text{-}\lambda$ theorem ensures $F$ uniquely determines its Borel probability measure $\mu _ {F}$, so $g(F) := \int _ {ℝ} y\thinspace d\mu _ {F}(y) \in ℝ$ is a well-defined single-valued map on $ℱ$, whereas on the unrestricted set of all CDFs on $ℝ$, $𝔼[Y]$ fails to exist whenever $\int _ {0}^{\infty} y\thinspace dF(y) = \int _ {-\infty}^{0} \vert y\vert\thinspace dF(y) = +\infty$ (e.g., $Y \sim \mathrm{Cauchy}(0, 1){}$).

**Note.** Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1862-1862; manuscript p. 55.
