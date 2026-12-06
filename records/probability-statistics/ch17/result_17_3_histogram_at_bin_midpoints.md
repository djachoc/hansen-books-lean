[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Result (17.3 histogram at bin midpoints)

**Depends on:** Definition (17.2 histogram density estimator), Definition (17.3 kernel density estimator), Definition (17.3 common normalized kernels)

**Regime.** Deterministic comparison on the same observations, evaluated at bin midpoints with uniform kernel weights.

**Delivers.** Equality of histogram and rectangular-kernel heights for matching windows.

**Statement.**
The histogram density estimator (17.1) equals the kernel density estimator (17.2) at the bin midpoints (e.g. $x=5$ or $x=15$ in Figure 17.1(a)) when $K(u)$ is a uniform density function. This is known as the **Rectangular kernel**. The kernel density estimator generalizes the histogram estimator in two important ways. First, the window is centered at the point $x$ rather than by bins, and second, the observations are weighted by the kernel function. Thus, the estimator (17.2) can be viewed as a smoothed histogram. $\widehat{f}(x)$ counts the frequency of observations $X _ {i}$ that are close to $x$.

**Referenced equations:**

$$
    \widehat{f}(x)=\frac{n _ {j}}{n w} . \qquad (17.1)
$$

$$
    \widehat{f}(x)=\frac{1}{n h} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right) . \qquad (17.2)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of midpoint equivalence): Let bin $j$ have midpoint $x _ j$ and width $w \gt 0$, so its open interior is $(x _ j - w/2, x _ j + w/2)$. Using the normalized Rectangular kernel $K(u) = (2\sqrt{3})^{-1}\mathbb{1}\lbrace\vert u\vert \lt \sqrt{3}\rbrace$ from `Definition (17.3 common normalized kernels)`, set the matching bandwidth to $h = w/(2\sqrt{3}) \gt 0$ (equivalently, for the unnormalized uniform kernel $K _ 0(u) = \frac{1}{2}\mathbb{1}\lbrace\vert u\vert \lt 1\rbrace$ of Rosenblatt (1956), set $h = w/2$). Then $\vert(X _ i - x _ j)/h\vert \lt \sqrt{3} \iff \vert X _ i - x _ j\vert \lt \sqrt{3}h = w/2 \iff X _ i \in (x _ j - w/2, x _ j + w/2)$, and $(nh)^{-1}(2\sqrt{3})^{-1} = (nw)^{-1}$, so evaluating (17.2) at $x = x _ j$ gives $\widehat{f} _ {\mathrm{KDE}}(x _ j) = \frac{1}{nw}\sum _ {i=1}^n \mathbb{1}\lbrace X _ i \in (x _ j - w/2, x _ j + w/2)\rbrace$ (compare the regression midpoint equivalence between `hansen_2022_econometrics :: Definition (19.2 binned means estimator)` and `hansen_2022_econometrics :: Definition (19.3 Nadaraya-Watson estimator)`). For a half-open histogram bin $I _ j = [x _ j - w/2, x _ j + w/2)$ as in `Example (17.2 wage histograms)`, $n _ j = \sum _ {i=1}^n \mathbb{1}\lbrace X _ i \in [x _ j - w/2, x _ j + w/2)\rbrace$ differs from $\sum _ {i=1}^n \mathbb{1}\lbrace X _ i \in (x _ j - w/2, x _ j + w/2)\rbrace$ only if some observation falls on the single point $x _ j - w/2$; thus $\widehat{f} _ {\mathrm{KDE}}(x _ j) = \frac{n _ j}{nw}$ holds for every sample containing no observation equal to $x _ j - w/2$ (an event of probability ${1}$ under `Condition (17.1 density estimation setting)` by `Result (2.8 point probabilities for continuous variables)`), and holds deterministically for all realizations $(X _ 1, \dots, X _ n) \in ℝ^n$ if one uses the half-open uniform kernel $\widetilde{K}(u) = \mathbb{1}\lbrace-1/2 \le u \lt 1/2\rbrace$ with bandwidth $h = w$.

**Note.** The window in the example has the width of the histogram bin. Section 17.3 Kernel Density Estimator. Source passage: Ch_17/Ch_17.md, lines 75-75; manuscript p. 338-339.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Rosenblatt, Murrey (1956): “Remarks on some non-parametric estimates of a density function,” *Annals of Mathematical Statistics*, 27, 832-837. · [DOI 10.1214/aoms/1177728190](https://doi.org/10.1214/aoms/1177728190)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/KernelBasicsAndBiasVariance.lean#L161-L210)
