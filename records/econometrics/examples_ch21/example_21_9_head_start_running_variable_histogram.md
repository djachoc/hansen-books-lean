[Econometrics: records](../README.md) / [`examples_ch21`](README.md)

### Example (21.9 Head Start running-variable histogram)

**Depends on:** Example (21.2 Head Start application)

**Statement.**
In the Head Start example it is not credible that the running variable was manipulated by the individual counties because it was constructed from the 1960 census by a federal agency in 1965. Never-the-less we can examine the evidence. In Figure 21.2(b) we display a histogram of frequency counts for the running variable (county poverty rate), with bins of width 2, constructed so that one of the bin endpoints falls exactly at the cut-off (the solid line). The histogram appears to be continuously decreasing throughout its support. In particular there is no visual evidence of bunching around the cut-off.

**Note (addendum).** Mathematical completion: Aligning bin boundaries with $c$ is essential because any bin $[a, a + w)$ straddling $c = a + \lambda w$ ($\lambda \in (0, 1){}$) has expected histogram height $w^{-1}\int _ {a}^{a+w} f(x)\thinspace dx = \lambda f(c-) + (1 - \lambda)f(c+) + O(w)$ (`hansen_2022_probabilitystatistics :: Definition (17.2 histogram density estimator)`), smoothing away a jump $f(c+) \ne f(c-)$. Conversely, when $f$ is strictly decreasing across $c$ ($f^{\prime}(c) \lt 0$), even under true continuity $f(c+) = f(c-) = f(c)$ the two adjacent cut-off-aligned bins $[c - w, c)$ and $[c, c + w)$ of fixed width $w = 2$ have expectations $f(c) - \frac{w}{2}f^{\prime}(c) + O(w^{2})$ and $f(c) + \frac{w}{2}f^{\prime}(c) + O(w^{2})$ differing by $-wf^{\prime}(c) + O(w^{2}) \gt 0$, which is why formal inference in `Definition (21.9 McCrary density discontinuity test)` uses local linear slope adjustment as $w \to 0$ rather than a raw two-bin comparison.

**Note.** Section 21.9 Density Discontinuity Test. Source passage: Ch_21/Ch_21.md, lines 265-265; manuscript p. 755.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
