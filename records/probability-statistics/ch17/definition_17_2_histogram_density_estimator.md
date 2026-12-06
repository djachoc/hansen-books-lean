[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition (17.2 histogram density estimator)

**Depends on:** Condition (17.1 density estimation setting)

**Statement.**
A simple and familiar density estimator is a histogram. We divide the range of $f(x)$ into $B$ bins of width $w$ and then count the number of observations $n _ {j}$ in each bin. The histogram estimator of $f(x)$ for $x$ in the $j^{t h}$ bin is

$$
    \widehat{f}(x)=\frac{n _ {j}}{n w} . \qquad (17.1)
$$

The histogram is the plot of these heights, displayed as rectangles. The scaling is set so that the sum of the area of the rectangles is $\sum _ {j=1}^{B} w n _ {j} / n w=1$, and therefore the histogram estimator is a valid density.

**Note (printed slip).** The statement writes “range of f(x)” for the domain partitioned into bins; the bins in (17.1) and Figure 17.1 are intervals of x.

**Note (addendum).** Mathematical completion: Well-posedness requires $n \ge 1$, bin width $w \gt 0$, a pairwise-disjoint Borel-measurable partition $\lbrace I _ 1, \dots, I _ B\rbrace$ of intervals of equal length $\vert I _ j\vert = w$ (such as $I _ j = [x _ 0 + (j-1)w, x _ 0 + j w)$ for $j = 1, \dots, B$) with bin counts $n _ j = \sum _ {i=1}^n \mathbb{1}\lbrace X _ i \in I _ j\rbrace$, and $\widehat{f}(x) := 0$ for $x \notin \bigcup _ {j=1}^B I _ j$ (cf. the regression counterpart `hansen_2022_econometrics :: Definition (19.2 binned means estimator)`). Under this extension to $ℝ$, $\widehat{f}(x) \ge 0$ everywhere and $\int _ {-\infty}^\infty \widehat{f}(x)\thinspace dx = \sum _ {j=1}^B w \frac{n _ j}{nw} = \frac{1}{n}\sum _ {j=1}^B n _ j$, which equals ${1}$ if and only if all $n$ observations fall inside $\bigcup _ {j=1}^B I _ j$ ($\sum _ {j=1}^B n _ j = n$, or a countable partition $\lbrace I _ j\rbrace _ {j \in ℤ}$ of $ℝ$ is used); if any observation lies outside $\bigcup _ {j=1}^B I _ j$, then $\int _ {-\infty}^\infty \widehat{f}(x)\thinspace dx \lt 1$. Under i.i.d. sampling with density $f$, $n _ j \sim \mathop{\mathrm{Binomial}}\nolimits(n, p _ j)$ where $p _ j = \int _ {I _ j} f(v)\thinspace dv$, so for $x \in I _ j$ the exact finite-sample mean and variance are $𝔼[\widehat{f}(x)] = \frac{p _ j}{w}$ and $\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)] = \frac{p _ j(1 - p _ j)}{n w^2}$.

**Note.** Section 17.2 Histogram Density Estimation. Source passage: Ch_17/Ch_17.md, lines 18-24; manuscript p. 336.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
