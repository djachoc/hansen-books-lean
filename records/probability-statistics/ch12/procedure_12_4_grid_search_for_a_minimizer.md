[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.4 grid search for a minimizer)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
**Grid Search**. Grid search is a general-purpose but computationally inefficient method for finding a minimizer.

Let $[a, b]$ be an interval which includes $x _ {0}$. For some integer $N$ create a grid of values $x _ {i}$ on the interval. Evaluate $f\left(x _ {i}\right)$ at each point. Find the point $x _ {i}$ at which $f\left(x _ {i}\right)$ is minimized. Precision is $(b-a) / N$.

Grid search has similar advantages and disadvantages as for root finding.

**Note (addendum).** Mathematical completion: Partitioning $[a, b]$ into $N$ subintervals of width $h = (b - a)/N$ uses $N + 1$ equally spaced points $x _ {i} = a + i h$ ($i = 0, \dots, N$; $N$ points have spacing $(b - a)/(N - 1){}$). If $f$ is strictly unimodal on $[a, b]$ with minimizer $x _ {0} \in [x _ {k}, x _ {k+1}]$, then $f(x _ {j}) \gt \min(f(x _ {k}), f(x _ {k+1}))$ for all $j \notin \lbrace k, k + 1\rbrace$, so the grid minimizer $\widehat{x} _ {N} \in \mathop{\mathrm{argmin}}\nolimits _ {0 \le i \le N}f(x _ {i})$ lies in $\lbrace x _ {k}, x _ {k+1}\rbrace$ and satisfies $\vert\widehat{x} _ {N} - x _ {0}\vert \le (b - a)/N$. Without unimodality (as can occur in cross-validation objective surfaces, cf. `hansen_2022_econometrics :: Definition (29.5 cross-validation ridge estimator)`), $\vert\widehat{x} _ {N} - x _ {0}\vert$ can approach $b - a$ if a narrow global minimum lies between adjacent grid points; in general, if $f$ is $L$-Lipschitz on $[a, b]$ with $x _ {0} \in [a, b]$, choosing $x _ {i^{\ast}}$ closest to $x _ {0}$ ($\vert x _ {i^{\ast}} - x _ {0}\vert \le \frac{b - a}{2N}$) guarantees only the objective-value bound $0 \le f(\widehat{x} _ {N}) - f(x _ {0}) \le \frac{L(b - a)}{2N}$.

**Note.** Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 239-243; manuscript p. 255.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
