[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (Section 7.7 sample moments)

**Depends on:** Theorem 7.4

**Statement.**
The WLLN can be used to establish the convergence in probability of many sample moments.

1. If $𝔼\vert X\vert\lt\infty, \frac{1}{n} \sum _ {i=1}^{n} X _ {i} \xrightarrow[p]{ } 𝔼[X]$
2. If $𝔼\left[X^{2}\right]\lt\infty, \frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2} \xrightarrow[p]{ } 𝔼\left[X^{2}\right]$
3. If $𝔼\vert X\vert^{m}\lt\infty, \frac{1}{n} \sum _ {i=1}^{n}\left\vert X _ {i}\right\vert^{m} \xrightarrow[p]{ } 𝔼\vert X\vert^{m}$
4. If $𝔼[\exp (X)]\lt\infty, \frac{1}{n} \sum _ {i=1}^{n} \exp \left(X _ {i}\right) \xrightarrow[p]{ } 𝔼[\exp (X)]$
5. If $𝔼\vert\log (X)\vert\lt\infty, \frac{1}{n} \sum _ {i=1}^{n} \log \left(X _ {i}\right) \xrightarrow[p]{ } 𝔼[\log (X)]$
6. For $X _ {i} \geq 0, \frac{1}{n} \sum _ {i=1}^{n} \frac{1}{1+X _ {i}} \xrightarrow[p]{ } 𝔼\left[\frac{1}{1+X}\right]$
7. $\frac{1}{n} \sum _ {i=1}^{n} \sin \left(X _ {i}\right) \xrightarrow[p]{ } 𝔼[\sin (X)]$.

**Note (addendum).** Mathematical completion: Throughout items 1–7, assume $(X _ {i}) _ {i \ge 1}$ are i.i.d. real random variables with generic copy $X \stackrel{d}{=} X _ {1}$, so for any Borel-measurable $g$ the transformed sequence $(g(X _ {i})) _ {i \ge 1}$ is i.i.d. and `Theorem 7.4` applies whenever $𝔼\vert g(X)\vert \lt \infty$ (companion `hansen_2022_econometrics :: Theorem 6.2`). Additional domain conditions are required in items 3 and 5: item 3 requires $m \ge 0$ (using $0^{0} = 1$, or $ℙ[X = 0] = 0$ when $m \lt 0$), and item 5 requires $ℙ[X \gt 0] = 1$ so that $\log(X _ {i})$ is real-valued almost surely. In items 6 and 7 no moment assumption on $X$ is needed because $X \ge 0$ a.s. implies $0 \lt (1 + X)^{-1} \le 1$ a.s. (hence $𝔼\vert(1 + X)^{-1}\vert \le 1 \lt \infty$), and $\vert\sin(X)\vert \le 1$ everywhere on $ℝ$ implies $𝔼\vert\sin(X)\vert \le 1 \lt \infty$.

**Note.** Section 7.7 Examples. Source passage: Ch_07/Ch_07.md, lines 193-201; manuscript p. 154.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
