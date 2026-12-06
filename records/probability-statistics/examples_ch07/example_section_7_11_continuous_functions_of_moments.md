[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (Section 7.11 continuous functions of moments)

**Depends on:** Theorem 7.8

**Statement.**
1. If $𝔼\vert X\vert\lt\infty, \bar{X} _ {n}^{2} \xrightarrow[p]{ } \mu^{2}$.
2. If $𝔼\vert X\vert\lt\infty, \exp \left(\bar{X} _ {n}\right) \xrightarrow[p]{ } \exp (\mu)$.
3. If $𝔼\vert X\vert\lt\infty, \log \left(\bar{X} _ {n}\right) \xrightarrow[p]{ } \log (\mu)$.
4. If $𝔼\left[X^{2}\right]\lt\infty, \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2}-\bar{X} _ {n}^{2} \xrightarrow[p]{ } 𝔼\left[X^{2}\right]-\mu^{2}=\sigma^{2}$.
5. If $𝔼\left[X^{2}\right]\lt\infty, \widehat{\sigma}=\sqrt{\widehat{\sigma}^{2}} \xrightarrow[p]{ } \sqrt{\sigma^{2}}=\sigma$.
6. If $𝔼\left[X^{2}\right]\lt\infty$ and $𝔼[X] \neq 0, \widehat{\sigma} / \bar{X} _ {n} \xrightarrow[p]{ } \sigma / 𝔼[X]$.
7. If $𝔼\vert X\vert\lt\infty, 𝔼\vert Y\vert\lt\infty$ and $𝔼[Y] \neq 0$, then $\bar{X} _ {n} / \bar{Y} _ {n} \xrightarrow[p]{ } 𝔼[X] / 𝔼[Y]$.

**Note (addendum).** Mathematical completion: Assume $(X _ {i}) _ {i \ge 1}$ are i.i.d. copies of $X$ (and in item 7, $((X _ {i}, Y _ {i})^{\prime}) _ {i \ge 1}$ are i.i.d. in $ℝ^{2}$, or $(X _ {i}) _ {i \ge 1}$ and $(Y _ {i}) _ {i \ge 1}$ are each i.i.d. on a common probability space; companion `hansen_2022_econometrics :: Theorem 6.9`). Item 3 omits the essential condition $\mu = 𝔼[X] \gt 0$: if ${\mu \le 0}$ (e.g., $X \sim \mathrm{N}(0, 1){}$), $\log(\mu)$ is undefined in $ℝ$ (and even when ${\mu \gt 0}$, if $ℙ[\bar{X} _ {n} \le 0] \gt 0$ at finite $n$, $\log$ must be extended measurably to $(-\infty, 0]$, with $ℙ[\bar{X} _ {n} \le 0] \le ℙ[\vert\bar{X} _ {n} - \mu\vert \ge \mu] \to 0$). In item 4, $𝔼[X^{2}] \lt \infty$ implies $𝔼\vert X\vert \lt \infty$, so `Theorem 7.8` applies to $g(x) = (x, x^{2})^{\prime}$ and $h(u _ {1}, u _ {2}) = u _ {2} - u _ {1}^{2}$; in item 5, $\widehat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \ge 0$ always lies in $D = [0, \infty)$, where $u \mapsto \sqrt{u}$ is continuous including at the boundary $\sigma^{2} = 0$; and in items 6–7, continuity of $(u _ {1}, u _ {2}) \mapsto u _ {1} / u _ {2}$ at $(\sigma, 𝔼[X])$ and $(𝔼[X], 𝔼[Y])$ holds under $𝔼[X] \ne 0$ and $𝔼[Y] \ne 0$ (defining $u _ {1} / 0 := 0$ on vanishing-probability zero-denominator events).

**Note.** The examples use μ for the population mean and σ² for its variance. Section 7.11 Examples. Source passage: Ch_07/Ch_07.md, lines 318-324; manuscript p. 157.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
