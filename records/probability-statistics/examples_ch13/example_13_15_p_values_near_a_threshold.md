[Probability and Statistics: records](../README.md) / [`examples_ch13`](README.md)

### Example (13.15 p-values near a threshold)

**Depends on:** Result (13.15 p-value rejection rule)

**Statement.**
Reporting p-values also allows inference to be continuous rather than discrete. Suppose that based on a 5\% level you find that one statistic "Rejects" and another statistic "Accepts". At first reading that seems clear. But then on further examination you find that the first statistic has the p-value 0.049 and the second statistic has the p-value 0.051. These are essentially the same. The fact that one crosses the 0.05 boundary and the other does not is partly an artifact of the 0.05 boundary. If you had selected $\alpha=0.052$ both would would be "significant". If you had selected $\alpha=0.048$ neither would be. It seems more sensible to treat these two results identically. Both are (essentially) 0.05, both are suggestive of a statistically significant effect, but neither is strongly persuasive. Looking at the p-value we are led to treat the two statistics symmetrically rather than differently.

**Note (addendum).** Mathematical completion: Mathematically, when $G _ {0}$ has a bounded density $g _ {0}$ (e.g., $\Vert\phi\Vert _ {\infty} = (2\pi)^{-1/2}$ for $\mathrm{N}(0, 1){}$), the p-value mapping $t \mapsto p(t) = 1 - G _ {0}(t)$ is globally Lipschitz continuous ($\vert p(t _ {1}) - p(t _ {2})\vert \le \Vert g _ {0}\Vert _ {\infty}\vert t _ {1} - t _ {2}\vert$), whereas the binary test indicator $t \mapsto \mathbb{1}\lbrace t \gt G _ {0}^{-1}(1 - \alpha)\rbrace$ has a unit jump discontinuity at the arbitrary cutoff $c = G _ {0}^{-1}(1 - \alpha)$ (compare `hansen_2022_econometrics :: Example (9.7 marriage wage t-statistics)`).

**Note.** Section 13.15 P-Value. Source passage: Ch_13/Ch_13.md, lines 604-604; manuscript p. 290.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
