[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.13 empirical quantile interval)

**Depends on:** Definition (11.13 empirical quantile), Definition (11.13 quantile interval)

**Statement.**
We can similarly extend the definition of the empirical quantile. The empirical analog of the interval $\left[q(\alpha), q^{+}(\alpha)\right]$ is the empirical quantile interval $\left[\widehat{q}(\alpha), \widehat{q}^{+}(\alpha)\right]$ where $\widehat{q}(\alpha)$ is the empirical quantile defined earlier and $\widehat{q}^{+}(\alpha)=\sup \left\lbrace x: F _ {n}^{+}(x) \leq \alpha\right\rbrace$ where $F _ {n}^{+}(x)=\frac{1}{n} \sum _ {i=1}^{n} \mathbb{1}\left(X _ {i}\lt x\right)$. We can calculate that when $n \alpha$ is an integer then $\widehat{q}^{+}(\alpha)=X _ {(j+1)}$ where $j=\lceil n \alpha\rceil$ but otherwise $\widehat{q}^{+}(\alpha)=X _ {(j)}$. Thus when $n \alpha$ is an integer the empirical quantile interval is $\left[X _ {(j)}, X _ {(j+1)}\right]$, and otherwise is the unique value $X _ {(j)}$.

**Note (addendum).** Mathematical completion: Requires $\alpha \in (0, 1)$ (at $\alpha = 1$, $n\alpha = n$ is an integer so $X _ {(j+1)} = X _ {(n+1)}$ does not exist and $\widehat{q}^{+}(1) = +\infty$). For $\alpha \in (0, 1)$ and $j = \lceil n\alpha \rceil$, both cases hold even with sample ties: if $n\alpha \notin ℤ$ so $(j - 1)/n \lt \alpha \lt j/n$, at most $j - 1$ observations satisfy $X _ {i} \lt X _ {(j)}$ (giving $F _ {n}^{+}(X _ {(j)}) \le (j - 1)/n \lt \alpha$), while for any $x \gt X _ {(j)}$ at least $j$ observations satisfy $X _ {i} \le X _ {(j)} \lt x$ (giving $F _ {n}^{+}(x) \ge j/n \gt \alpha$), so $\widehat{q}^{+}(\alpha) = X _ {(j)}$; if $n\alpha = j \in \lbrace1, \dots, n - 1\rbrace$ is an integer ($\alpha = j/n$), at most $j$ observations satisfy $X _ {i} \lt X _ {(j+1)}$ ($F _ {n}^{+}(X _ {(j+1)}) \le j/n = \alpha$) while for any $x \gt X _ {(j+1)}$ at least $j + 1$ observations satisfy $X _ {i} \le X _ {(j+1)} \lt x$ ($F _ {n}^{+}(x) \ge (j + 1)/n \gt \alpha$), so $\widehat{q}^{+}(\alpha) = X _ {(j+1)}$ (and $[\widehat{q}(\alpha), \widehat{q}^{+}(\alpha)] = \arg\min _ {\theta \in ℝ}n^{-1}\sum _ {i=1}^{n}\rho _ {\alpha}(X _ {i} - \theta)$ in `hansen_2022_econometrics :: Definition (24.6 quantile regression estimator)`).

**Note.** Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 952-952; manuscript p. 243.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
