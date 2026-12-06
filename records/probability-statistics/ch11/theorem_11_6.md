[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Theorem 11.6

**Depends on:** Definition (11.13 empirical quantile)

**Regime.** Any univariate sample, with the empirical quantile level in (0,1].

**Delivers.** Exact representation of the empirical quantile by the order statistic at the ceiling of nα.

**Statement.**
**Theorem 11.6** $\hat{q}(\alpha)=X _ {(j)}$, where $j=\lceil n \alpha\rceil$.

**Proof.**
It turns out that this can be written as the $j^{t h}$ order statistic $X _ {(j)}$ of the sample. (The $j^{t h}$ ordered sample value; see Section 6.16.) Then $F _ {n}\left(X _ {(j)}\right) \geq j / n$ with equality if the sample values are unique. Set $j=\lceil n \alpha\rceil$, the value $n \alpha$ rounded up to the nearest integer (also known as the ceiling function). Thus $F _ {n}\left(X _ {(j)}\right) \geq$ $j / n \geq \alpha$. For any $x\lt X _ {(j)}, F _ {n}(x) \leq(j-1) / n\lt\alpha$. As asserted, we see that $X _ {(j)}$ is the $\alpha^{t h}$ empirical quantile.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $\alpha \in (0, 1]$, so $j = \lceil n\alpha \rceil \in \lbrace1, \dots, n\rbrace$ satisfies $(j - 1)/n \lt \alpha \le j/n$, and sort the sample via a permutation $\pi$ with $X _ {(1)} = X _ {\pi(1)} \le \dots \le X _ {(n)} = X _ {\pi(n)}$ (`Definition 6.12`; each map $(x _ {1}, \dots, x _ {n}) \mapsto x _ {(j)} = \min _ {\vert I\vert=j}\max _ {i \in I}x _ {i}$ is continuous and hence Borel measurable on $ℝ^{n}$). Both inequalities in the proof hold even when sample ties occur: for $r \in \lbrace1, \dots, j\rbrace$ we have $X _ {\pi(r)} \le X _ {(j)}$, so at least $j$ observations satisfy $X _ {i} \le X _ {(j)}$, giving $F _ {n}(X _ {(j)}) \ge j/n \ge \alpha$ and hence $\widehat{q}(\alpha) \le X _ {(j)}$; conversely, for any $x \lt X _ {(j)}$, all $n - j + 1$ indices $r \in \lbrace j, \dots, n\rbrace$ satisfy $X _ {\pi(r)} \ge X _ {(j)} \gt x$, leaving at most $n - (n - j + 1) = j - 1$ observations with $X _ {i} \le x$, so $F _ {n}(x) \le (j - 1)/n \lt \alpha$ and therefore $\widehat{q}(\alpha) \ge X _ {(j)}$.

**Note.** The preceding paragraph defines the order statistic and compares the empirical distribution function at and below it. Order statistics are introduced in Section 6.16. Section 11.13 Sample Quantiles. Source passage: Ch_11/Ch_11.md, lines 932-932; proof lines 930-930; manuscript p. 242.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch11/EDFAndSampleQuantiles.lean#L266-L318)
