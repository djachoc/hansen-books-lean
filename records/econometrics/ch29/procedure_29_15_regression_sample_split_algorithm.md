[Econometrics: records](../README.md) / [`ch29`](README.md)

### Procedure (29.15 regression sample split algorithm)

**Depends on:** Definition (29.15 regression tree and terminology)

**Statement.**
The regression tree algorithm makes extensive use of the **regression sample split algorithm**. This is a simplified version of threshold regression (Section 23.7). The method uses NLLS to estimate the model

$$
    \begin{aligned}
    Y & =\mu _ {1} \mathbb{1}\left\lbrace X _ {d} \leq \gamma\right\rbrace+\mu _ {2} \mathbb{1}\left\lbrace X _ {d}\gt\gamma\right\rbrace+e \cr
    𝔼[e \mid X] & =0
    \end{aligned}
$$

with the index $d$ and parameter $\gamma$ as free parameters ${ }^{2}$. The NLLS criterion is minimized over $(d, \gamma)$ by grid search. The estimates produce a sample split. The regression tree algorithm applies sequential sample splitting to make a large number of splits, each on a sub-sample of observations.

**Note (addendum).** Mathematical completion: Although $\gamma \in ℝ$ is continuous, for any fixed coordinate $d \in \lbrace1, \dots, p\rbrace$ with $m _ {d}$ distinct sorted sample values $x _ {d,(1)} \lt x _ {d,(2)} \lt \dots \lt x _ {d,(m _ {d})}$ on the current branch ($n _ {b}$ observations), the induced partition $(\lbrace i : X _ {di} \le \gamma\rbrace, \lbrace i : X _ {di} \gt \gamma\rbrace)$ is constant on each half-open interval $[x _ {d,(r)}, x _ {d,(r+1)})$ ($r = 1, \dots, m _ {d} - 1$). Thus "grid search" over $(d, \gamma)$ subject to child sizes $n _ {L}, n _ {R} \ge N _ {\min}$ is an *exact* finite minimization over at most $\sum _ {d=1}^{p}\max(m _ {d} - 1, 0) \le p(n _ {b} - 1)$ canonical midpoints $\gamma _ {d,r} = \frac{1}{2}(x _ {d,(r)} + x _ {d,(r+1)})$ (if $m _ {d} = 1$, coordinate $d$ is constant on the branch and admits no non-empty split), equivalently maximizing the between-child SSE reduction $\mathop{\mathrm{SSE}}\nolimits _ {\mathrm{parent}} - (\mathop{\mathrm{SSE}}\nolimits _ {L} + \mathop{\mathrm{SSE}}\nolimits _ {R}) = \frac{n _ {L}n _ {R}}{n _ {L} + n _ {R}}(\bar{Y} _ {L} - \bar{Y} _ {R})^{2} \ge 0$.

**Note.** Footnote 2 notes that when $X _ {d} \in \lbrace0,1\rbrace$ is binary, the split threshold $\gamma=0$ is fixed. Section 29.15 Regression Trees. Source passage: Ch_29/Ch_29.md, lines 564-573; manuscript p. 939.
