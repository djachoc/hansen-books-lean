[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.12

**Depends on:** Definition (16.2 uniform metric), Theorem 14.9

**Regime.** Non-stationary process $X _ t$ satisfying $X _ n(r) = D _ n^{-1} X _ {\lfloor nr \rfloor} \xrightarrow{d} X(r)$ with $X(r)$ almost surely continuous, and mean-zero strictly stationary ergodic $u _ t$ with $𝔼\vert u _ t\vert \lt \infty$.

**Delivers.** Convergence in probability $C _ n = n^{-1} D _ n^{-1} \sum _ {t=1}^n X _ t u _ t \xrightarrow{p} 0$ of the scaled sample covariance between integrated and stationary zero-mean processes.

**Statement.**
**Theorem 16.12** Assume that $X _ {n}(r)=D _ {n}^{-1} X _ {\lfloor n r\rfloor} \xrightarrow[d]{ } X(r)$ where $X(r)$ is almost surely continuous. Assume $u _ {t}$ is mean zero, strictly stationary, ergodic, and $𝔼\left\vert u _ {t}\right\vert\lt\infty$. Then $C _ {n} \xrightarrow[p]{ } 0$ as $n \rightarrow \infty$.

**Proof.**
Pick ${\eta\gt0}$ and ${\epsilon\gt0}$. Pick $\delta$ such that

$$
    ℙ\left(\sup _ {\vert r-s\vert \leq \delta}\vert X(r)-X(s)\vert\gt\epsilon\right) \leq \eta \qquad (16.27)
$$

which is possible since $X(r)$ is almost surely continuous. Set $N=\lfloor 1 / \delta\rfloor$ and $t _ {k}=k n / N$. Write $X _ {n t}=$ $D _ {n}^{-1} X _ {t}$. Then

$$
    C _ {n}=\frac{1}{n} \sum _ {k=0}^{N} \sum _ {t=t _ {k}}^{t _ {k+1}-1} X _ {n t} u _ {t}=\frac{1}{n} \sum _ {k=0}^{N} X _ {n, t _ {k}} \sum _ {t=t _ {k}}^{t _ {k+1}-1} u _ {t}+\frac{1}{n} \sum _ {k=0}^{N} \sum _ {t=t _ {k}}^{t _ {k+1}-1}\left(X _ {n t}-X _ {n, t _ {k}}\right) u _ {t}
$$

and

$$
    \left\vert C _ {n}\right\vert \leq \sup _ {0 \leq r \leq 1}\left\vert X _ {n}(r)\right\vert A _ {n}+\sup _ {\vert r-s\vert \leq \delta}\left\vert X _ {n}(r)-X _ {n}(s)\right\vert B _ {n}
$$

where

$$
    \begin{aligned}
    & A _ {n}=\frac{N}{n} \max _ {k \leq N}\left\vert\sum _ {t=t _ {k}}^{t _ {k+1}-1} u _ {t}\right\vert \cr
    & B _ {n}=\frac{1}{n} \sum _ {t=1}^{n}\left\vert u _ {t}\right\vert .
    \end{aligned}
$$

Since $X _ {n} \xrightarrow[d]{ } X$ and $X$ is continuous,

$$
    \sup _ {0 \leq r \leq 1}\left\vert X _ {n}(r)\right\vert \xrightarrow[d]{ } \sup _ {0 \leq r \leq 1}\vert X(r)\vert\lt\infty
$$

almost surely. Thus $\sup _ {0 \leq r \leq 1}\left\vert X _ {n}(r)\right\vert=O _ {p}(1)$. Since $X _ {n} \xrightarrow[d]{ } X$,

$$
    \sup _ {\vert r-s\vert \leq \delta}\left\vert X _ {n}(r)-X _ {n}(s)\right\vert \underset{d}{\longrightarrow} \sup _ {\vert r-s\vert \leq \delta}\vert X(r)-X(s)\vert \leq \epsilon
$$

where the inequality holds with probability exceeding $1-\eta$ by (16.27). Thus for sufficiently large $n$ the left hand side is bounded by ${2 \epsilon}$ with the same probability, and hence is $o _ {p}(1)$.

For fixed $N, A _ {n} \xrightarrow[p]{ } 0$ by the ergodic theorem. The assumption that $𝔼\left\vert u _ {t}\right\vert\lt\infty$ implies that $B _ {n}=O _ {p}(1)$. Together, we have shown that

$$
    \left\vert C _ {n}\right\vert \leq O _ {p}(1) o _ {p}(1)+o _ {p}(1) O _ {p}(1)=o _ {p}(1)
$$

as stated.

**Note (addendum).** Mathematical completion: For vector-valued $X _ {t} \in ℝ^{k}$ and $u _ {t} \in ℝ^{m}$ with nonsingular scaling matrix $D _ {n} \in ℝ^{k \times k}$, $C _ {n} := n^{-1}D _ {n}^{-1}\sum _ {t=1}^{n}X _ {t}u _ {t}^{\prime} \in ℝ^{k \times m}$ requires three minor refinements in the printed proof for Lean-4 formalization: (1) *Integer grid indices*: Because $k n/N$ need not be an integer, set $t _ {k} := \lfloor kn/N \rfloor$ for $k = 0, \dots, N - 1$ and $t _ {N} := n + 1$ with $t _ {0} := 1$ (summing $k = 0, \dots, N - 1$ rather than $0, \dots, N$ so every $t \in \lbrace1, \dots, n\rbrace$ appears once and $\vert t/n - t _ {k}/n\vert \le \frac{1}{N} + \frac{1}{n} \le 2\delta$ after choosing a fixed $N$ with $1/N\le\delta$ and taking $n\ge1/\delta$). The printed choice $N=\lfloor1/\delta\rfloor$ alone does not justify this bound: $\delta=2/5$, $N=2$, $n=3$ give $1/N+1/n=5/6\gt4/5$. (2) *Portmanteau upper-semicontinuity for the oscillation modulus*: Writing $w _ {\delta}(\nu) := \sup _ {\vert r-s\vert \le 2\delta}\Vert\nu(r) - \nu(s)\Vert$, $w _ {\delta}$ is ${2}$-Lipschitz with respect to the uniform metric $\rho(\nu _ {1}, \nu _ {2}) := \sup _ {0 \le r \le 1}\Vert\nu _ {1}(r) - \nu _ {2}(r)\Vert$, and $\lbrace w _ {\delta}(\nu) \ge 2\epsilon\rbrace$ is closed in $\ell^{\infty}$, so Portmanteau gives $\limsup _ {n \to \infty}ℙ^{\ast}(w _ {\delta}(X _ {n}) \ge 2\epsilon) \le ℙ(w _ {\delta}(X) \ge 2\epsilon) \le \eta$. (3) *Block ergodic limit*: For each fixed $k \in \lbrace0, \dots, N - 1\rbrace$, $\frac{1}{n}\sum _ {t=t _ {k}}^{t _ {k+1}-1}u _ {t} = \frac{t _ {k+1}-1}{n}\bigl(\frac{1}{t _ {k+1}-1}\sum _ {t=1}^{t _ {k+1}-1}u _ {t}\bigr) - \frac{t _ {k}-1}{n}\bigl(\frac{1}{\max(1, t _ {k}-1)}\sum _ {t=1}^{t _ {k}-1}u _ {t}\bigr) \xrightarrow{p} \frac{k+1}{N}𝔼[u _ {1}] - \frac{k}{N}𝔼[u _ {1}] = 0$ by `Theorem 14.9`, so the finite maximum $A _ {n} = N\max _ {0 \le k \lt N}\Vert n^{-1}\sum _ {t=t _ {k}}^{t _ {k+1}-1}u _ {t}\Vert \xrightarrow{p} 0$. Note the zero-mean hypothesis $𝔼[u _ {t}] = 0$ is sharp: if $𝔼[u _ {t}] = \mu \ne 0$, decomposing $u _ {t} = \mu + (u _ {t} - \mu)$ gives $C _ {n} \xrightarrow{d} (\int _ {0}^{1}X(r)\thinspace dr)\mu^{\prime}$. The limit can be nonzero, for example for a nonzero constant scalar path $X$ and a nonzero constant scalar $u _ t$. It can also vanish despite ${\mu\ne0}$, for example if $X$ is the zero path.

**Note.** Section 16.11 Sample Covariances of Integrated and Stationary Processes. Source passage: Ch_16/Ch_16.md, lines 557-557; proof lines 1468-1515; manuscript p. 564.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/StationaryCrossProduct.lean#L395-L425)
