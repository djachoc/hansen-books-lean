[Econometrics: records](../README.md) / [`ch16`](README.md)

### Result (16.2 finite-dimensional limit distributions of partial sum process)

**Depends on:** Definition (16.2 partial sum process), Theorem 14.11

**Regime.** Strictly stationary and ergodic vector martingale difference sequence $(e _ t, ℱ _ t)$ with finite covariance matrix $\Sigma = 𝔼[e _ t e _ t'] \lt \infty$.

**Delivers.** Finite-dimensional Gaussian limit properties of $S _ n(r)$: $S _ n(0) = 0$, $S _ n(r) \xrightarrow{d} \mathrm{N}(0, r\Sigma)$, and asymptotic independence of increments.

**Statement.**
We now characterize the limit distributions of $S _ {n}(r)$. There are three important properties.

1. $S _ {n}(0)=0$.
2. For any $r, S _ {n}(r) \xrightarrow[d]{ } \mathrm{N}(0, r \Sigma)$.
3. For $r _ {1}\lt r _ {2}, S _ {n}\left(r _ {1}\right)$ and $S _ {n}\left(r _ {2}\right)-S _ {n}\left(r _ {1}\right)$ are asymptotically independent.

**Proof.**
The first property follows from the definition of $S _ {n}(r)$. For the second, set $N=\lfloor n r\rfloor$. For $r\gt0, N \rightarrow \infty$ as $n \rightarrow \infty$. The MDS CLT (Theorem 14.11) implies that

$$
    S _ {n}(r)=\sqrt{\frac{\lfloor n r\rfloor}{n}} \frac{1}{\sqrt{N}} \sum _ {t=1}^{N} e _ {t} \underset{d}{\longrightarrow} \sqrt{r} \mathrm{\nobreakspace N}(0, \Sigma)=\mathrm{N}(0, r \Sigma)
$$

as claimed. For the third property the assumption that $e _ {t}$ is a MDS implies that $S _ {n}\left(r _ {1}\right)$ and $S _ {n}\left(r _ {2}\right)-S _ {n}\left(r _ {1}\right)$ are uncorrelated. An extension of the above previous asymptotic argument shows that they are jointly asymptotically normal with a zero covariance and hence are asymptotically independent.

**Note (addendum).** Mathematical completion: Assume $(e _ {t}, ℱ _ {t}) _ {t \in ℤ}$ is a strictly stationary and ergodic $ℝ^{m}$-valued martingale difference sequence with $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}]$ finite ($𝔼\Vert e _ {t}\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\Sigma) \lt \infty$). In Property 2, at $r = 0$ we have $S _ {n}(0) = 0 = \mathrm{N}(0, 0 \cdot \Sigma)$ trivially, while for $r \in (0, 1]$, $\lfloor nr \rfloor / n \to r$ and `Theorem 14.11` paired with Slutsky's theorem (`Theorem 6.7`) give $S _ {n}(r) \xrightarrow{d} \mathrm{N}(0, r\Sigma)$ (including possibly singular ${\Sigma \ge 0}$ via Cramér–Wold). To prove Property 3 and full finite-dimensional convergence rigorously—since zero finite-sample covariance alone does not imply joint asymptotic normality without a joint CLT—fix $0 = r _ {0} \lt r _ {1} \lt \dots \lt r _ {k} \le 1$ and arbitrary vectors $\lambda _ {1}, \dots, \lambda _ {k} \in ℝ^{m}$, and form the triangular-array MDS $\xi _ {n,t} := \sum _ {j=1}^{k} \mathbb{1}\lbrace\lfloor nr _ {j-1}\rfloor \lt t \le \lfloor nr _ {j}\rfloor\rbrace \lambda _ {j}^{\prime} e _ {t}$ ($1 \le t \le n$) adapted to $ℱ _ {t}$. First replace $ℱ _ {t}$ by the natural filtration $\sigma(e _ {s} : s \le t)$; the MDS property passes to it by the tower property, and the partial sums do not change. Then $𝔼[e _ {t}e _ {t}^{\prime} \mid ℱ _ {t-1}]$ is one fixed measurable function of the shifted past of the strictly stationary and ergodic sequence (for a general filtration this sequence need not even be stationary), so with $𝔼\Vert e _ {t}\Vert^{2} \lt \infty$ the ergodic theorem (`Theorem 14.9`) gives $\frac{1}{n}\sum _ {t=1}^{n} 𝔼[\xi _ {n,t}^{2} \mid ℱ _ {t-1}] = \sum _ {j=1}^{k} \frac{1}{n}\sum _ {t=\lfloor nr _ {j-1}\rfloor + 1}^{\lfloor nr _ {j}\rfloor} \lambda _ {j}^{\prime}𝔼[e _ {t}e _ {t}^{\prime} \mid ℱ _ {t-1}]\lambda _ {j} \xrightarrow{p} \sum _ {j=1}^{k} (r _ {j} - r _ {j-1})\lambda _ {j}^{\prime}\Sigma\lambda _ {j}$, and identical distribution of $e _ {t}$ yields the conditional Lindeberg condition $\frac{1}{n}\sum _ {t=1}^{n}𝔼[\xi _ {n,t}^{2}\mathbb{1}\lbrace\vert\xi _ {n,t}\vert \gt \varepsilon\sqrt{n}\rbrace] \le (\max _ {j}\Vert\lambda _ {j}\Vert^{2})𝔼[\Vert e _ {1}\Vert^{2}\mathbb{1}\lbrace\Vert e _ {1}\Vert \gt \varepsilon\sqrt{n}/(\max _ {j}\Vert\lambda _ {j}\Vert + 1)\rbrace] \to 0$. By the Martingale Array CLT (Hall and Heyde (1980, Corollary 3.1); Davidson (1994, Theorem 24.3)) and Cramér–Wold, $(S _ {n}(r _ {1}), S _ {n}(r _ {2}) - S _ {n}(r _ {1}), \dots, S _ {n}(r _ {k}) - S _ {n}(r _ {k-1})) \xrightarrow{d} (G _ {1}, \dots, G _ {k})$ with independent $G _ {j} \sim \mathrm{N}(0, (r _ {j} - r _ {j-1})\Sigma)$.

**Note.** Derived immediately following the three listed properties in Section 16.2 using the MDS central limit theorem. Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 50-54; proof lines 56-62; manuscript p. 550.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hall, Peter, and C. C. Heyde (1980): *Martingale Limit Theory and Its Application*, Academic Press. · [DOI 10.1016/C2013-0-10818-5](https://doi.org/10.1016/C2013-0-10818-5)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/FiniteDimensionalLimits.lean#L96-L212)
