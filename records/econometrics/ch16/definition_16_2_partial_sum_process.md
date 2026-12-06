[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition (16.2 partial sum process)

**Depends on:** none

**Statement.**
Take the multivariate random walk

$$
    Y _ {t}=Y _ {t-1}+e _ {t}
$$

where $\left(e _ {t}, ℱ _ {t}\right)$ is a vector MDS with finite covariance matrix $\Sigma$. By back-substitution we find $Y _ {t}=Y _ {0}+S _ {t}$ where

$$
    S _ {t}=\sum _ {i=1}^{t} e _ {i}
$$

is the cumulative sum of the errors up to time $t$. We call $S _ {t}$ a **partial sum process**.

The time index $t$ ranges from 0 to $n$. Write ${ }^{1} t=\lfloor n r\rfloor$ as a fraction $r$ of the sample size $n$. This allows us to write $S _ {\lfloor n r\rfloor}$ as a function of the fraction $r$. Divide by $\sqrt{n}$ so that the variance is stabilized. With these modifications we define the standardized partial sum process.

$$
    S _ {n}(r)=\frac{1}{\sqrt{n}} S _ {\lfloor n r\rfloor}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{\lfloor n r\rfloor} e _ {t} .
$$

**Note (addendum).** Mathematical completion: On a filtered probability space $(\Omega, ℱ, (ℱ _ {t}) _ {t \ge 0}, ℙ)$, assuming $(e _ {t}, ℱ _ {t}) _ {t \ge 1}$ is an $ℝ^{m}$-valued martingale difference sequence ($𝔼\Vert e _ {t}\Vert^{2} \lt \infty$, $e _ {t}$ is $ℱ _ {t}$-measurable, and $𝔼[e _ {t} \mid ℱ _ {t-1}] = 0$ a.s.) with constant conditional or unconditional covariance $\Sigma = 𝔼[e _ {t}e _ {t}^{\prime}] \in ℝ^{m \times m}$ (${\Sigma \ge 0}$), the convention $\sum _ {i=1}^{0} e _ {i} := 0$ makes $S _ {0} = 0$ and $S _ {n}(r) = 0$ for all $r \in [0, 1/n)$. Each sample path $r \mapsto S _ {n}(r)$ is right-continuous with left limits (càdlàg) on $[0, 1]$ with jump $n^{-1/2}e _ {t}$ at $r = t/n$ ($t = 1, \dots, n$), so $S _ {n}$ takes values in the Skorokhod space $D([0, 1]; ℝ^{m}) \subset \ell^{\infty}([0, 1]; ℝ^{m})$. By the martingale-difference orthogonality $𝔼[e _ {i}e _ {j}^{\prime}] = 𝔼[𝔼[e _ {i} \mid ℱ _ {i-1}]e _ {j}^{\prime}] = 0$ for $i \gt j$, $𝔼[S _ {n}(r)] = 0$ and $\mathop{\mathrm{cov}}\nolimits(S _ {n}(r _ {1}), S _ {n}(r _ {2})) = \frac{\lfloor n \min(r _ {1}, r _ {2}) \rfloor}{n}\Sigma \to \min(r _ {1}, r _ {2})\Sigma$ as $n \to \infty$.

**Note.** Defines the multivariate random walk $Y _ t = Y _ {t-1} + e _ t$, the cumulative partial sum process $S _ t = \sum _ {i=1}^t e _ i$, and the standardized partial sum step-function process $S _ n(r) = n^{-1/2} S _ {\lfloor nr \rfloor}$ on $r \in [0, 1]$. Section 16.2 Partial Sum Process and Functional Convergence. Source passage: Ch_16/Ch_16.md, lines 11-29; manuscript p. 549.
