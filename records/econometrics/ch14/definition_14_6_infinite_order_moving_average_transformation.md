[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.6 infinite-order moving average transformation)

**Depends on:** none

**Statement.**
A transformation which includes the full past history is an infinite-order moving average. For scalar $Y$ and coefficients $a _ {j}$ define the vector process

$$
    X _ {t}=\sum _ {j=0}^{\infty} a _ {j} Y _ {t-j} . \qquad (14.3)
$$

Many time-series models involve representations and transformations of the form (14.3).

**Note (addendum).** Mathematical completion: For scalar or vector sequences, the infinite series $X _ t = \sum _ {j=0}^\infty a _ j Y _ {t-j}$ denotes the limit as $N \to \infty$ of the finite-lag partial sums $S _ {t,N} := \sum _ {j=0}^N a _ j Y _ {t-j}$. In formal probability theory one must specify the topology of convergence: under `Theorem 14.3` ($𝔼\vert Y _ t\vert \lt \infty$ and $\sum _ {j=0}^\infty \vert a _ j\vert \lt \infty$), $S _ {t,N}$ converges both absolutely $ℙ$-a.s. and in $L^1(\Omega, ℱ, ℙ)$ (Brockwell and Davis (1991, Proposition 3.1.1)), whereas under weak white noise $Y _ t = e _ t$ with only square-summable weights $\sum _ {j=0}^\infty a _ j^2 \lt \infty$ (`Definition (14.21 infinite-order moving average process)`, `Theorem 14.18`), $S _ {t,N}$ converges in $L^2(\Omega, ℱ, ℙ)$ (`MemLp`) without necessarily converging $ℙ$-a.s. unless $(e _ t)$ is independent (Kolmogorov's Two-Series Theorem) or orthogonal with $\sum _ j a _ j^2 (\log j)^2 \lt \infty$.

**Note.** Section 14.6 Convergent Series. Source passage: Ch_14/Ch_14.md, lines 170-176; manuscript p. 450.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)
