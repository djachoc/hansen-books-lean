[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Definition (A.12 singular values)

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.9 characteristic equation eigenvalues and eigenvectors), Definition (A.10 positive semi-definite and positive definite matrices)

**Statement.**
The **singular values** $\sigma _ {j}$ of a $k \times r$ real matrix $𝑨$ are the positive square roots of the eigenvalues of $𝑨^{\prime} 𝑨$. Thus for $j=1, \ldots, r$

$$
    \sigma _ {j}=\sqrt{\lambda _ {j}\left(𝑨^{\prime} 𝑨\right)} .
$$

Since $𝑨^{\prime} 𝑨$ is positive semi-definite its eigenvalues are non-negative. Thus singular values are always real and non-negative.

The non-zero singular values of $𝑨$ and $𝑨^{\prime}$ are the same. The number of non-zero singular values equals the rank of $𝑨$.

When $𝑨$ is positive semi-definite then the singular values of $𝑨$ correspond to its eigenvalues.

It is convention to write the singular values in decending order $\sigma _ {1} \geq \sigma _ {2} \geq \cdots \geq \sigma _ {r}$.

**Note (addendum).** Mathematical completion (proofs of the four stated singular-value properties): Let $𝑨 \in ℝ^{k \times r}$ ($k, r \ge 1$; note that defining $r$ singular values via $𝑨^{\prime}𝑨 \in ℝ^{r \times r}$ automatically includes at least $r - k$ zeros whenever $r \gt k$, whereas many texts index only $1 \le j \le \min(k, r)$; Horn and Johnson (2012, Section 2.6)). (1) *Non-negativity*: By item 1 of `Theorem A.4` with $𝑩 = 𝑰 _ {k}$ and $𝑮 = 𝑨$, $𝑨^{\prime}𝑨 \ge 0$, so item 4 of `Theorem A.4` gives $\lambda _ {j}(𝑨^{\prime}𝑨) \ge 0$ and $\sigma _ {j} := \sqrt{\lambda _ {j}(𝑨^{\prime}𝑨)} \in [0, \infty)$. (2) *Equality of non-zero singular values of* $𝑨$ *and* $𝑨^{\prime}$: By item 4 of `Theorem A.2`, $𝑨^{\prime}𝑨 \in ℝ^{r \times r}$ and $𝑨𝑨^{\prime} \in ℝ^{k \times k}$ share the exact same strictly positive eigenvalues with identical multiplicities, so their positive square roots coincide. (3) *Rank equals count of non-zero singular values*: Since $𝑨^{\prime}𝑨𝒙 = 𝟎 \implies \Vert{𝑨𝒙}\Vert^{2} = 𝒙^{\prime}𝑨^{\prime}𝑨𝒙 = 0 \implies {𝑨𝒙} = 𝟎$, $\ker(𝑨^{\prime}𝑨) = \ker(𝑨)$ and $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨) = \mathop{\mathrm{rank}}\nolimits(𝑨)$ (`Definition (A.6 matrix rank nonsingularity and inverse)`); by item 5 of `Theorem A.4` applied to $𝑨^{\prime}𝑨 \ge 0$, $\mathop{\mathrm{rank}}\nolimits(𝑨^{\prime}𝑨)$ equals the number of strictly positive eigenvalues of $𝑨^{\prime}𝑨$, i.e., the number of $\sigma _ {j} \gt 0$. (4) *Positive semi-definite case*: If $𝑨 \in ℝ^{k \times k}$ satisfies $𝑨 \ge 0$, `Theorem A.3` and `Theorem A.4` give $𝑨 = \boldsymbol{H\Lambda H}^{\prime}$ with $\lambda _ {j}(𝑨) \ge 0$, so $𝑨^{\prime}𝑨 = 𝑨^{2} = \boldsymbol{H\Lambda}^{2}𝑯^{\prime}$ has eigenvalues $\lambda _ {j}(𝑨)^{2}$ and $\sigma _ {j} = \sqrt{\lambda _ {j}(𝑨)^{2}} = \lambda _ {j}(𝑨)$ (for symmetric indefinite $𝑨$, $\sigma _ {j}$ are $\vert\lambda _ {j}(𝑨)\vert$ sorted in descending order).

**Note.** Records that singular values are real and non-negative, that $𝑨$ and $𝑨^{\prime}$ share the same non-zero singular values whose count equals $\mathop{\mathrm{rank}}\nolimits(𝑨)$, and that for $𝑨\geq 0$ the singular values equal the eigenvalues. Section A.12 Singular Values. Source passage: Appendix_A/Appendix_A.md, lines 551-563; manuscript p. 966.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
