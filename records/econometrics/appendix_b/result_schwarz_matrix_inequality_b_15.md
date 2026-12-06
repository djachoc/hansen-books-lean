[Econometrics: records](../README.md) / [`appendix_b`](README.md)

### Result (Schwarz Matrix Inequality B.15)

**Depends on:** Result (Schwarz Inequality B.12)

**Regime.** deterministic; m x k matrix A and k x m matrix B; Frobenius and spectral norms

**Delivers.** submultiplicativity &#124;&#124;AB&#124;&#124; <= &#124;&#124;A&#124;&#124; &#124;&#124;B&#124;&#124; for Frobenius and spectral matrix norms

**Statement.**
**Schwarz Matrix Inequality**. For any $m \times k$ and $k \times m$ matrices $𝑨$ and $𝑩$, and both the Frobenius and spectral norms,

$$
    \Vert 𝑨 𝑩\Vert \leq\Vert 𝑨\Vert\Vert 𝑩\Vert . \qquad (\text{B.15})
$$

**Referenced equations:**

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert\Vert 𝒃\Vert . \qquad (\text{B.12})
$$

**Proof.**
**Proof of Schwarz Matrix Inequality (B.15)**. The inequality holds for the spectral norm because it is an induced norm. Now consider the Frobenius norm. Partition $𝑨^{\prime}=\left[𝒂 _ {1}, \ldots, 𝒂 _ {n}\right]$ and $𝑩=\left[𝒃 _ {1}, \ldots, 𝒃 _ {n}\right]$. Then by partitioned matrix multiplication, the definition of the Frobenius norm and the Schwarz inequality (B.12)

$$
    \begin{aligned}
    \Vert 𝑨 𝑩\Vert _ {F} & =\left\Vert\begin{array}{ccc}
    𝒂 _ {1}^{\prime} 𝒃 _ {1} & 𝒂 _ {1}^{\prime} 𝒃 _ {2} & \cdots \cr
    𝒂 _ {2}^{\prime} 𝒃 _ {1} & 𝒂 _ {2}^{\prime} 𝒃 _ {2} & \cdots \cr
    \vdots & \vdots & \ddots
    \end{array}\right\Vert _ {F} \cr
    & \leq\left\Vert\begin{array}{ccc}
    \left\Vert 𝒂 _ {1}\right\Vert\left\Vert 𝒃 _ {1}\right\Vert & \left\Vert 𝒂 _ {1}\right\Vert\left\Vert 𝒃 _ {2}\right\Vert & \cdots \cr
    \left\Vert 𝒂 _ {2}\right\Vert\left\Vert 𝒃 _ {1}\right\Vert & \left\Vert 𝒂 _ {2}\right\Vert\left\Vert 𝒃 _ {2}\right\Vert & \cdots \cr
    \vdots & \vdots & \ddots
    \end{array}\right\Vert _ {F} \cr
    & =\left(\sum _ {i=1}^{m} \mkern0mu \sum _ {j=1}^{m}\left\Vert 𝒂 _ {i}\right\Vert^{2}\left\Vert 𝒃 _ {j}\right\Vert^{2}\right)^{1 / 2} \cr
    & =\left(\sum _ {i=1}^{m}\left\Vert 𝒂 _ {i}\right\Vert^{2}\right)^{1 / 2}\left(\sum _ {i=1}^{m}\left\Vert 𝒃 _ {i}\right\Vert^{2}\right)^{1 / 2} \cr
    & =\left(\sum _ {i=1}^{k} \mkern0mu \sum _ {j=1}^{m} \mkern0mu 𝒂 _ {j i}^{2}\right)^{1 / 2}\left(\sum _ {i=1}^{m} \mkern0mu \sum _ {j=1}^{k}\left\Vert 𝒃 _ {j i}\right\Vert^{2}\right)^{1 / 2} \cr
    & =\Vert 𝑨\Vert _ {F}\Vert 𝑩\Vert _ {F} .
    \end{aligned}
$$

**Note (printed slip).** The proof partitions $𝑨^{\prime} = [𝒂 _ 1, \ldots, 𝒂 _ n]$ and $𝑩 = [𝒃 _ 1, \ldots, 𝒃 _ n]$ with upper index $n$, whereas $𝑨$ is $m \times k$ and $𝑩$ is $k \times m$ so both partitions have $m$ columns (matching $\sum _ {i=1}^m \sum _ {j=1}^m$ below); in the second-to-last line of the display the scalar matrix entries are written $𝒂 _ {j i}^2$ and $\Vert 𝒃 _ {ji}\Vert^2$, for $a _ {j i}^2$ and $b _ {j i}^2$.

**Note (addendum).** Mathematical completion: Submultiplicativity (B.15) holds for all conformable rectangular matrices $𝑨 \in ℝ^{m \times k}$ and $𝑩 \in ℝ^{k \times n}$ ($m, k, n \ge 1$), under either the spectral norm $\Vert 𝑴\Vert = \Vert 𝑴\Vert _ {2} = \sup _ {\Vert 𝒙\Vert = 1} \Vert{𝑴𝒙}\Vert$ (`Definition (A.23 spectral norm)` and `Result (A.23 spectral norm induced by the Euclidean norm)`) or the Frobenius norm $\Vert 𝑴\Vert _ {F} := (\mathop{\mathrm{tr}}\nolimits(𝑴^{\prime}𝑴))^{1/2}$ (`Definition (A.23 Frobenius norm)`; Horn and Johnson (2012, Theorem 5.6.2) and Horn and Johnson (2012, Example 5.6.6)), whereas the printed proof restricts to $n = m$. For arbitrary $m, k, n \ge 1$: under the spectral norm, for any $𝒙 \in ℝ^{n}$ with $\Vert 𝒙\Vert = 1$, either $𝑩𝒙 = 𝟎$ so $\Vert{𝑨𝑩𝒙}\Vert = 0 \le \Vert 𝑨\Vert\thinspace\Vert 𝑩\Vert$, or $𝑩𝒙 \ne 𝟎$ so $\Vert{𝑨𝑩𝒙}\Vert = \Vert 𝑨(𝑩𝒙/\Vert{𝑩𝒙}\Vert)\Vert\thinspace\Vert{𝑩𝒙}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑩\Vert$, and taking $\sup _ {\Vert 𝒙\Vert = 1}$ gives $\Vert{𝑨𝑩}\Vert \le \Vert 𝑨\Vert\thinspace\Vert 𝑩\Vert$; under the Frobenius norm, partitioning $𝑨^{\prime} = [𝒂 _ {1}, \dots, 𝒂 _ {m}]$ ($k \times m$) and $𝑩 = [𝒃 _ {1}, \dots, 𝒃 _ {n}]$ ($k \times n$) and applying `Result (Schwarz Inequality B.12)` gives $\Vert{𝑨𝑩}\Vert _ {F}^{2} = \sum _ {i=1}^{m}\sum _ {j=1}^{n} (𝒂 _ {i}^{\prime}𝒃 _ {j})^{2} \le (\sum _ {i=1}^{m} \Vert 𝒂 _ {i}\Vert^{2})(\sum _ {j=1}^{n} \Vert 𝒃 _ {j}\Vert^{2}) = \Vert 𝑨\Vert _ {F}^{2}\Vert 𝑩\Vert _ {F}^{2}$.

**Note.** Section B.3 Inequalities for Matrices. Source passage: Appendix_B/Appendix_B.md, lines 101-105; proof lines 444-465; manuscript p. 981.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppB/AlgebraicAndMomentInequalities.lean#L847-L861)
