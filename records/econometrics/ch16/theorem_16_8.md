[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.8

**Depends on:** Definition 16.1, Definition 16.4

**Regime.** Scalar standard Brownian motion $W(r)$ on $[0, 1]$.

**Delivers.** Itô's integral identity $\int _ 0^1 W dW = \frac{1}{2}(W(1)^2 - 1)$.

**Statement.**
**Theorem 16.8 Itô's Integral** $\int _ {0}^{1} W d W=\frac{1}{2}\left(W(1)^{2}-1\right)$.

**Proof.**
By the definition of the stochastic integral

$$
    \int _ {0}^{1} W d W=\mathop{\mathrm{plim}}\nolimits _ {N \rightarrow \infty} \sum _ {i=0}^{N-1} W\left(\frac{i}{N}\right)\left(W\left(\frac{i+1}{N}\right)-W\left(\frac{i}{N}\right)\right) . \qquad (16.26)
$$

Take any positive integer $N$ and any $j\lt N$. Observe that

$$
    W\left(\frac{j+1}{N}\right)=W\left(\frac{j}{N}\right)+\left(W\left(\frac{j+1}{N}\right)-W\left(\frac{j}{N}\right)\right) .
$$

Squaring we obtain

$$
    W\left(\frac{j+1}{N}\right)^{2}-W\left(\frac{j}{N}\right)^{2}=2 W\left(\frac{j}{N}\right)\left(W\left(\frac{j+1}{N}\right)-W\left(\frac{j}{N}\right)\right)+\frac{1}{N} \chi _ {j N} .
$$

where $\chi _ {j N}=N\left(W\left(\frac{j+1}{N}\right)-W\left(\frac{j}{N}\right)\right)^{2}$. Notice that $\chi _ {j N}$ are i.i.d. across $j$, distributed as $\chi _ {1}^{2}$, and have expectation 1. Summing over $j=0$ to $N-1$ we obtain

$$
    W(1)^{2}=2 \sum _ {i=0}^{N-1} W\left(\frac{i}{N}\right)\left(W\left(\frac{i+1}{N}\right)-W\left(\frac{i}{N}\right)\right)+\frac{1}{N} \sum _ {i=0}^{N-1} \chi _ {i N}^{2} .
$$

Rewriting

$$
    \sum _ {i=0}^{N-1} W\left(\frac{i}{N}\right)\left(W\left(\frac{i+1}{N}\right)-W\left(\frac{i}{N}\right)\right)=\frac{1}{2}\left(W(1)^{2}-\frac{1}{N} \sum _ {i=0}^{N-1} \mkern0mu \chi _ {i N}^{2}\right) .
$$

By (16.26), $\int _ {0}^{1} W d W$ is the probability limit of the right side. By the WLLN this is $\frac{1}{2}\left(W(1)^{2}-1\right)$ as claimed.

**Note (printed slip).** In the proof, after defining $\chi _ {jN} = N(W((j+1)/N) - W(j/N))^2 \sim \chi _ 1^2$, the two summed displays print $\chi _ {iN}^2$ with an extraneous exponent ${2}$; read $\chi _ {iN}$.

**Note (addendum).** Mathematical completion: Both sides of $\int _ {0}^{1}W\thinspace dW = \frac{1}{2}(W(1)^{2} - 1)$ live on the same probability space, and convergence holds in $L^{2}(\Omega)$ as well as in probability (and $ℙ$-a.s. along dyadic grids $N = 2^{k}$): writing $\chi _ {iN} := N(W((i+1)/N) - W(i/N))^{2}$ (correcting the extraneous exponent ${2}$ in $\chi _ {iN}^{2}$), independent Gaussian increments $W((i+1)/N) - W(i/N) \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1/N)$ imply $\chi _ {iN} \stackrel{\text{i.i.d.}}{\sim} \chi _ {1}^{2}$ with $𝔼[\chi _ {iN}] = 1$ and $\mathop{\mathrm{var}}\nolimits(\chi _ {iN}) = 2$, so $𝔼\bigl[\bigl(\frac{1}{N}\sum _ {i=0}^{N-1}\chi _ {iN} - 1\bigr)^{2}\bigr] = \frac{2}{N} \to 0$ as $N \to \infty$. Since `Definition 16.4` defines $\int _ {0}^{1}W\thinspace dW$ as the unique probability limit of $I _ {N} := \sum _ {i=0}^{N-1}W(i/N)(W((i+1)/N) - W(i/N)) = \frac{1}{2}\bigl(W(1)^{2} - \frac{1}{N}\sum _ {i=0}^{N-1}\chi _ {iN}\bigr)$ (using $W(0) = 0$) and probability limits are unique up to $ℙ$-null sets, $\int _ {0}^{1}W\thinspace dW = \frac{1}{2}(W(1)^{2} - 1)$ holds $ℙ$-almost surely (Davidson (1994, Theorem 30.12)). Notice the $-1/2$ Itô correction relative to ordinary deterministic calculus ($\int _ {0}^{1}w(r)\thinspace dw(r) = \frac{1}{2}w(1)^{2}$ for $w \in C^{1}$ with $w(0) = 0$): it ensures $𝔼[\int _ {0}^{1}W\thinspace dW] = \frac{1}{2}(𝔼[W(1)^{2}] - 1) = 0$ and makes $\int _ {0}^{1}W\thinspace dW = \frac{1}{2}(\chi _ {1}^{2} - 1)$ right-skewed (positive skewness), with most of its mass below ${0}$ ($ℙ(\int _ {0}^{1}W\thinspace dW \lt 0) = ℙ(\vert W(1)\vert \lt 1) = 2\Phi(1) - 1 \approx 0.6827 \gt 1/2$).

**Note.** Section 16.9 Estimation of an AR(1). Source passage: Ch_16/Ch_16.md, lines 461-461; proof lines 1422-1452; manuscript p. 561.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/BrownianQuadraticVariation.lean#L149-L221)
