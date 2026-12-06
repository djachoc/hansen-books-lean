[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition 16.4

**Depends on:** none

**Statement.**
**Definition 16.4** The **stochastic integral** of vector-valued $X(r)$ with respect to vector-valued $Z(r)$ over $[0,1]$ is

$$
    \int _ {0}^{1} X d Z^{\prime}=\int _ {0}^{1} X(r) d Z(r)^{\prime}=\mathop{\mathrm{plim}}\nolimits _ {N \rightarrow \infty} \sum _ {i=0}^{N-1} X\left(\frac{i}{N}\right)\left(Z\left(\frac{i+1}{N}\right)-Z\left(\frac{i}{N}\right)\right)^{\prime} .
$$

**Note (addendum).** Mathematical completion: For $X(r) \in ℝ^{k}$ and $Z(r) \in ℝ^{m}$, $\int _ {0}^{1}X(r)\thinspace dZ(r)^{\prime}$ is a $k \times m$ random matrix; however, the forward-increment dyadic/uniform-grid probability limit does *not* exist for arbitrary processes $(X, Z)$ unless $Z$ is a semimartingale and $X$ is adapted (or lies in a finite-dimensional span of deterministic/smooth plus adapted processes). Specifically, on a filtered probability space $(\Omega, ℱ, (ℱ _ {r}) _ {0 \le r \le 1}, ℙ)$ where $Z(r) = B(r)$ is an $(ℱ _ {r})$-Brownian motion with covariance $\Sigma$ ($B(r) - B(s) \perp ℱ _ {s}$ for $r \gt s$) and $X$ is an $(ℱ _ {r})$-adapted càdlàg (or left-continuous) process satisfying $\int _ {0}^{1}𝔼\Vert X(r)\Vert^{2}\thinspace dr \lt \infty$, the Riemann-Itô sums $I _ {N} := \sum _ {i=0}^{N-1}X(i/N)(B((i+1)/N) - B(i/N))^{\prime}$ satisfy the Itô $L^{2}$-isometry $𝔼\Vert I _ {N} - I _ {M}\Vert _ {F}^{2} = \mathop{\mathrm{tr}}\nolimits(\Sigma)\int _ {0}^{1}𝔼\Vert X(\lfloor Nr \rfloor / N) - X(\lfloor Mr \rfloor / M)\Vert^{2}\thinspace dr \to 0$ as $N, M \to \infty$ (by dominated convergence from left-limits/a.e. continuity of càdlàg paths; see Chung and Williams (1990, Chapter 2), and cf. Davidson (1994, Lemma 30.9) for the density of simple integrands), so $I _ {N}$ converges in $L^{2}$—hence in probability—to a unique limit $\int _ {0}^{1}X\thinspace dB^{\prime}$ independent of the mesh sequence, with $𝔼[\int _ {0}^{1}X\thinspace dB^{\prime}] = 0$ and $𝔼[\mathop{\mathrm{vec}}\nolimits(\int _ {0}^{1}X\thinspace dB^{\prime})\mathop{\mathrm{vec}}\nolimits(\int _ {0}^{1}X\thinspace dB^{\prime})^{\prime}] = \Sigma \otimes \int _ {0}^{1}𝔼[X(r)X(r)^{\prime}]\thinspace dr$ (extending by localization to $\int _ {0}^{1}\Vert X(r)\Vert^{2}\thinspace dr \lt \infty$ a.s.). Evaluating $X$ at the left endpoint $i/N$ is critical: evaluating at the midpoint $(i + 1/2)/N$ (Stratonovich integral) or right endpoint $(i + 1)/N$ shifts the limit of $\int _ {0}^{1}W\thinspace dW$ by $+\frac{1}{2}$ or $+1$ because Brownian motion has nonzero quadratic variation $[W] _ {1} = 1$ on $[0, 1]$.

**Note.** Defines the Itô-type forward-increment stochastic integral $\int _ 0^1 X dZ' = \mathop{\mathrm{plim}}\nolimits _ {N \to \infty} \sum _ {i=0}^{N-1} X(i/N)(Z((i+1)/N) - Z(i/N))'$ of vector-valued $X(r)$ with respect to vector-valued $Z(r)$ over $[0, 1]$. Section 16.8 Stochastic Integrals. Source passage: Ch_16/Ch_16.md, lines 395-399; manuscript p. 559.

**Note (references).** (1) Chung, Kai Lai and Ruth J. Williams (1990): *Introduction to Stochastic Integration*, Second Edition, Birkhäuser. · [DOI 10.1007/978-1-4612-4480-6](https://doi.org/10.1007/978-1-4612-4480-6) · [ISBN 0-8176-3386-3](https://openlibrary.org/books/OL1849606M) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
