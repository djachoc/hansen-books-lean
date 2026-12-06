[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.11 reduced rank regression model)

**Depends on:** Definition (11.2 multivariate regression with common regressors)

**Statement.**
The unrestricted model is

$$
    \begin{aligned}
    Y & =𝑩^{\prime} X+𝑪^{\prime} Z+e  \qquad (11.19)\cr
    𝔼\left[e e^{\prime} \mid X, Z\right] & =\Sigma
    \end{aligned}
$$

where $𝑩$ is $k \times m, 𝑪$ is $\ell \times m, Y \in ℝ^{m}, X \in ℝ^{k}$, and $Z \in ℝ^{\ell}$. We separate the regressors as $X$ and $Z$ because the coefficient matrix $𝑩$ will be restricted while $𝑪$ will be unrestricted.

The matrix $𝑩$ is full rank if

$$
    \mathop{\mathrm{rank}}\nolimits(𝑩)=\min (k, m) .
$$

The reduced rank restriction is $\mathop{\mathrm{rank}}\nolimits(𝑩)=r\lt\min (k, m)$ for some known $r$.

The reduced rank restriction implies that we can write the coefficient matrix $𝑩$ in the factored form $𝑩=𝑮 𝑨^{\prime}$ where $𝑨$ is $m \times r$ and $𝑮$ is $k \times r$. This representation is not unique as we can replace $𝑮$ with $𝑮 𝑸$ and $𝑨$ with $𝑨 𝑸^{-1\prime}$ for any invertible $𝑸$ and the same relation holds. Identification therefore requires a normalization of the coefficients. A conventional normalization is $𝑮^{\prime} 𝑫 𝑮=𝑰 _ {r}$ for given $𝑫$.

Equivalently, the reduced rank restriction can be imposed by requiring that $𝑩$ satisfy the restriction $𝑩 𝑨 _ {\perp}=𝑮 𝑨^{\prime} 𝑨 _ {\perp}=0$ for some $m \times(m-r)$ coefficient matrix $𝑨 _ {\perp}$. Since $𝑮$ is full rank this requires that $𝑨^{\prime} 𝑨 _ {\perp}=0$, hence $𝑨 _ {\perp}$ is the orthogonal complement of $𝑨$. Note that $𝑨 _ {\perp}$ is not unique as it can be replaced by $𝑨 _ {\perp} 𝑸$ for any $(m-r) \times(m-r)$ invertible $𝑸$. Thus if $𝑨 _ {\perp}$ is to be estimated it requires a normalization.

**Note (addendum).** Mathematical completion: For $1 \le r \lt \min(k, m)$, the factorization $𝑩 = 𝑮𝑨^{\prime}$ ($𝑮 \in ℝ^{k \times r}$, $𝑨 \in ℝ^{m \times r}$) satisfies $\mathop{\mathrm{rank}}\nolimits(𝑩) = r$ if and only if $\mathop{\mathrm{rank}}\nolimits(𝑮) = \mathop{\mathrm{rank}}\nolimits(𝑨) = r$; geometrically, $\lbrace 𝑩 \in ℝ^{k \times m} : \mathop{\mathrm{rank}}\nolimits(𝑩) = r\rbrace$ is a smooth manifold of dimension $r(k + m - r)$, imposing $(k - r)(m - r)$ independent restrictions relative to the $k m$ unrestricted parameters. Note that for $r \ge 2$ and $𝑫 \gt 0$, the quadratic normalization $𝑮^{\prime}𝑫𝑮 = 𝑰 _ {r}$ imposes $r(r + 1)/2$ symmetric constraints out of the $r^{2}$ parameters of $\mathrm{GL} _ {r}(ℝ)$, leaving an orthogonal rotation indeterminacy $(𝑮𝑼, 𝑨𝑼)$ for $𝑼 \in O(r)$ ($r(r - 1)/2$ degrees of freedom; and sign flips ${\pm 1}$ for $r = 1$): full point identification of $(𝑮, 𝑨)$ requires an additional $r(r - 1)/2$ restrictions (plus sign conventions), such as canonical-correlation ordering with distinct eigenvalues or Johansen's cointegration normalization $𝑮 = [𝑰 _ {r}, 𝑮 _ {2}^{\prime}]^{\prime}$ when the top $r \times r$ block of $𝑮$ is invertible (Johansen (1995, Chapter 6); Lutkepohl (2005, Section 7.2)).

**Note.** Section 11.11 Reduced Rank Regression. Source passage: Ch_11/Ch_11.md, lines 636-657; manuscript p. 317.

**Note (references).** (1) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (2) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)
