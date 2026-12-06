[Econometrics: records](../README.md) / [`ch11`](../ch11.md) / part 4 of 6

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

---

### Theorem 11.7

**Depends on:** Definition (11.3 matrix least squares estimator with common regressors), Definition (11.11 reduced rank regression model), Theorem 3.2, Theorem A.1, Theorem A.5

**Regime.** i.i.d. normal reduced rank regression model (11.19) with e ~ N(0, Sigma), rank(B) = r < min(k, m), and nonsingular residual cross-product matrices.

**Delivers.** Closed-form generalized-eigenvector solution for the Gaussian MLE (G_hat_mle, A_hat_mle, C_hat_mle, Sigma_hat_mle, A_hat_perp) and maximized log-likelihood.

**Statement.**
**Theorem 11.7** The MLE for the reduced rank model (11.19) under $e \sim \mathrm{\nobreakspace N}(0, \Sigma)$ is given as follows. Let $\widetilde{𝒀}$ and $\widetilde{𝑿}$ be the residual matrices from multivariate regression of $𝒀$ and $𝑿$ on $𝒁$, respectively. Then $\widehat{𝑮} _ {\text {mle }}=\left\lbrace v _ {1}, \ldots, v _ {r}\right\rbrace$, the generalized eigenvectors of $\widetilde{𝑿}^{\prime} \widetilde{𝒀}\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}\right)^{-1} 𝒀^{\prime} \widetilde{𝑿}$ with respect to $\widetilde{𝑿}^{\prime} \widetilde{𝑿}$ corresponding to the $r$ largest eigenvalues $\widehat{\lambda} _ {j}$. $\widehat{𝑨} _ {\text {mle }}, \widehat{𝑪} _ {\text {mle }}$ and $\widehat{\Sigma} _ {\text {mle }}$ are obtained by the least squares regression

$$
    \begin{aligned}
    Y _ {i} & =\widehat{𝑨} _ {\mathrm{mle}} \widehat{𝑮} _ {\mathrm{mle}}^{\prime} X _ {i}+\widehat{𝑪} _ {\mathrm{mle}}^{\prime} Z _ {i}+\widehat{e} _ {i} \cr
    \widehat{\Sigma} _ {\mathrm{mle}} & =\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime} .
    \end{aligned}
$$

Let $\widetilde{𝑬}$ be the residual matrix from a multivariate regression of $𝒀$ on $𝑿$ and $𝒁$. Then $\widehat{𝑨} _ {\perp}$ equals the generalized eigenvectors of $\widetilde{𝑬}^{\prime} \widetilde{𝑬}$ with respect to $\widetilde{𝒀}^{\prime} \widetilde{𝒀}$ corresponding to the $m-r$ smallest eigenvalues. The maximized likelihood equals

$$
    \ell _ {n}=\frac{m}{2}(n \log (2 \pi)-1)-\frac{n}{2} \log \left(\mathop{\mathrm{det}}\nolimits\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}\right)\right)-\frac{n}{2} \sum _ {j=1}^{r} \log \left(1-\widehat{\lambda} _ {j}\right) .
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =𝑩^{\prime} X+𝑪^{\prime} Z+e  \qquad (11.19)\cr
    𝔼\left[e e^{\prime} \mid X, Z\right] & =\Sigma
    \end{aligned}
$$

**Proof.**
We discuss methods for estimation of $𝑮, 𝑨, \Sigma, 𝑪$, and $𝑨 _ {\perp}$. The standard approach is maximum likelihood under the assumption that $e \sim \mathrm{\nobreakspace N}(0, \Sigma)$. The log-likelihood function for the sample is

$$
    \begin{aligned}
    \ell _ {n}(𝑮, 𝑨, 𝑪, \Sigma) & =-\frac{n m}{2} \log (2 \pi)-\frac{n}{2} \log (\mathop{\mathrm{det}}\nolimits(\Sigma)) \cr
    & -\frac{1}{2} \sum _ {i=1}^{n}\left(Y _ {i}-𝑨 𝑮^{\prime} X _ {i}-𝑪^{\prime} Z _ {i}\right)^{\prime} \Sigma^{-1}\left(Y _ {i}-𝑨 𝑮^{\prime} X _ {i}-𝑪^{\prime} Z _ {i}\right) .
    \end{aligned}
$$

Anderson (1951) derived the MLE by imposing the constraint $𝑩 𝑨 _ {\perp}=0$ via the method of Lagrange multipliers. This turns out to be algebraically cumbersome.

Johansen (1995) instead proposed the following straightforward concentration method. Treating $𝑮$ as if it is known, maximize the log-likelihood with respect to the other parameters. Resubstituting these estimators we obtain the concentrated log-likelihood function with respect to $𝑮$. This can be maximized to find the MLE for $𝑮$. The other parameter estimators are then obtain by substitution. We now describe these steps in detail.

Given $𝑮$ the likelihood is a normal multivariate regression in the variables $𝑮^{\prime} X$ and $Z$, so the MLE for $𝑨, 𝑪$ and $\Sigma$ are least squares. In particular, using the Frisch-Waugh-Lovell residual regression formula we can write the estimators for $𝑨$ and $\Sigma$ as

$$
    \widehat{𝑨}(𝑮)=\left(\widetilde{𝒀}^{\prime} \widetilde{𝑿} 𝑮\right)\left(𝑮^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝑿} 𝑮\right)^{-1}
$$

and

$$
    \widehat{\Sigma}(𝑮)=\frac{1}{n}\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}-\widetilde{𝒀}^{\prime} \widetilde{𝑿} 𝑮\left(𝑮^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝑿} 𝑮\right)^{-1} 𝑮^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝒀}\right)
$$

where $\widetilde{𝒀}=𝒀-𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀$ and $\widetilde{𝑿}=𝑿-𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿$.

Substituting these estimators into the log-likelihood function we obtain the concentrated likelihood function, which is a function of $𝑮$ only.

$$
    \begin{aligned}
    \widetilde{\ell} _ {n}(𝑮) & =\ell _ {n}(𝑮, \widehat{𝑨}(𝑮), \widehat{𝑪}(𝑮), \widehat{\Sigma}(𝑮)) \cr
    & =\frac{m}{2}(n \log (2 \pi)-1)-\frac{n}{2} \log \left[\mathop{\mathrm{det}}\nolimits\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}-\widetilde{𝒀}^{\prime} \widetilde{𝑿} 𝑮\left(𝑮^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝑿} 𝑮\right)^{-1} 𝑮^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝒀}\right)\right] \cr
    & =\frac{m}{2}(n \log (2 \pi)-1)-\frac{n}{2} \log \left(\mathop{\mathrm{det}}\nolimits\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}\right)\right)-\frac{n}{2} \log \left[\frac{\mathop{\mathrm{det}}\nolimits\left(𝑮^{\prime}\left(\widetilde{𝑿}^{\prime} \widetilde{𝑿}-\widetilde{𝑿}^{\prime} \widetilde{𝒀}\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}\right)^{-1} 𝒀^{\prime} \widetilde{𝑿}\right) 𝑮\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑮^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝑿} 𝑮\right)}\right] .
    \end{aligned}
$$

The third equality uses Theorem A.1.8. The $\mathop{\mathrm{MLE}}\nolimits \widehat{𝑮}$ for $𝑮$ is the maximizer of $\widetilde{\ell} _ {n}(𝑮)$, or equivalently equals

$$
    \begin{aligned}
    \widehat{𝑮} & =\underset{𝑮}{\mathop{\mathrm{argmin}}\nolimits} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑮^{\prime}\left(\widetilde{𝑿}^{\prime} \widetilde{𝑿}-\widetilde{𝑿}^{\prime} \widetilde{𝒀}\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}\right)^{-1} 𝒀^{\prime} \widetilde{𝑿}\right) 𝑮\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑮^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝑿} 𝑮\right)}  \qquad (11.20)\cr
    & =\underset{𝑮}{\mathop{\mathrm{argmax}}\nolimits} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑮^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝒀}\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}\right)^{-1} 𝒀^{\prime} \widetilde{𝑿} 𝑮\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑮^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝑿} 𝑮\right)} \cr
    & =\left\lbrace v _ {1}, \ldots, v _ {r}\right\rbrace
    \end{aligned}
$$

which are the generalized eigenvectors of $\widetilde{𝑿}^{\prime} \widetilde{𝒀}\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}\right)^{-1} 𝒀^{\prime} \widetilde{𝑿}$ with respect to $\widetilde{𝑿}^{\prime} \widetilde{𝑿}$ corresponding to the $r$ largest generalized eigenvalues. (Generalized eigenvalues and eigenvectors are discussed in Section A.14.) The estimator satisfies the normalization $\widehat{𝑮}^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝑿} \widehat{𝑮}=𝑰 _ {r}$. Letting $v _ {j}^{\ast}$ denote the eigenvectors of (11.20) we can also express $\widehat{𝑮}=\left\lbrace v _ {m}^{\ast}, \ldots, v _ {m-r+1}^{\ast}\right\rbrace$.

This is computationally straightforward. In MATLAB, for example, the generalized eigenvalues and eigenvectors of a matrix $𝑨$ with respect to $𝑩$ are found using the command `eig(A,B)`.

Given $\widehat{𝑮}$, the MLE $\widehat{𝑨}, \widehat{𝑪}, \widehat{\Sigma}$ are found by least squares regression of $Y$ on $\widehat{𝑮}^{\prime} X$ and $Z$. In particular, $\widehat{𝑨}=\widehat{𝑮}^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝒀}$ because $\widehat{𝑮}^{\prime} \widetilde{𝑿}^{\prime} \widetilde{𝑿} \widehat{𝑮}=𝑰 _ {r}$.

We now discuss the estimator $\widehat{𝑨} _ {\perp}$ of $𝑨 _ {\perp}$. It turns out that

$$
    \begin{aligned}
    \widehat{𝑨} _ {\perp} & =\underset{𝑨}{\mathop{\mathrm{argmax}}\nolimits} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑨^{\prime}\left(\widetilde{𝒀}^{\prime} \tilde{𝒀}-\widetilde{𝒀}^{\prime} \tilde{𝑿}\left(\widetilde{𝑿}^{\prime} \tilde{𝑿}\right)^{-1} \widetilde{𝑿}^{\prime} \tilde{𝒀}\right) 𝑨\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑨^{\prime} \widetilde{𝒀}^{\prime} \tilde{𝒀} 𝑨\right)}  \qquad (11.21)\cr
    & =\left\lbrace w _ {1}, \ldots, w _ {m-r}\right\rbrace
    \end{aligned}
$$

the eigenvectors of $\widetilde{𝒀}^{\prime} \widetilde{𝒀}-\widetilde{𝒀}^{\prime} \widetilde{𝑿}\left(\widetilde{𝑿}^{\prime} \widetilde{𝑿}\right)^{-1} \widetilde{𝑿}^{\prime} \widetilde{𝒀}$ with respect to $\widetilde{𝒀}^{\prime} \widetilde{𝒀}$ associated with the largest $m-r$ eigenvalues.

By the dual eigenvalue relation (Theorem A.5), equations (11.20) and (11.21) have the same non-zero eigenvalues $\lambda _ {j}$ and the associated eigenvectors $v _ {j}^{\ast}$ and $w _ {j}$ satisfy the relationship

$$
    w _ {j}=\lambda _ {j}^{-1 / 2}\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}\right)^{-1} \widetilde{𝒀}^{\prime} \widetilde{𝑿} v _ {j}^{\ast} .
$$

Letting $\Lambda=\mathop{\mathrm{diag}}\nolimits\left\lbrace\lambda _ {m}, \ldots, \lambda _ {m-r+1}\right\rbrace$ this implies

$$
    \left\lbrace w _ {m}, \ldots, w _ {m-r+1}\right\rbrace=\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}\right)^{-1} \widetilde{𝒀}^{\prime} \widetilde{𝑿}\left\lbrace v _ {m}^{\ast}, \ldots, v _ {m-r+1}^{\ast}\right\rbrace \Lambda=\left(\widetilde{𝒀}^{\prime} \widetilde{𝒀}\right)^{-1} \widehat{𝑨} \Lambda .
$$

The second equality holds because $\widehat{𝑮}=\left\lbrace v _ {m}^{\ast}, \ldots, v _ {m-r+1}^{\ast}\right\rbrace$ and $\widehat{𝑨}=\widetilde{𝒀}^{\prime} \widetilde{𝑿} \widehat{𝑮}$. Since the eigenvectors $w _ {j}$ satisfy the orthogonality property $w _ {j}^{\prime} \widetilde{𝒀}^{\prime} \widetilde{𝒀} w _ {\ell}=0$ for $j \neq \ell$, it follows that

$$
    0=\widehat{𝑨} _ {\perp}^{\prime} \tilde{𝒀}^{\prime} \widetilde{𝒀}\left\lbrace w _ {m}, \ldots, w _ {m-r+1}\right\rbrace=\widehat{𝑨} _ {\perp}^{\prime} \widehat{𝑨} \Lambda .
$$

Since ${\Lambda\gt0}$ we conclude that $\widehat{𝑨} _ {\perp}^{\prime} \widehat{𝑨}=0$ as desired.

The solution $\widehat{𝑨} _ {\perp}$ in (11.21) can be represented several ways. One which is computationally convenient is to observe that

$$
    \widetilde{𝒀}^{\prime} \widetilde{𝒀}-\widetilde{𝒀}^{\prime} \widetilde{𝑿}\left(\widetilde{𝑿}^{\prime} \widetilde{𝑿}\right)^{-1} \widetilde{𝒀}^{\prime} \widetilde{𝑿}=𝒀^{\prime} 𝑴 _ {𝑿, 𝒁} 𝒀=\widetilde{𝑬}^{\prime} \widetilde{𝑬}
$$

where $𝑴 _ {𝑿, 𝒁}=𝑰 _ {n}-(𝑿, 𝒁)\left((𝑿, 𝒁)^{\prime}(𝑿, 𝒁)\right)^{-1}(𝑿, 𝒁)^{\prime}$ and $\widetilde{𝑬}=𝑴 _ {𝑿, 𝒁} 𝒀$ is the residual matrix from the unrestricted multivariate least squares regression of $𝒀$ on $𝑿$ and $𝒁$. The first equality follows by the Frisch-Waugh-Lovell theorem. This shows that $\widehat{𝑨} _ {\perp}$ are the generalized eigenvectors of $\widetilde{𝑬}^{\prime} \widetilde{𝑬}$ with respect to $\widetilde{𝒀}^{\prime} \widetilde{𝒀}$ corresponding to the $m-r$ largest eigenvalues. In MATLAB, for example, these can be computed using the `eig(A,B)` command.

Another representation is to write $𝑴 _ {𝒁}=𝑰 _ {n}-𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}$ so that

$$
    \widehat{𝑨} _ {\perp}=\underset{𝑨}{\mathop{\mathrm{argmax}}\nolimits} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑨^{\prime} 𝒀^{\prime} 𝑴 _ {𝑿, 𝒁} 𝒀 𝑨\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑨^{\prime} 𝒀^{\prime} 𝑴 _ {𝒁} 𝒀 𝑨\right)}=\underset{𝑨}{\mathop{\mathrm{argmin}}\nolimits} \frac{\mathop{\mathrm{det}}\nolimits\left(𝑨^{\prime} 𝒀^{\prime} 𝑴 _ {𝒁} 𝒀 𝑨\right)}{\mathop{\mathrm{det}}\nolimits\left(𝑨^{\prime} 𝒀^{\prime} 𝑴 _ {𝑿, 𝒁} 𝒀 𝑨\right)} .
$$

We summarize our findings.

**Note (printed slip).** Theorem 11.7 states that $\widehat{𝑨} _ {\perp}$ corresponds to the $m-r$ smallest eigenvalues of $\widetilde{𝑬}^{\prime}\widetilde{𝑬}$ with respect to $\widetilde{𝒀}^{\prime}\widetilde{𝒀}$; read $\text{'}m-r$ largest eigenvalues', matching (11.21) and the preceding derivation (since $\widetilde{𝑬}^{\prime}\widetilde{𝑬}$ has generalized eigenvalues $1-\widehat{\lambda} _ {j}$).

**Note (printed slip).** In both the concentrated log-likelihood $\widetilde{\ell} _ {n}(𝑮)$ and the maximized log-likelihood $\ell _ {n}$, the leading constant is printed as $\frac{m}{2}(n\log(2\pi)-1)$; read $-\frac{nm}{2}(\log(2\pi)-\log n+1)$ (since $\det(\widehat{\Sigma}(𝑮))=n^{-m}\det(n\widehat{\Sigma}(𝑮))$ and the concentrated quadratic form sums to $-\frac{nm}{2}$).

**Note (printed slip).** In the proof, $\widehat{𝑮}=\lbrace v _ {m}^{\ast},\ldots,v _ {m-r+1}^{\ast}\rbrace$ uses dimension $m$ instead of $k$ (the generalized eigenproblem (11.20) is $k\times k$), $\widehat{𝑨}=\widehat{𝑮}^{\prime}\widetilde{𝑿}^{\prime}\widetilde{𝒀}$ is transposed relative to the $m\times r$ matrix $\widehat{𝑨}=\widetilde{𝒀}^{\prime}\widetilde{𝑿}\widehat{𝑮}$, and $\widetilde{𝒀}^{\prime}\widetilde{𝑿}(\widetilde{𝑿}^{\prime}\widetilde{𝑿})^{-1}\widetilde{𝒀}^{\prime}\widetilde{𝑿}$ has its final factor transposed instead of $\widetilde{𝑿}^{\prime}\widetilde{𝒀}$.

**Note (addendum).** Mathematical completion (exact sample-rank hypotheses and generalized-eigenvalue proof details): Assume $1 \le r \lt \min(k, m)$, $n \ge m + k + \ell$, $\mathop{\mathrm{rank}}\nolimits([𝑿, 𝒁]) = k + \ell$ (so $𝒁^{\prime}𝒁 \gt 0$ and, since full column rank of $[𝑿, 𝒁]$ implies that the residualized regressor matrix $\widetilde{𝑿} = 𝑴 _ {𝒁}𝑿$ has full column rank $k$, its Gram matrix satisfies $\widetilde{𝑿}^{\prime}\widetilde{𝑿} \gt 0$), and $\widetilde{𝑬}^{\prime}\widetilde{𝑬} = 𝒀^{\prime}𝑴 _ {𝑿,𝒁}𝒀 \gt 0$ (which implies $\widetilde{𝒀}^{\prime}\widetilde{𝒀} = \widetilde{𝑬}^{\prime}\widetilde{𝑬} + \widetilde{𝒀}^{\prime}\widetilde{𝑿}(\widetilde{𝑿}^{\prime}\widetilde{𝑿})^{-1}\widetilde{𝑿}^{\prime}\widetilde{𝒀} \ge \widetilde{𝑬}^{\prime}\widetilde{𝑬} \gt 0$ and holds with probability ${1}$ when $e _ {i} \mid (X _ {i}, Z _ {i}) \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N} _ {m}(0, \Sigma)$ with ${\Sigma \gt 0}$ and $n \ge m + k + \ell$; if $n \lt m + k + \ell$, $\det(\widetilde{𝑬}^{\prime}\widetilde{𝑬}) = 0$ can produce $\widehat{\lambda} _ {1} = 1$ and $\ell _ {n} = +\infty$; note also that $𝒀^{\prime}\widetilde{𝑿} = 𝒀^{\prime}𝑴 _ {𝒁}𝑿 = \widetilde{𝒀}^{\prime}\widetilde{𝑿}$ by idempotence of $𝑴 _ {𝒁}$). Set $𝑺 _ {XX} := \frac{1}{n}\widetilde{𝑿}^{\prime}\widetilde{𝑿} \gt 0$, $𝑺 _ {YY} := \frac{1}{n}\widetilde{𝒀}^{\prime}\widetilde{𝒀} \gt 0$, $𝑺 _ {XY} := \frac{1}{n}\widetilde{𝑿}^{\prime}\widetilde{𝒀}$, and $𝑲 := 𝑺 _ {XX}^{-1/2}𝑺 _ {XY}𝑺 _ {YY}^{-1}𝑺 _ {YX}𝑺 _ {XX}^{-1/2} \ge 0$. By `Theorem A.1` part 8, $\det(\frac{1}{n}\widetilde{𝑬}^{\prime}\widetilde{𝑬}) = \det(𝑺 _ {YY})\det(𝑰 _ {k} - 𝑲) \gt 0$; since also $𝑲 \le 𝑰 _ {k}$ (the Schur complement $𝑺 _ {X X} - 𝑺 _ {X Y}𝑺 _ {Y Y}^{-1}𝑺 _ {Y X}$ of the positive semidefinite Gram matrix of $[\widetilde{𝑿}, \widetilde{𝒀}]$ is positive semidefinite), no eigenvalue of $𝑲$ equals ${1}$, so $𝑰 _ {k} - 𝑲 \gt 0$ and the ordered generalized eigenvalues of $𝑺 _ {X Y}𝑺 _ {Y Y}^{-1}𝑺 _ {Y X}$ with respect to $𝑺 _ {X X}$ satisfy $1 \gt \widehat{\lambda} _ {1} \ge \dots \ge \widehat{\lambda} _ {k} \ge 0$ (with $\widehat{\lambda} _ {j} = 0$ for $j \gt \min(k, m){}$). Minimizing the determinant ratio in the first line of (11.20) over full-column-rank $𝑮 \in ℝ^{k \times r}$ substitutes $𝑼 := 𝑺 _ {XX}^{1/2}𝑮(𝑮^{\prime}𝑺 _ {XX}𝑮)^{-1/2}$ ($𝑼^{\prime}𝑼 = 𝑰 _ {r}$) to minimize $\det(𝑼^{\prime}(𝑰 _ {k} - 𝑲)𝑼)$, which by Magnus and Neudecker (2019, Theorem 11.15) (see also Anderson (1951), Johansen (1995, Theorem 6.1), and Lutkepohl (2005, Proposition A.7)) equals $\prod _ {j=1}^{r}(1 - \widehat{\lambda} _ {j})$ attained at $\widehat{𝑮} _ {\mathrm{mle}} = [v _ {1}, \dots, v _ {r}]$ (uniquely up to right-multiplication by $\mathrm{GL} _ {r}(ℝ)$ when $\widehat{\lambda} _ {r} \gt \widehat{\lambda} _ {r+1}$). Note that the second line of (11.20) (`argmax` of $\det(𝑮^{\prime}𝑺 _ {XY}𝑺 _ {YY}^{-1}𝑺 _ {YX}𝑮)/\det(𝑮^{\prime}𝑺 _ {XX}𝑮){}$) and the proof's division by $\Lambda$ in the orthogonality step additionally require $\widehat{\lambda} _ {r} \gt 0$, whereas the conclusion $\widehat{𝑨} _ {\perp}^{\prime}\widehat{𝑨} = 0$ for separately computed eigenvectors needs the eigengap $\widehat{\lambda} _ {r} \gt \widehat{\lambda} _ {r+1}$ rather than $\widehat{\lambda} _ {r} \gt 0$: with $𝑺 _ {X X} = 𝑺 _ {Y Y} = 𝑰 _ {2}$, $𝑺 _ {Y X} = 2^{-1/2}𝑰 _ {2}$ and $r = 1$, $\widehat{\lambda} _ {1} = \widehat{\lambda} _ {2} = 1/2$ and the admissible choice $\widehat{𝑮} = \widehat{𝑨} _ {\perp} = e _ {1}$ gives $\widehat{𝑨} _ {\perp}^{\prime}\widehat{𝑨} \ne 0$, while if $\widehat{\lambda} _ {r} = 0$ the columns of $\widehat{𝑨}$ with $\widehat{\lambda} _ {j} = 0$ vanish and orthogonality still holds (if $\widehat{\lambda} _ {r} = 0$, the `argmax` numerator vanishes identically while the first line of (11.20) remains valid; also in the dual eigenvector display $[w _ {m}, \dots, w _ {m-r+1}] = (\widetilde{𝒀}^{\prime}\widetilde{𝒀})^{-1}\widehat{𝑨}\Lambda$, read $\Lambda^{-1/2}$ on the right-hand side since $w _ {\ell} = \lambda _ {\ell}^{-1/2}(\widetilde{𝒀}^{\prime}\widetilde{𝒀})^{-1}\widetilde{𝒀}^{\prime}\widetilde{𝑿}v _ {\ell}^{\ast}$, which remains nonsingular whenever $\widehat{\lambda} _ {r} \gt 0$).

**Note.** Section 11.11 derives Theorem 11.7 in the preceding pages via Johansen's (1995) concentration argument, using Frisch-Waugh-Lovell residualization, partitioned determinant factorization (Theorem A.1.8), generalized Rayleigh-quotient extrema (Appendix A.14-A.15), and the dual eigenvalue relation (Theorem A.5). An R package for reduced rank regression noted by the text is "RRR"; in MATLAB, generalized eigenvectors are computed with eig(A,B). Section 11.11 Reduced Rank Regression. Source passage: Ch_11/Ch_11.md, lines 759-772; proof lines 659-757; manuscript p. 320.

**Note (references).** (1) Anderson, Theodore W. (1951): “Estimating linear restrictions on regression coefficients for multivariate normal distributions,” *Annals of Mathematical Statistics*, 22, 327-351. · [DOI 10.1214/aoms/1177729580](https://doi.org/10.1214/aoms/1177729580) (2) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (4) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L897-L1444)

---

### Definition 11.1

**Depends on:** none

**Statement.**
**Definition 11.1** Let $X$ be a $k \times 1$ random vector.
The **first principal component** is $U _ {1}=h _ {1}^{\prime} X$ where $h _ {1}$ satisfies

$$
    h _ {1}=\underset{h^{\prime} h=1}{\mathop{\mathrm{argmax}}\nolimits} \quad \mathop{\mathrm{var}}\nolimits\left[h^{\prime} X\right] .
$$

The **second principal component** is $U _ {2}=h _ {2}^{\prime} X$ where

$$
    h _ {2}=\underset{h^{\prime} h=1, h^{\prime} h _ {1}=0}{\mathop{\mathrm{argmax}}\nolimits} \mathop{\mathrm{var}}\nolimits\left[h^{\prime} X\right] .
$$

In general, the $j^{t h}$ **principal component** is $U _ {j}=h _ {j}^{\prime} X$ where

$$
    h _ {j}=\underset{h^{\prime} h=1, h^{\prime} h _ {1}=0, \ldots, h^{\prime} h _ {j-1}=0}{\mathop{\mathrm{argmax}}\nolimits} \mathop{\mathrm{var}}\nolimits\left[h^{\prime} X\right] .
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\mathop{\mathrm{var}}\nolimits[h^{\prime}X] = h^{\prime}\Sigma h$ requires $𝔼\Vert X\Vert^{2} \lt \infty$ ($\Sigma := \mathop{\mathrm{var}}\nolimits[X] \ge 0$). Because $h \mapsto h^{\prime}\Sigma h$ is continuous and the constrained unit sphere $S _ {j} := \lbrace h \in ℝ^{k} : h^{\prime}h = 1,\thinspace h^{\prime}h _ {1} = \dots = h^{\prime}h _ {j-1} = 0\rbrace$ is nonempty and compact for every $1 \le j \le k$, a maximizer $h _ {j} \in S _ {j}$ always exists by the Weierstrass Extreme Value Theorem, but $\mathop{\mathrm{argmax}}\nolimits$ is set-valued rather than a unique vector: even when all eigenvalues of $\Sigma$ are distinct, $\pm h _ {j}$ achieve the exact same variance, and if an eigenvalue has multiplicity $m \gt 1$, any orthonormal basis of its eigenspace yields valid principal-component weight vectors.

**Note.** Section 11.12 Principal Component Analysis. Source passage: Ch_11/Ch_11.md, lines 782-799; manuscript p. 321.

---

### Theorem 11.8

**Depends on:** Definition 11.1

**Regime.** k x 1 random vector X with finite covariance matrix Sigma = var[X].

**Delivers.** Identification of the j-th principal component weight vector h_j as the eigenvector of Sigma associated with its j-th ordered eigenvalue lambda_j.

**Statement.**
**Theorem 11.8** The principal components of $X$ are $U _ {j}=h _ {j}^{\prime} X$, where $h _ {j}$ is the eigenvector of $\Sigma$ associated with the $j^{t h}$ ordered eigenvalue $\lambda _ {j}$ of $\Sigma$.

**Proof.**
The principal components of $X$ are linear combinations $h^{\prime} X$ ranked by contribution to variance. By the properties of quadratic forms (Section A.15) the weight vectors $h _ {j}$ are the eigenvectors of $\Sigma=\mathop{\mathrm{var}}\nolimits[X]$.

**Note (addendum).** Mathematical completion (complete inductive spectral proof): Assume $𝔼\Vert X\Vert^{2} \lt \infty$ so $\Sigma := \mathop{\mathrm{var}}\nolimits[X] \in ℝ^{k \times k}$ is finite, real symmetric, and positive semidefinite with ordered eigenvalues $\lambda _ {1} \ge \lambda _ {2} \ge \dots \ge \lambda _ {k} \ge 0$ (`Theorem A.3`). *Proof* (cf. Horn and Johnson (2012, Theorem 4.2.2) and Magnus and Neudecker (2019, Theorem 17.2)): Proceed by induction on $j \in \lbrace1, \dots, k\rbrace$. Suppose orthonormal vectors $h _ {1}, \dots, h _ {j-1}$ have been chosen with $\Sigma h _ {\ell} = \lambda _ {\ell}h _ {\ell}$ for $1 \le \ell \lt j$ (vacuous at $j = 1$). Because $\Sigma$ is symmetric, the $(k - j + 1)$-dimensional orthogonal complement $𝒱 _ {j} := \mathop{\mathrm{span}}\nolimits\lbrace h _ {1}, \dots, h _ {j-1}\rbrace^{\perp}$ is $\Sigma$-invariant ($v \in 𝒱 _ {j} \implies h _ {\ell}^{\prime}(\Sigma v) = (\Sigma h _ {\ell})^{\prime}v = \lambda _ {\ell}h _ {\ell}^{\prime}v = 0$ for $\ell \lt j$), so applying `Theorem A.3` to $\Sigma\vert _ {𝒱 _ {j}}$ extends $\lbrace h _ {1}, \dots, h _ {j-1}\rbrace$ by an orthonormal eigenbasis $\lbrace q _ {j}, \dots, q _ {k}\rbrace$ of $𝒱 _ {j}$ satisfying $\Sigma q _ {\ell} = \lambda _ {\ell}q _ {\ell}$ ($j \le \ell \le k$). Every feasible $h \in ℝ^{k}$ with $h^{\prime}h = 1$ and $h^{\prime}h _ {1} = \dots = h^{\prime}h _ {j-1} = 0$ expands uniquely as $h = \sum _ {\ell=j}^{k}c _ {\ell}q _ {\ell}$ with $\sum _ {\ell=j}^{k}c _ {\ell}^{2} = 1$, giving $\mathop{\mathrm{var}}\nolimits[h^{\prime}X] = h^{\prime}\Sigma h = \sum _ {\ell=j}^{k}\lambda _ {\ell}c _ {\ell}^{2} \le \lambda _ {j}\sum _ {\ell=j}^{k}c _ {\ell}^{2} = \lambda _ {j}$, with equality attained at $h _ {j} = q _ {j}$ (and uniquely up to sign $\pm q _ {j}$ if and only if $\lambda _ {j} \gt \lambda _ {j+1}$ when $j \lt k$).

**Note.** The paragraph immediately preceding Theorem 11.8 deduces the eigenvector characterization from the extrema of quadratic forms in Appendix A.15. Section 11.12 Principal Component Analysis. Source passage: Ch_11/Ch_11.md, lines 803-803; proof lines 801-801; manuscript p. 321.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L1448-L1562). Also: [`theorem_11_8_eq_case_unique_sign`](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L1564-L1649)

---

### Result (11.12 covariance matrix and variance shares of principal components)

**Depends on:** Definition 11.1, Theorem 11.8, Theorem A.3

**Regime.** k x 1 random vector X with symmetric positive semi-definite covariance matrix Sigma = H D H', ordered eigenvalues d_1 >= ... >= d_k >= 0.

**Delivers.** Diagonal covariance var[U] = D (mutual uncorrelatedness of principal components), var[U_j] = d_j, and variance share d_j / tr(Sigma).

**Statement.**
This shows that $\mathop{\mathrm{var}}\nolimits\left[U _ {j}\right]=d _ {j}$ and the principal components are mutually uncorrelated. The relative variance contribution of the $j^{t h}$ principal component is $d _ {j} / \mathop{\mathrm{tr}}\nolimits(\Sigma)$.

**Proof.**
Another way to see the PCA construction is as follows. Since $\Sigma$ is symmetric the spectral decomposition (Theorem A.3) states that $\Sigma=𝑯 𝑫 𝑯^{\prime}$ where $𝑯=\left[h _ {1}, \ldots, h _ {k}\right]$ and $𝑫=\mathop{\mathrm{diag}}\nolimits\left(d _ {1}, \ldots, d _ {k}\right)$ are the eigenvectors and eigenvalues of $\Sigma$. Since $\Sigma$ is positive semi-definite the eigenvalues are real, non-negative, and ordered $d _ {1} \geq d _ {2} \geq \cdots \geq d _ {k}$. Let $U=\left(U _ {1}, \ldots, U _ {k}\right)$ be the principal components of $X$. By Theorem 11.8, $U=𝑯^{\prime} X$. The covariance matrix of $U$ is

$$
    \mathop{\mathrm{var}}\nolimits[U]=\mathop{\mathrm{var}}\nolimits\left[𝑯^{\prime} X\right]=𝑯^{\prime} \Sigma 𝑯=𝑫
$$

which is diagonal.

**Note (addendum).** Mathematical completion: Assume $𝔼\Vert X\Vert^{2} \lt \infty$, write the column vector of principal components as $U = (U _ {1}, \dots, U _ {k})^{\prime} = 𝑯^{\prime}X \in ℝ^{k}$ (supplying the transpose omitted on $(U _ {1}, \dots, U _ {k})$ in the proof), and for the relative variance contribution $d _ {j}/\mathop{\mathrm{tr}}\nolimits(\Sigma)$ additionally assume $\mathop{\mathrm{tr}}\nolimits(\Sigma) = \sum _ {\ell=1}^{k}\mathop{\mathrm{var}}\nolimits[X _ {\ell}] \gt 0$, i.e., $X$ is not degenerate at a deterministic constant $ℙ$-a.s. (if $X = \mu$ a.s., $\Sigma = 0$ and ${0}/0$ is undefined). Using cyclic invariance of the trace (`Result (A.5 trace of a matrix product)`) and $𝑯^{\prime}𝑯 = 𝑰 _ {k}$, $\mathop{\mathrm{tr}}\nolimits(\Sigma) = \mathop{\mathrm{tr}}\nolimits(𝑯𝑫𝑯^{\prime}) = \mathop{\mathrm{tr}}\nolimits(𝑫𝑯^{\prime}𝑯) = \mathop{\mathrm{tr}}\nolimits(𝑫) = \sum _ {j=1}^{k}d _ {j} = \sum _ {j=1}^{k}\mathop{\mathrm{var}}\nolimits[U _ {j}]$, so $d _ {j}/\mathop{\mathrm{tr}}\nolimits(\Sigma) \in [0, 1]$ and $\sum _ {j=1}^{k}d _ {j}/\mathop{\mathrm{tr}}\nolimits(\Sigma) = 1$.

**Note.** Section 11.12 applies the spectral decomposition Sigma = H D H' immediately before stating var[U_j] = d_j and the variance share. Here d_1 >= ... >= d_k denote the ordered eigenvalues of Sigma (written lambda_j in Theorem 11.8) and U = (U_1, ..., U_k)' = H'X. Section 11.12 Principal Component Analysis. Source passage: Ch_11/Ch_11.md, lines 812-812; proof lines 805-811; manuscript p. 321.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L1651-L1722)

---

### Definition (11.12 sample principal components)

**Depends on:** Definition 11.1

**Statement.**
Principal components are sensitive to the scaling of $X$. Consequently, it is recommended to first scale each element of $X$ to have mean zero and unit variance. In this case $\Sigma$ is a correlation matrix.

The sample principal components are obtained by replacing the unknowns by sample estimators. Let $\widehat{\Sigma}$ be the sample covariance or correlation matrix and $\widehat{h} _ {1}, \widehat{h} _ {2}, \ldots, \widehat{h} _ {k}$ its ordered eigenvectors. The sample principal components are $\widehat{h} _ {j}^{\prime} X _ {i}$.

**Note (addendum).** Mathematical completion: Standardizing $X$ to correlation scale requires strictly positive population variances $\mathop{\mathrm{var}}\nolimits[X _ {j}] \gt 0$ and strictly positive sample variances $\widehat{s} _ {j}^{2} := \frac{1}{n}\sum _ {i=1}^{n}(X _ {ji} - \bar{X} _ {j})^{2} \gt 0$ for every coordinate $j = 1, \dots, k$ (ruling out constant variables in sample), and sample principal component scores are evaluated on centered (or standardized) observations $\widehat{U} _ {ji} = \widehat{h} _ {j}^{\prime}(X _ {i} - \bar{X})$. Under i.i.d. sampling with $𝔼\Vert X _ {i}\Vert^{2} \lt \infty$ (and $\mathop{\mathrm{var}}\nolimits[X _ {j}] \gt 0$ on correlation scale), $\widehat{\Sigma} \xrightarrow{p} \Sigma$ by `Theorem 6.2` and `Theorem 6.6`, so Weyl's perturbation inequality (Horn and Johnson (2012, Corollary 4.3.15)) yields $\vert\widehat{d} _ {j} - d _ {j}\vert \le \Vert\widehat{\Sigma} - \Sigma\Vert \xrightarrow{p} 0$ for all $j$, whereas consistency of an individual sample eigenvector $\widehat{h} _ {j}$ (up to sign ${\pm 1}$) additionally requires eigenvalue simplicity $d _ {j-1} \gt d _ {j} \gt d _ {j+1}$.

**Note.** In Stata, PCA is implemented with the pca command (which normalizes observations to correlation scale by default); in R, prcomp or princomp compute PCA (unscaled covariance matrix by default). Section 11.12 Principal Component Analysis. Source passage: Ch_11/Ch_11.md, lines 814-816; manuscript p. 321.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

[Previous part](part_03.md) · [Next part](part_05.md)
