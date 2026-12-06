[Econometrics: records](../README.md) / [`ch11`](README.md)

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
