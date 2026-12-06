[Econometrics: records](../README.md) / [`ch20`](README.md)

### Definition (20.1 series least squares estimator)

**Depends on:** Definition (20.1 linear series regression model and projection approximation)

**Statement.**
The coefficient is typically ${ }^{2}$ estimated by least squares

$$
    \widehat{\beta} _ {K}=\left(\sum _ {i=1}^{n} X _ {K i} X _ {K i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {K i} Y _ {i}\right)=\left(𝑿 _ {K}^{\prime} 𝑿 _ {K}\right)^{-1}\left(𝑿 _ {K}^{\prime} 𝒀\right) . \qquad (20.5)
$$

The estimator for $m(x)$ is

$$
    \widehat{m} _ {K}(x)=X _ {K}(x)^{\prime} \widehat{\beta} _ {K} . \qquad (20.6)
$$

**Note (addendum).** Mathematical completion: For sample observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$, uniqueness of $\widehat{\beta} _ {K} = (𝑿 _ {K}^{\prime}𝑿 _ {K})^{-1}(𝑿 _ {K}^{\prime}𝒀)$ requires $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}) = K$ (necessitating $n \ge K$, and for univariate polynomial degree $p = K - 1$ at least $K$ distinct sample values $X _ {i}$ by Vandermonde nonsingularity). On the singular event $\lbrace\det(𝑿 _ {K}^{\prime}𝑿 _ {K}) = 0\rbrace$, the least-squares problem $\min _ {b \in ℝ^{K}}\Vert 𝒀 - 𝑿 _ {K}b\Vert _ {2}^{2}$ still admits the minimum-norm measurable solution $\widehat{\beta} _ {K} = (𝑿 _ {K}^{\prime}𝑿 _ {K})^{-}𝑿 _ {K}^{\prime}𝒀$ via the Moore-Penrose pseudoinverse, while under `Assumption 20.1` (`Theorem 20.5`) the event $\lbrace\lambda _ {\min}(n^{-1}𝑿 _ {K}^{\prime}𝑿 _ {K}) \gt 0\rbrace$ holds with probability approaching ${1}$ as $n \to \infty$.

**Note.** Defines the least squares coefficient estimator $\widehat{\beta} _ K$ in (20.5) using the stacked sample design matrix $𝑿 _ K$ and outcome vector $𝒀$, together with the plug-in series CEF estimator $\widehat{m} _ K(x) = X _ K(x)^{\prime} \widehat{\beta} _ K$ in (20.6). Section 20.1 Introduction. Source passage: Ch_20/Ch_20.md, lines 42-52; manuscript p. 708.
