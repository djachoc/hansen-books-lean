[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.2 mis-specification and pseudo-true value)

**Depends on:** Definition (23.2 correct specification and point identification), Definition (23.2 expected squared error)

**Statement.**
The regression model is **mis-specified** if there is no $\theta$ such that $m(x, \theta)=𝔼[Y \mid X=x]$. In this case we define the **pseudo-true value** $\theta _ {0}$ as the best-fitting parameter (23.5). It is difficult to give general conditions under which the solution is unique. Hence identification of the pseudo-true value under mis-specification is typically assumed rather than deduced.

**Referenced equations:**

$$
    \theta _ {0}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} S(\theta) \qquad (23.5)
$$

**Note (addendum).** Mathematical completion: Let $\mu(X) := 𝔼[Y \mid X]$ and $\eta := Y - \mu(X)$ ($𝔼[\eta \mid X] = 0$, $𝔼[\eta^{2}] \lt \infty$ under $𝔼[Y^{2}] \lt \infty$). For every $\theta \in \Theta$ with $𝔼[m(X, \theta)^{2}] \lt \infty$, `Theorem 2.2` and `Theorem 2.3` give $𝔼[\eta(\mu(X) - m(X, \theta))] = 0$, hence $S(\theta) = 𝔼[\eta^{2}] + 𝔼[(\mu(X) - m(X, \theta))^{2}]$: a pseudo-true parameter $\theta _ {0}$ is therefore a metric $L^{2}(P _ {X})$-projection of $\mu$ onto the nonlinear manifold $ℳ := \lbrace m(\cdot, \theta) : \theta \in \Theta\rbrace \subset L^{2}(P _ {X})$. Existence of at least one minimizer holds when $\Theta$ is nonempty compact and $\theta \mapsto m(X, \theta)$ is a.s. continuous with $\sup _ {\theta \in \Theta}\vert m(X, \theta)\vert \in L^{2}(P)$, whereas uniqueness fails generically because $ℳ$ is non-convex—even if $\theta \mapsto m(\cdot, \theta)$ is injective: for $X \in \lbrace1, 2\rbrace$ with $ℙ[X = 1] = ℙ[X = 2] = 1/2$, $\Theta = [0, \pi/2]$, $m(x, \theta) = (\cos\theta)\mathbb{1}\lbrace x = 1\rbrace + (\sin\theta)\mathbb{1}\lbrace x = 2\rbrace$, and true CEF ${\mu \equiv 0}$, $S(\theta) = 𝔼[\eta^{2}] + \frac{1}{2}(\cos^{2}\theta + \sin^{2}\theta) = 𝔼[\eta^{2}] + \frac{1}{2}$ is constant across $\Theta$, so every $\theta \in [0, \pi/2]$ minimizes $S(\theta)$. Moreover, at an interior pseudo-true $\theta _ {0}$ with $e := Y - m(X, \theta _ {0})$, only the first-order orthogonality $𝔼[m _ {\theta}(X, \theta _ {0})e] = 0$ holds, not $𝔼[e \mid X] = 0$.

**Note.** Section 23.2 Identification. Source passage: Ch_23/Ch_23.md, lines 94-94; manuscript p. 774.
