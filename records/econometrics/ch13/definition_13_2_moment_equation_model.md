[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.2 moment equation model)

**Depends on:** none

**Statement.**
All of the models that have been introduced so far can be written as **moment equation models** where the population parameters solve a system of moment equations. Moment equation models are broader than the models so far considered and understanding their common structure opens up straightforward techniques to handle new econometric models.

Moment equation models take the following form. Let $g _ {i}(\beta)$ be a known ${\ell \times 1}$ function of the $i^{t h}$ observation and a $k \times 1$ parameter $\beta$. A moment equation model is summarized by the moment equations

$$
    𝔼\left[g _ {i}(\beta)\right]=0 \qquad (13.1)
$$

and a parameter space $\beta \in B$. For example, in the instrumental variables model $g _ {i}(\beta)=Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)$.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$ with observation vector $W _ {i} \in 𝒲 \subseteq ℝ^{d}$ and parameter space $B \subseteq ℝ^{k}$, writing $g _ {i}(\beta) = g(W _ {i}, \beta) \in ℝ^{\ell}$ requires $(w \mapsto g(w, \beta))$ to be Borel measurable and Bochner/coordinatewise integrable ($𝔼\Vert g(W _ {i}, \beta)\Vert \lt \infty$) for every $\beta \in B$ on which the population moment map $m(\beta) := 𝔼[g _ {i}(\beta)] : B \to ℝ^{\ell}$ is evaluated (at minimum at the true parameter $\beta _ {0} \in B$). Writing (13.1) without an observation subscript $i$ on $m(\beta)$ implicitly assumes common marginal moment functions $𝔼[g(W _ {i}, \beta _ {0})] = 0$ for all $i = 1, \dots, n$ (as under identically distributed observations); for heterogeneous or clustered observations (`Definition (13.13 cluster-robust GMM estimator and covariance matrix)`), the population condition weakens to $n^{-1}\sum _ {i=1}^{n}𝔼[g _ {i}(\beta _ {0})] = 0$.

**Note.** Section 13.2 Moment Equation Models. Source passage: Ch_13/Ch_13.md, lines 13-21; manuscript p. 414.
