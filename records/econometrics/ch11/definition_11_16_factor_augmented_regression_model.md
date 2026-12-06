[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.16 factor-augmented regression model)

**Depends on:** Definition (11.13 factor model)

**Statement.**
Suppose we have the variables $(Y, Z, X)$ where $Y \in ℝ, Z \in ℝ^{\ell}$, and $X \in ℝ^{k}$. In practice, $k$ may be large and the elements of $X$ may be highly correlated. The **factor-augmented regression** model is

$$
    \begin{aligned}
    Y & =F^{\prime} \beta+Z^{\prime} \gamma+e \cr
    X & =\Lambda F+u \cr
    𝔼[F e] & =0 \cr
    𝔼[Z e] & =0 \cr
    𝔼\left[F u^{\prime}\right] & =0 \cr
    𝔼[u e] & =0,
    \end{aligned}
$$

The random variables are $e \in ℝ, F \in ℝ^{r}$, and $u \in ℝ^{k}$. The regression coefficients are $\beta \in ℝ^{k}$ and $\gamma \in ℝ^{\ell}$. The matrix $\Lambda$ are the factor loadings.

**Note (printed slip).** The dimension of $\beta$ is printed as $\beta\in ℝ^{k}$; since $Y=F^{\prime}\beta+Z^{\prime}\gamma+e$ with $Y\in ℝ$ and $F\in ℝ^{r}$, read $\beta\in ℝ^{r}$.

**Note (addendum).** Mathematical completion: With $\beta \in ℝ^{r}$ (per the printed-slip correction), unique identification of $(\beta, \gamma)$ in the population projection $Y = F^{\prime}\beta + Z^{\prime}\gamma + e$ given latent $F$ requires positive definiteness of the joint second-moment matrix $𝔼\bigl[\binom{F}{Z}\binom{F}{Z}^{\prime}\bigr] \gt 0$ (ruling out exact linear dependence between $F$ and $Z$). Note that under an orthogonal rotation $(F, \Lambda) \mapsto (𝑮^{\prime}F, \Lambda 𝑮)$ ($𝑮 \in O(r){}$), $\beta$ rotates cogrediently to $𝑮^{\prime}\beta$, whereas both the latent signal $F^{\prime}\beta = (𝑮^{\prime}F)^{\prime}(𝑮^{\prime}\beta)$ and the observed-regressor coefficient vector $\gamma \in ℝ^{\ell}$ are strictly rotation-invariant.

**Note.** Section 11.16 Factor-Augmented Regression. Source passage: Ch_11/Ch_11.md, lines 1037-1050; manuscript p. 327.
