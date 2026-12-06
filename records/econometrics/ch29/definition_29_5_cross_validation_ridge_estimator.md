[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.5 cross-validation ridge estimator)

**Depends on:** Definition (29.5 group-penalized ridge regression)

**Statement.**
The most popular method to select the ridge parameter $\lambda$ is cross validation. The leave-one-out ridge regression estimator, prediction errors, and CV criterion are

$$
    \begin{aligned}
    \widehat{\beta} _ {-i}(\lambda) & =\left(\sum _ {j \neq i} X _ {j} X _ {j}^{\prime}+\Lambda\right)^{-1}\left(\sum _ {j \neq i} X _ {j} Y _ {i}\right) \cr
    \widetilde{e} _ {i}(\lambda) & =Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {-i}(\lambda) \cr
    \mathop{\mathrm{CV}}\nolimits(\lambda) & =\sum _ {i=1}^{n} \widetilde{e} _ {i}(\lambda)^{2} .
    \end{aligned}
$$

The CV-selected ridge parameter $\lambda _ {\mathrm{cv}}$ minimizes $\mathrm{CV}(\lambda)$. The cross-validation ridge estimator is calculated using $\lambda _ {\mathrm{cv}}$.

**Note (printed slip).** The leave-one-out ridge estimator display prints $\sum _ {j \neq i} X _ {j} Y _ {i}$ in the second factor; read $\sum _ {j \neq i} X _ {j} Y _ {j}$.

**Note (addendum).** Mathematical completion: Correcting $\sum _ {j \ne i} X _ {j}Y _ {i}$ to $\sum _ {j \ne i} X _ {j}Y _ {j}$, well-posedness of $\widehat{\beta} _ {-i}(\lambda)$ for all $i = 1, \dots, n$ requires every deleted matrix $𝑨 _ {-i}(\lambda) := \sum _ {j \ne i} X _ {j}X _ {j}^{\prime} + \Lambda$ ($n \ge 2$) to be nonsingular: this holds unconditionally for any design $𝑿$ (even $p \gt n$) whenever ${\Lambda \gt 0}$ strictly, whereas if $\lambda _ {1} = 0$ on unpenalized $𝑿 _ {1}$ it requires $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1,(-i)}) = p _ {1}$ for every $i$ (ruling out unit-leverage dummy variables). Because $(0, \infty)^{G}$ is non-compact, $\inf _ {\lambda \gt 0} \mathop{\mathrm{CV}}\nolimits(\lambda)$ need not be attained at a finite interior point—for scalar $\Lambda = \lambda 𝑰 _ {p}$, $\lambda \mapsto \mathop{\mathrm{CV}}\nolimits(\lambda)$ is real-analytic on $(0, \infty)$ with $\lim _ {\lambda \downarrow 0} \mathop{\mathrm{CV}}\nolimits(\lambda) = \sum _ {i=1}^{n}(Y _ {i} - X _ {i}^{\prime}𝑿 _ {(-i)}^{\dagger}𝒀 _ {(-i)})^{2}$ and $\lim _ {\lambda \to \infty} \mathop{\mathrm{CV}}\nolimits(\lambda) = \Vert 𝒀\Vert _ {2}^{2}$, so restricting minimization to a compact grid $[\lambda _ {\min}, \lambda _ {\max}] \subset (0, \infty)$ ensures existence and Borel measurability of $\lambda _ {\mathrm{cv}}$.

**Note.** Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 201-211; manuscript p. 927.
