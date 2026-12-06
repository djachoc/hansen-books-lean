[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.14

**Depends on:** Definition (13.4 GMM criterion function)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.14** Take the model $Y=X^{\prime} \beta+e$ with $𝔼[Z e]=0, Y \in ℝ, X \in ℝ^{k}, Z \in ℝ^{\ell}, \ell \geq k$. Consider the statistic

$$
    \begin{aligned}
    J(\beta) & =n \bar{m} _ {n}(\beta)^{\prime} 𝑾 \bar{m} _ {n}(\beta) \cr
    \bar{m} _ {n}(\beta) & =\frac{1}{n} \sum _ {i=1}^{n} Z _ {i}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)
    \end{aligned}
$$

for some weight matrix $𝑾\gt0$.

(a) Take the hypothesis $ℍ _ {0}: \beta=\beta _ {0}$. Derive the asymptotic distribution of $J\left(\beta _ {0}\right)$ under $ℍ _ {0}$ as $n \rightarrow \infty$.
(b) What choice for $𝑾$ yields a known asymptotic distribution in part (a)? (Be specific about degrees of freedom.)
(c) Write down an appropriate estimator $\widehat{𝑾}$ for $𝑾$ which takes advantage of $ℍ _ {0}$. (You do not need to demonstrate consistency or unbiasedness.)
(d) Describe an asymptotic test of $ℍ _ {0}$ against $ℍ _ {1}: \beta \neq \beta _ {0}$ based on this statistic.
(e) Use the result in part (d) to construct a confidence region for $\beta$. What can you say about the form of this region? For example, does the confidence region take the form of an ellipse, similar to conventional confidence regions?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d. with $𝔼[\Vert Z _ {i}\Vert^{2}(Y _ {i} - X _ {i}^{\prime}\beta _ {0})^{2}] \lt \infty$ and $\Omega(\beta _ {0}) := 𝔼[Z _ {i}Z _ {i}^{\prime}(Y _ {i} - X _ {i}^{\prime}\beta _ {0})^{2}] \gt 0$ (plus $𝔼[Y _ {i}^{4}], 𝔼\Vert X _ {i}\Vert^{4}, 𝔼\Vert Z _ {i}\Vert^{4} \lt \infty$ for consistent plug-in weight estimation in parts (c)–(e)), symmetric $𝑾 \gt 0$, and $\alpha \in (0, 1)$ (note that parts (a)–(d) do not require $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}X _ {i}^{\prime}]) = k$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1100-1115; manuscript p. 439.
