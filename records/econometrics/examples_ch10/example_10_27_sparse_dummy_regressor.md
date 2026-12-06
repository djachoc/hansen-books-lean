[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.27 sparse dummy regressor)

**Depends on:** Definition (10.27 pairs bootstrap)

**Statement.**
A technical problem (which is typically ignored) is that it is possible for $𝑿^{\ast \prime} 𝑿^{\ast}$ to be singular in a simulated bootstrap sample, in which case the least squares estimator $\widehat{\beta}^{\ast}$ is not uniquely defined. Indeed, the probability is positive that $𝑿^{\ast \prime} 𝑿^{\ast}$ is singular. For example, the probability that a bootstrap sample consists entirely of one observation repeated $n$ times is $n^{-(n-1)}$. This is a small probability, but positive. A more significant example is sparse dummy variable designs where it is possible to draw an entire sample with only one observed value for the dummy variable. For example, if a sample has $n=20$ observations with a dummy variable with treatment (equals 1) for only three of the 20 observations, the probability is 4\% that a bootstrap sample contains entirely non-treated values (all 0's). 4\% is quite high!

**Note (addendum).** Mathematical completion: Checking both exact combinatorial probabilities: (i) for $n$ draws with replacement from $\lbrace1, \dots, n\rbrace$, there are $n^n$ equally likely ordered index sequences $(I _ 1^\ast, \dots, I _ n^\ast)$, of which $n$ are constant sequences $(j, \dots, j)$ ($j = 1, \dots, n$), giving $ℙ^\ast(I _ 1^\ast = \dots = I _ n^\ast) = \frac{n}{n^n} = n^{-(n-1)}$; and (ii) for a binary dummy $D _ i \in \lbrace0, 1\rbrace$ with $n _ 1 = 3$ ones and $n _ 0 = 17$ zeros among $n = 20$ observations (together with an intercept in $X _ i$), $𝑿^{\ast\prime}𝑿^\ast$ is singular whenever $D _ 1^\ast = \dots = D _ {20}^\ast = 0$ *or* $D _ 1^\ast = \dots = D _ {20}^\ast = 1$, which occurs with exact conditional probability $(17/20)^{20} + (3/20)^{20} = 0.0387595 + 3.325 \times 10^{-17} \approx 3.88{\char"25} \simeq 4{\char"25}$!

**Note.** Section 10.27 Bootstrap Regression. Source passage: Ch_10/Ch_10.md, lines 1440-1440; manuscript p. 293.
