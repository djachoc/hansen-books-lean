[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.2 multinomial response and response probability)

**Depends on:** none

**Statement.**
A **multinomial** random variable $Y$ takes values in a finite set, typically written as $Y \in\lbrace1,2, \ldots, J\rbrace$. The elements of the set are often called **alternatives**. In most applications the alternatives are categorical (car, bicycle, airplane, train) and unordered. When there are no regressors the model is fully described by the $J$ probabilities $P _ {j}=ℙ[Y=j]$.

We typically describe the pair ( $Y, X$ ) as **multinomial response** when $Y$ is multinomial and $X \in ℝ^{k}$ are regressors. The conditional distribution of $Y$ given $X$ is summarized by the **response probability**

$$
    P _ {j}(x)=ℙ[Y=j \mid X=x] .
$$

The response probabilities are nonparametrically identified and can be arbitrary functions of $x$.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$ with measurable outcome $Y : \Omega \to \lbrace1, \dots, J\rbrace$ ($J \ge 2$) and regressor vector $X : \Omega \to ℝ^{k}$, each bounded indicator $\mathbb{1}\lbrace Y = j\rbrace \in [0, 1]$ is integrable without moment assumptions on $X$, so the conditional response probability $P _ {j}(X) := ℙ[Y = j \mid X] = 𝔼[\mathbb{1}\lbrace Y = j\rbrace \mid X]$ exists uniquely up to $P _ {X}$-null sets (by the Radon–Nikodym theorem, as for any integrable random variable). By nonnegativity, monotonicity, and finite additivity of conditional expectation on the partition $\lbrace\lbrace Y = j\rbrace\rbrace _ {j=1}^{J}$, any regular conditional version satisfies the unit-simplex constraints $0 \le P _ {j}(x) \le 1$ and $\sum _ {j=1}^{J} P _ {j}(x) = 1$ for $P _ {X}$-a.e. $x \in ℝ^{k}$; hence $P _ {J}(x) = 1 - \sum _ {j=1}^{J-1} P _ {j}(x)$ is determined by the first $J - 1$ functions, and nonparametric identification of $P _ {j}(x)$ from the joint law of $(Y, X)$ holds only $P _ {X}$-almost everywhere on the support $\mathop{\mathrm{supp}}\nolimits(P _ {X}) \subseteq ℝ^{k}$.

**Note.** Section 26.2 Multinomial Response. Source passage: Ch_26/Ch_26.md, lines 13-21; manuscript p. 829.
