[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.2 response probability)

**Depends on:** none

**Statement.**
Let ( $Y, X$ ) be random with $Y \in\lbrace0,1\rbrace$ and $X \in ℝ^{k}$. The **response probability** of $Y$ with respect to $X$ is

$$
    P(x)=ℙ[Y=1 \mid X=x]=𝔼[Y \mid X=x] .
$$

The response probability completely describes the conditional distribution.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$, let $Y : \Omega \to \lbrace0, 1\rbrace$ and $X : \Omega \to ℝ^{k}$ be Borel measurable. Because $0 \le Y \le 1$ implies $Y \in L^{p}(ℙ)$ for every $1 \le p \le \infty$ (`Integrable Y`), the conditional expectation $𝔼[Y \mid \sigma(X)]$ exists (`Theorem 2.1`) and admits a Borel-measurable version $P : ℝ^{k} \to [0, 1]$ unique up to $ℙ _ {X}$-null sets such that $P(X) = 𝔼[\mathbb{1}\lbrace Y = 1\rbrace \mid X] = ℙ[Y = 1 \mid X]$ $ℙ$-a.s. Since $Y \in \lbrace0, 1\rbrace$ $ℙ$-a.s. implies $ℙ[Y = 0 \mid X = x] = 1 - P(x)$ for $ℙ _ {X}$-a.e. $x \in ℝ^{k}$, $P(x)$ uniquely determines the regular conditional distribution of $Y$ given $X = x$ as the Markov kernel $\kappa(x, B) = P(x)\mathbb{1} _ {B}(1) + (1 - P(x))\mathbb{1} _ {B}(0)$ ($\mathop{\mathrm{Bernoulli}}\nolimits(P(x)){}$) for all $B \in ℬ(ℝ)$.

**Note.** Section 25.2 Binary Choice Models. Source passage: Ch_25/Ch_25.md, lines 17-23; manuscript p. 811.
