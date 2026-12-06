[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.12 random coefficient representation)

**Depends on:** Definition 24.2, Definition (24.4 linear quantile regression model)

**Statement.**
Similarly when the conditional distribution $F(y \mid x)$ of $Y$ given $X$ is invertible, the probability integral transformation is $U=F(Y \mid X) \sim U[0,1]$ which is independent of $X$. Here, $U$ is the relative rank of $Y$ within the conditional distribution. Inverting, we obtain $Y=q _ {U}(X)$. There is no additional error term $e$ as the randomness is captured by $U$. The equation $Y=q _ {U}(X)$ is a representation of the conditional distribution of $Y$ given $X$, not a structural model. However it does imply a mechanism by which we can generate $Y$. First, draw $U \sim U[0,1]$. Second, draw $X$ from its marginal distibution. Third, set $Y=q _ {U}(X)$.

In the linear quantile regression model $ℚ _ {\tau}[Y \mid X]=X^{\prime} \beta _ {\tau}$, the random coefficient ${ }^{3}$ representation is $Y=X^{\prime} \beta _ {U}$.

**Note (addendum).** Mathematical completion: Distinguish the two directions of the probability integral / Skorohod representation (van der Vaart (1998, Lemma 21.1)): (1) *Forward rank transformation*: If $y \mapsto F(y \mid x)$ is continuous for $P _ {X}$-a.e. $x$, then $ℙ[F(Y \mid X) \le u \mid X = x] = u$ for all $u \in [0, 1]$, so $U := F(Y \mid X) \sim \mathrm{Uniform}[0, 1]$ is independent of $X$, and using $q _ {\tau}(x) := \inf\lbrace y : F(y \mid x) \ge \tau\rbrace$ yields $Y = q _ {U}(X)$ almost surely (since flat intervals of $F(\cdot \mid x)$ carry zero conditional probability, and if $F(\cdot \mid x)$ is strictly increasing on $ℝ$, $F(\cdot \mid x) : ℝ \to (0, 1)$ is a bijection). (2) *Generative representation for arbitrary* $F(\cdot \mid x)$: Even when $F(\cdot \mid x)$ is discontinuous, drawing $U \sim \mathrm{Uniform}(0, 1)$ independent of $X$ and setting $\widetilde{Y} := q _ {U}(X)$ satisfies $ℙ[\widetilde{Y} \le y \mid X = x] = ℙ[U \le F(y \mid x) \mid X = x] = F(y \mid x)$ by the Galois equivalence $q _ {u}(x) \le y \iff u \le F(y \mid x)$. In the linear model $Y = X^{\prime}\beta _ {U}$, this requires $u \mapsto X^{\prime}\beta _ {u}$ to be nondecreasing on $(0, 1)$ for $P _ {X}$-a.e. $X$.

**Note.** Footnote 3 notes that in $Y=X^{\prime}\beta _ {U}$ the coefficients depend on $U$ so are random, which differs from a random coefficient model in which each individual's coefficient is an independent random vector. Section 24.12 Random Coefficient Representation. Source passage: Ch_24/Ch_24.md, lines 530-530, 534-534; manuscript p. 804.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
