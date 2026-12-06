[Econometrics: records](../README.md) / [`ch21`](README.md)

### Definition (21.2 sharp regression discontinuity design)

**Depends on:** none

**Statement.**
Take the potential outcomes framework. An individual is untreated if $D=0$ and is treated if $D=1$. The individual has outcome $Y _ {0}$ if untreated and $Y _ {1}$ if treated. The treatment effect for an individual is $\theta=Y _ {1}-Y _ {0}$, which is random. An observable covariate is $X$. The conditional **Average Treatment Effect (ATE)** for the subpopulation with $X=x$ is $\theta(x)=𝔼[\theta \mid X=x]$.

The sharp regression discontinuity design occurs when treatment is determined by a threshold function of $X$, e.g. $D=\mathbb{1}\lbrace X \geq c\rbrace$. In most applications the threshold $c$ is determined by policy or rule. The covariate $X$ which determines treatment is typically called the **running variable**. The threshold $c$ is often called the "cut-off".

**Note (addendum).** Mathematical completion: Well-posedness of the conditional ATE $\theta(x) = 𝔼[\theta \mid X = x]$ on a probability space $(\Omega, ℱ, ℙ)$ requires $(Y _ {0}, Y _ {1}, X)$ to be Borel measurable with $𝔼\vert Y _ {0}\vert \lt \infty$ and $𝔼\vert Y _ {1}\vert \lt \infty$, so $\theta = Y _ {1} - Y _ {0} \in L^{1}(ℙ)$, the observed outcome $Y = (1 - D)Y _ {0} + DY _ {1} = Y _ {0} + D\theta$ satisfies $𝔼\vert Y\vert \le 𝔼\vert Y _ {0}\vert + 𝔼\vert Y _ {1}\vert \lt \infty$, and a regular conditional expectation $x \mapsto \theta(x)$ exists $P _ {X}$-a.e. Deterministic threshold assignment $D = \mathbb{1}\lbrace X \ge c\rbrace$ forces the propensity score $p(x) = ℙ[D = 1 \mid X = x] = \mathbb{1}\lbrace x \ge c\rbrace \in \lbrace0, 1\rbrace$ to violate overlap ($0 \lt p(x) \lt 1$) everywhere on $ℝ$: for $x \lt c$ only $Y _ {0}$ is observed (leaving $m _ {1}(x)$ nonparametrically unidentified), and for $x \ge c$ only $Y _ {1}$ is observed (leaving $m _ {0}(x)$ nonparametrically unidentified), so nonparametric causal identification can occur only at the boundary threshold $x = c$ via one-sided limits (`Theorem 21.1`). Note also that $D = \mathbb{1}\lbrace X \ge c\rbrace$ and $D = \mathbb{1}\lbrace X \gt c\rbrace$ coincide $ℙ$-a.s. whenever $ℙ[X = c] = 0$, whereas if $P _ {X}(\lbrace c\rbrace) \gt 0$ the weak inequality assigns units at the atom $X = c$ to treatment.

**Note.** Section 21.2 Sharp Regression Discontinuity. Source passage: Ch_21/Ch_21.md, lines 15-17; manuscript p. 746-747.
