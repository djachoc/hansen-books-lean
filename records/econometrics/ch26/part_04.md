[Econometrics: records](../README.md) / [`ch26`](../ch26.md) / part 4 of 4

### Definition (26.9 GHK simulated maximum likelihood)

**Depends on:** Definition (26.9 general multinomial probit and differenced utility)

**Statement.**
The response probabilities do not have a closed-form expressions but can be written as $J-1$ dimensional integrals. Numerical evaluation of integrals in dimensions three and greater is computationally prohibitive. A feasible alternative is numerical simulation. The idea, roughly, is to simulate a large number of random draws from the model and count the frequency which satisfy the desired inequality. This gives a simulation estimate of the response probability. Brute force implementation of this idea can be inefficient, so clever tricks have been introduced to produce computationally efficient estimates. The standard implementation was developed in a series of papers by Geweke, Hajivassiliou, and Keane, and is known as the GHK simulator. See Train (2009) for a description and references. The GHK simulator provides a feasible method to estimate the likelihood function and is known as **simulated maximum likelihood**. While feasible, simulated maximum likelihood is computationally intensive so optimizating the likelihood to find the MLE is computationally slow. Furthermore the likelihood is not concave in the parameters so convergence can be difficult to obtain in some applications. Consequently it may be prudent to use simpler methods such as conditional and nested logit for exploratory analysis and multinomial probit for final-stage estimation.

**Note (addendum).** Mathematical completion (mathematical formulation and properties of the GHK simulator): For alternative $j$, let $M _ {(j)} \in ℝ^{(J-1) \times J}$ form differences $\eta _ {m}^{(j)} := \varepsilon _ {\ell _ {m}} - \varepsilon _ {j}$ ($\ell _ {1}, \dots, \ell _ {J-1} \ne j$), so $\eta^{(j)} \sim \mathrm{N}(0, \Sigma _ {(j)})$ with $\Sigma _ {(j)} = M _ {(j)}\Sigma M _ {(j)}' \gt 0$ and $P _ {j}(W, X \mid \theta) = ℙ[\eta^{(j)} \lt b^{(j)}]$ where $b _ {m}^{(j)} := W'(\beta _ {j} - \beta _ {\ell _ {m}}) + (X _ {j} - X _ {\ell _ {m}})'\gamma$. Factoring $\Sigma _ {(j)} = L _ {(j)}L _ {(j)}'$ via its unique lower-triangular Cholesky factor ($L _ {(j),mm} \gt 0$) and writing $\eta^{(j)} = L _ {(j)}u$ with $u \sim \mathrm{N}(0, I _ {J-1})$ triangularizes $\lbrace\eta^{(j)} \lt b^{(j)}\rbrace$ recursively as $u _ {m} \lt c _ {m}(u _ {1:m-1}) := \bigl(b _ {m}^{(j)} - \sum _ {s=1}^{m-1} L _ {(j),ms}u _ {s}\bigr)/L _ {(j),mm}$ ($m = 1, \dots, J - 1$). Drawing fixed i.i.d. uniforms $\nu _ {im}^{(r)} \sim \mathrm{Uniform}(0, 1)$ ($r = 1, \dots, R$) and generating sequential right-truncated standard normal variates $u _ {im}^{(r)} = \Phi^{-1}\bigl(\nu _ {im}^{(r)}\Phi(c _ {m}(u _ {i,1:m-1}^{(r)}))\bigr)$, the GHK probability estimator $\widetilde{P} _ {j}^{\mathrm{GHK}}(W _ {i}, X _ {i} \mid \theta) := \frac{1}{R}\sum _ {r=1}^{R}\prod _ {m=1}^{J-1}\Phi\bigl(c _ {m}(u _ {i,1:m-1}^{(r)})\bigr)$ (Geweke (1991); Hajivassiliou, McFadden, and Ruud (1996); Keane (1994); Train (2009, Section 5.6.3)) satisfies $\widetilde{P} _ {j}^{\mathrm{GHK}} \in (0, 1)$ strictly, is smooth ($C^{\infty}$) in $(\beta, \gamma, L)$, and is unbiased ($𝔼 _ {\nu}[\widetilde{P} _ {j}^{\mathrm{GHK}}] = P _ {j}$ by sequential iterated expectations), whereas the crude accept–reject frequency $\frac{1}{R}\sum _ {r=1}^{R}\mathbb{1}\lbrace\eta^{(r)} \lt b^{(j)}\rbrace$ is a discontinuous step function that can hit ${0}$ (making $\log 0 = -\infty$ and gradients identically zero). As in mixed logit (`Definition (26.7 Monte Carlo integration for mixed logit)`), $\log\widetilde{P} _ {j}^{\mathrm{GHK}}$ has $O(R^{-1})$ downward Jensen bias, so consistency and asymptotic equivalence of GHK-SML to exact MLE require $R \to \infty$ and $\sqrt{n}/R \to 0$ (Lee (1995); Hajivassiliou, McFadden, and Ruud (1996)).

**Note.** Section 26.9 General Multinomial Probit. Source passage: Ch_26/Ch_26.md, lines 466-466; manuscript p. 843.

**Note (references).** (1) Geweke, John (1991): “Efficient simulation from the multivariate normal and Student-t distributions subject to linear constraints and the evaluation of constraint probabilities,” in Elaine M. Keramidas (editor) *Computing Science and Statistics: Proceedings of the 23rd Symposium on the Interface*, 571-578, Interface Foundation of North America. · No DOI, ISBN or JSTOR identifier found. (2) Hajivassiliou, Vassilis, Daniel McFadden, and Paul Ruud (1996): “Simulation of multivariate normal rectangle probabilities and their derivatives: Theoretical and computational results,” *Journal of Econometrics*, 72, 85-134. · [DOI 10.1016/0304-4076(94)01716-6](https://doi.org/10.1016/0304-4076%2894%2901716-6) (3) Keane, Michael P. (1994): “A computationally practical simulation estimator for panel data,” *Econometrica*, 62, 95-116. · [DOI 10.2307/2951477](https://doi.org/10.2307/2951477) (4) Lee, Lung-Fei (1995): “Asymptotic bias in simulated maximum likelihood estimation of discrete choice models,” *Econometric Theory*, 11, 437-483. · [DOI 10.1017/s0266466600009361](https://doi.org/10.1017/s0266466600009361) (5) Train, Kenneth E. (2009): *Discrete Choice Methods with Simulation*, Second Edition, Cambridge University Press. · [DOI 10.1017/CBO9780511753930](https://doi.org/10.1017/CBO9780511753930)

---

### Definition (26.10 ordered response probit and logit)

**Depends on:** Definition (26.2 multinomial response and response probability)

**Statement.**
A multinomial $Y$ is **ordered** if the alternatives have ordinal (ordered) interpretation. For example, a student may be asked to "rate your [econometrics] professor" with possible responses: poor, fair, average, good, or excellent, coded as \{1,2,3,4,5\}. These responses are categorical but are also ordinally related. We could use standard multinomial methods (e.g. multinomial logit or probit) but this ignores the ordinal structure and is therefore inefficient.

The standard approach to ordered response is based on the latent variable framework

$$
    \begin{aligned}
    U^{\ast} & =X^{\prime} \beta+\varepsilon \cr
    \varepsilon & \sim G
    \end{aligned}
$$

where $X$ does not include an intercept. The model specifies that the response $Y$ is determined by $U^{\ast}$ crossing a series of ordered thresholds $\alpha _ {1}\lt\alpha _ {2}\lt\cdots\lt\alpha _ {J-1}$. Thus

$$
    \begin{array}{ccc}
    Y=1 & \text { if } & U^{\ast} \leq \alpha _ {1} \cr
    Y=2 & \text { if } & \alpha _ {1}\lt U^{\ast} \leq \alpha _ {2} \cr
    \vdots & \vdots & \vdots \cr
    Y=J-1 & \text { if } & \alpha _ {J-2}\lt U^{\ast} \leq \alpha _ {J-1} \cr
    Y=J & \text { if } & \alpha _ {J-1}\lt U^{\ast} .
    \end{array}
$$

Writing $\alpha _ {0}=-\infty$ and $\alpha _ {J}=\infty$ we can write these $J$ equations more compactly as $Y=j$ if $\alpha _ {j-1}\lt U^{\ast} \leq \alpha _ {j}$. When $J=2$ this model specializes to binary choice.

The standard interpretation is that $U^{\ast}$ is a latent continuous response and $Y$ is a discretized version. Consider again the example of "rate your professor". In the model, $U^{\ast}$ is a student's true assessment. The response $Y$ is a discretized version. The threshold crossing model postulates that responses are increasing in the latent variable and are determined by the thresholds.

In the standard ordered response framework the distribution $G(x)$ of the error $\varepsilon$ is assumed known; in practice either the normal or logistic distribution is used. When $\varepsilon$ is normal the model is called **ordered probit**. When $\varepsilon$ is logistic the model is called **ordered logit**. The coefficients and thresholds are only identified up to scale; the standard normalization is to fix the scale of the distribution of $\varepsilon$.

The parameters are $\theta=\left(\beta, \alpha _ {1}, \ldots \alpha _ {J-1}\right)$. Given the sample $\left\lbrace Y _ {i}, X _ {i}\right\rbrace$ the log-likelihood is

$$
    \ell _ {n}(\theta)=\sum _ {i=1}^{n} \sum _ {j=1}^{J} \mathbb{1}\left\lbrace Y _ {i}=j\right\rbrace \log P _ {j}\left(X _ {i} \mid \theta\right) .
$$

The maximum likelihood estimator (MLE) $\widehat{\theta}$ maximizes $\ell _ {n}(\theta)$.

**Note (addendum).** Mathematical completion (identification, strict cutpoint ordering, and Pratt (1981) global log-concavity): Assume $\varepsilon \mid X \sim G$ where $G : ℝ \to (0, 1)$ is strictly increasing ($G = \Phi$ with $𝔼[\varepsilon] = 0, \mathop{\mathrm{var}}\nolimits[\varepsilon] = 1$ for ordered probit; $G = \Lambda$ with $𝔼[\varepsilon] = 0, \mathop{\mathrm{var}}\nolimits[\varepsilon] = \pi^{2}/3$ for ordered logit). (1) *Identification and threshold ordering*: Adding $c \in ℝ$ to both $\alpha _ {j}$ and $X'\beta$ or multiplying $(\beta, \alpha _ {1}, \dots, \alpha _ {J-1}, \varepsilon)$ by $s \gt 0$ leaves $\lbrace\alpha _ {j-1} \lt X'\beta + \varepsilon \le \alpha _ {j}\rbrace$ unchanged, explaining why $X$ must exclude an intercept and $G$ fixes location and scale (yielding point identification of $\theta = (\beta', \alpha _ {1}, \dots, \alpha _ {J-1})'$ whenever $\mathop{\mathrm{var}}\nolimits[X] \gt 0$ since $G^{-1}(ℙ[Y \le j \mid X]) = \alpha _ {j} - X'\beta$). Moreover, because $G$ is strictly increasing, strict cutpoint ordering $\alpha _ {1} \lt \alpha _ {2} \lt \dots \lt \alpha _ {J-1}$ is necessary and sufficient for $P _ {j}(x) = G(\alpha _ {j} - x'\beta) - G(\alpha _ {j-1} - x'\beta) \gt 0$ across all $j = 1, \dots, J$ (if $\alpha _ {j-1} = \alpha _ {j}$, $P _ {j}(x) \equiv 0$; if $\alpha _ {j-1} \gt \alpha _ {j}$, $P _ {j}(x) \lt 0$). (2) *Global concavity of* $\ell _ {n}(\theta)$ *(Pratt (1981))*: Both densities $g = \phi$ ($\frac{d^{2}}{du^{2}}\log\phi(u) = -1 \lt 0$) and $g = \Lambda(1 - \Lambda)$ ($\frac{d^{2}}{du^{2}}\log g(u) = -2\Lambda(u)(1 - \Lambda(u)) \lt 0$) are strictly log-concave on $ℝ$. Because $(u, a, b) \mapsto \mathbb{1}\lbrace a \lt u \le b\rbrace g(u)$ is log-concave on $ℝ^{3}$ (as $\lbrace(u, a, b) : a \lt u \le b\rbrace$ is convex), Prékopa's theorem (Prékopa (1973, Theorem 6)) implies $(a, b) \mapsto \log(G(b) - G(a))$ is concave on $\lbrace(a, b) : a \lt b\rbrace$. Composing with the affine map $\theta \mapsto (\alpha _ {j-1} - X _ {i}'\beta, \alpha _ {j} - X _ {i}'\beta)$ on the convex open cone $\Theta := \lbrace\theta \in ℝ^{k+J-1} : \alpha _ {1} \lt \alpha _ {2} \lt \dots \lt \alpha _ {J-1}\rbrace$ proves $\ell _ {n}(\theta)$ is globally concave on $\Theta$ (and strictly concave whenever every category $j = 1, \dots, J$ is observed at least once and $\sum _ {i=1}^{n}(X _ {i} - \bar{X})(X _ {i} - \bar{X})' \gt 0$, Pratt (1981)).

**Note.** Section 26.10 Ordered Response. Source passage: Ch_26/Ch_26.md, lines 484-511, 547-553; manuscript p. 844-845.

**Note (references).** (1) Pratt, John W. (1981): “Concavity of the log likelihood,” *Journal of the American Statistical Association*, 76, 103-106. · [DOI 10.1080/01621459.1981.10477613](https://doi.org/10.1080/01621459.1981.10477613) (2) Prékopa, András (1973): “On logarithmic concave measures and functions,” *Acta Scientiarum Mathematicarum (Szeged)*, 34, 335-343. · No DOI, ISBN or JSTOR identifier found.

---

### Result (26.10 ordered response marginal effects)

**Depends on:** Definition (26.10 ordered response probit and logit)

**Regime.** Ordered response model U^* = X'beta + varepsilon with varepsilon &#124; X ~ G differentiable with density g, ordered thresholds alpha_0 = -infty < alpha_1 < ... < alpha\_{J-1} < alpha_J = infty.

**Delivers.** Response probabilities P_j(x) = G(alpha_j - x'beta) - G(alpha\_{j-1} - x'beta), cumulative probabilities G(alpha_j - x'beta), and marginal effects with respect to x.

**Statement.**
The marginal effects are

$$
    \frac{\partial}{\partial x} P _ {j}(x)=\beta\left(g\left(\alpha _ {j-1}-x^{\prime} \beta\right)-g\left(\alpha _ {j}-x^{\prime} \beta\right)\right)
$$

and marginal cumulative effects are

$$
    \frac{\partial}{\partial x} ℙ[Y \leq j \mid X=x]=-\beta g\left(\alpha _ {j}-x^{\prime} \beta\right) .
$$

**Proof.**
The response probabilities are

$$
    \begin{aligned}
    P _ {j}(x) & =ℙ[Y=j \mid X=x] \cr
    & =ℙ\left[\alpha _ {j-1}\lt U^{\ast} \leq \alpha _ {j} \mid X=x\right] \cr
    & =ℙ\left[\alpha _ {j-1}-X^{\prime} \beta\lt\varepsilon \leq \alpha _ {j}-X^{\prime} \beta \mid X=x\right] \cr
    & =G\left(\alpha _ {j}-x^{\prime} \beta\right)-G\left(\alpha _ {j-1}-x^{\prime} \beta\right) .
    \end{aligned}
$$

It may be easier to interpret the cumulative response probabilities

$$
    ℙ[Y \leq j \mid X=x]=G\left(\alpha _ {j}-x^{\prime} \beta\right) .
$$

**Note (addendum).** Mathematical completion: Require conditional independence $\varepsilon \mid X \sim G$ (not merely unconditional $\varepsilon \sim G$: if $\varepsilon \mid X \sim \mathrm{N}(0, \sigma^{2}(X))$ is conditionally heteroskedastic, $P _ {j}(x) = \Phi((\alpha _ {j} - x'\beta)/\sigma(x)) - \Phi((\alpha _ {j-1} - x'\beta)/\sigma(x))$ acquires additional $\nabla _ {x}\sigma(x)$ terms and both formulas fail) and differentiability of $G$ on $ℝ$ with $G' = g \gt 0$ and boundary conventions $G(-\infty) = 0$, $G(+\infty) = 1$, and $g(-\infty) := g(+\infty) := 0$ (conventions for the extreme categories, not limit requirements: the probability formulas hold for any $G$, and the derivative formulas need only differentiability of $G$ at $\alpha _ {j-1} - x'\beta$ and $\alpha _ {j} - x'\beta$; $g \gt 0$ is used only for the strict sign statements below). At the two extreme categories, $\frac{\partial}{\partial x}P _ {1}(x) = -\beta g(\alpha _ {1} - x'\beta)$ and $\frac{\partial}{\partial x}P _ {J}(x) = +\beta g(\alpha _ {J-1} - x'\beta)$ have unambiguous opposite and identical signs to $\beta$ (and $\frac{\partial}{\partial x}ℙ[Y \gt j \mid X = x] = \beta g(\alpha _ {j} - x'\beta)$ implies first-order stochastic dominance shifts in $x'\beta$), with telescoping sum $\sum _ {j=1}^{J}\frac{\partial}{\partial x}P _ {j}(x) = 0$. By contrast, for every *interior* category $2 \le j \le J - 1$ ($J \ge 3$), the sign of $\frac{\partial}{\partial x _ {m}}P _ {j}(x) = \beta _ {m}\bigl(g(\alpha _ {j-1} - x'\beta) - g(\alpha _ {j} - x'\beta)\bigr)$ is *ambiguous* and reverses across $x$: when $g$ is symmetric and strictly unimodal about ${0}$ (as for $\phi$ and $\Lambda(1 - \Lambda)$, where $g(u)$ decreases strictly in $\vert u\vert$), $\alpha _ {j-1} - x'\beta \lt \alpha _ {j} - x'\beta$ implies $g(\alpha _ {j-1} - x'\beta) - g(\alpha _ {j} - x'\beta) \gtrless 0 \iff \vert\alpha _ {j-1} - x'\beta\vert \lessgtr \vert\alpha _ {j} - x'\beta\vert \iff x'\beta \lessgtr \frac{\alpha _ {j-1} + \alpha _ {j}}{2}$ (for $a \lt b$, $\vert a\vert \lt \vert b\vert \iff a + b \gt 0$), so for $\beta _ {m} \gt 0$, $\frac{\partial}{\partial x _ {m}}P _ {j}(x)$ is positive when $x'\beta \lt \frac{\alpha _ {j-1} + \alpha _ {j}}{2}$, zero at $x'\beta = \frac{\alpha _ {j-1} + \alpha _ {j}}{2}$, and negative when $x'\beta \gt \frac{\alpha _ {j-1} + \alpha _ {j}}{2}$.

**Note.** Section 26.10 derives the response and cumulative response probabilities immediately before differentiating them with respect to x. Section 26.10 Ordered Response. Source passage: Ch_26/Ch_26.md, lines 530-540; proof lines 513-528; manuscript p. 844.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/OrderedAndPoissonCore.lean#L16-L47)

---

### Definition (26.11 count data and Poisson regression)

**Depends on:** none

**Statement.**
**Count data** refers to situations where the dependent variable is the number of "events" recorded as positive integers $Y \in\lbrace0,1,2, \ldots\rbrace$. Examples include the number of doctor visits, the number of accidents, the number of patent registrations, the number of absences, or the number of bank failures. Count data models are typically employed in contexts where the counts are small integers.

A count data model specifies the response probabilities $P _ {j}(x)=ℙ[Y=j \mid x]$ for $j=0,1,2, \ldots$, with the property $\sum _ {j=0}^{\infty} P _ {j}(x)=1$.

The baseline model is **Poisson regression**. This model specifies that $Y$ is conditionally Poisson distributed with a Poisson parameter $\lambda$ written as an exponential link of a linear function of the regressors. The exponential link is used to ensure that the Poisson parameter is strictly positive. This model is

$$
    \begin{aligned}
    P _ {j}(x) & =\frac{\exp (-\lambda(x)) \lambda(x)^{j}}{j!} \cr
    \lambda(x) & =\exp \left(x^{\prime} \beta\right) .
    \end{aligned}
$$

The Poisson distribution has the property that its mean and variance equal the Poisson parameter $\lambda$. Thus

$$
    \begin{aligned}
    𝔼[Y \mid X] & =\exp \left(X^{\prime} \beta\right) \cr
    \mathop{\mathrm{var}}\nolimits[Y \mid X] & =\exp \left(X^{\prime} \beta\right) .
    \end{aligned}
$$

The first equation shows that the conditional expectation (e.g., the regression function) equals $\exp \left(X^{\prime} \beta\right)$. This is why the model is called Poisson regression.

The log-likelihood function is

$$
    \ell _ {n}(\beta)=\sum _ {i=1}^{n} \log P _ {Y _ {i}}\left(X _ {i} \mid \beta\right)=\sum _ {i=1}^{n}\left(-\exp \left(X _ {i}^{\prime} \beta\right)+Y _ {i} X _ {i}^{\prime} \beta-\log \left(Y _ {i}!\right)\right) .
$$

The MLE $\widehat{\beta}$ is the value $\beta$ which maximizes $\ell _ {n}(\beta)$.

**Note (addendum).** Mathematical completion: Note that $Y \in ℤ _ {\ge 0} = \lbrace0, 1, 2, \dots\rbrace$ takes *non-negative* integer values (including ${0}$, where the prose writes "positive integers $Y \in \lbrace0, 1, 2, \dots\rbrace$"). Because $\lambda(x) = \exp(x'\beta) \gt 0$ for all $x, \beta \in ℝ^{k}$, $P _ {j}(x) \gt 0$ for all $j \ge 0$ and the Maclaurin series $\sum _ {j=0}^{\infty} \frac{\lambda(x)^{j}}{j!} = \exp(\lambda(x))$ yields $\sum _ {j=0}^{\infty} P _ {j}(x) = 1$. Re-indexing the factorial moments (`hansen_2022_probabilitystatistics :: Result (3.6 Poisson moments)`) gives $𝔼[Y \mid X = x] = e^{-\lambda(x)}\sum _ {j=1}^{\infty}\frac{\lambda(x)^{j}}{(j-1)!} = \lambda(x)e^{-\lambda(x)}\sum _ {m=0}^{\infty}\frac{\lambda(x)^{m}}{m!} = \lambda(x)$ and $𝔼[Y(Y - 1) \mid X = x] = e^{-\lambda(x)}\sum _ {j=2}^{\infty}\frac{\lambda(x)^{j}}{(j-2)!} = \lambda(x)^{2}$, whence $\mathop{\mathrm{var}}\nolimits[Y \mid X = x] = 𝔼[Y(Y - 1) \mid X = x] + 𝔼[Y \mid X = x] - (𝔼[Y \mid X = x])^{2} = \lambda(x) = \exp(x'\beta)$ (conditional equidispersion).

**Note.** Section 26.11 Count Data. Source passage: Ch_26/Ch_26.md, lines 559-589; manuscript p. 845-846.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (26.11 global concavity of Poisson log-likelihood)

**Depends on:** Definition (26.11 count data and Poisson regression)

**Regime.** Poisson regression log-likelihood ell_n(beta) on sample {(Y_i, X_i)}\_{i=1}^n with positive definite weighted design sum\_{i=1}^n X_i X_i' exp(X_i'beta) > 0; deterministic optimization property.

**Delivers.** Negative definiteness of the Hessian -(sum\_{i=1}^n X_i X_i' exp(X_i'beta)) and global concavity of ell_n(beta).

**Statement.**
Since the second derivative is globally negative definite the log-likelihood function is globally concave. Hence numerical optimization to find the MLE is computationally straightforward.

**Proof.**
Its first and second derivatives are

$$
    \begin{aligned}
    \frac{\partial}{\partial \beta} \ell _ {n}(\beta) & =\sum _ {i=1}^{n} X _ {i}\left(Y _ {i}-\exp \left(X _ {i}^{\prime} \beta\right)\right) \cr
    \frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell _ {n}(\beta) & =-\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \exp \left(X _ {i}^{\prime} \beta\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: For any sample $\lbrace(Y _ {i}, X _ {i})\rbrace _ {i=1}^{n}$ and any $v \in ℝ^{k}$, $v'\bigl(\frac{\partial^{2}\ell _ {n}(\beta)}{\partial\beta\partial\beta'}\bigr)v = -\sum _ {i=1}^{n}(X _ {i}'v)^{2}\exp(X _ {i}'\beta) \le 0$ holds unconditionally, so $\ell _ {n}(\beta)$ is always globally concave (negative semidefinite Hessian). However, the Hessian is strictly *negative definite* ($\frac{\partial^{2}\ell _ {n}(\beta)}{\partial\beta\partial\beta'} \lt 0$ everywhere on $ℝ^{k}$, yielding strict concavity and uniqueness of any finite MLE) if and only if the design matrix $𝑿 = [X _ {1}, \dots, X _ {n}]' \in ℝ^{n \times k}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$: since $\exp(X _ {i}'\beta) \gt 0$ for every $i$, $\sum _ {i=1}^{n}(X _ {i}'v)^{2}\exp(X _ {i}'\beta) = 0 \iff 𝑿v = 0$ (counterexample: if $𝑿v = 0$ for some $v \ne 0$, the Hessian is singular everywhere and $\ell _ {n}(\beta + tv) = \ell _ {n}(\beta) + t\sum _ {i=1}^{n} Y _ {i}X _ {i}'v = \ell _ {n}(\beta)$ for all $t \in ℝ$). Moreover, even when $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, *existence* of a finite maximizer $\widehat{\beta} \in ℝ^{k}$ additionally requires absence of data separation: by Correia, Guimarães, and Zylkin (2026, Proposition 1) (extending Santos Silva and Tenreyro (2010)), a finite maximizer exists if and only if there is no $v \in ℝ^{k} \setminus \lbrace0\rbrace$ such that $X _ {i}'v = 0$ whenever $Y _ {i} \gt 0$ and $X _ {i}'v \le 0$ whenever $Y _ {i} = 0$ (e.g., if $Y _ {i} = 0$ for all $i$ with an intercept, $\ell _ {n}(\beta _ {0}) = -ne^{\beta _ {0}}$ increases strictly toward ${0}$ as $\beta _ {0} \to -\infty$ and has no finite argmax).

**Note.** Section 26.11 computes the gradient and Hessian of the Poisson log-likelihood immediately before concluding global concavity. Section 26.11 Count Data. Source passage: Ch_26/Ch_26.md, lines 599-599; proof lines 590-597; manuscript p. 846.

**Note (references).** (1) Correia, S., Guimarães, P., and Zylkin, T. (2026). "Verifying the existence of maximum likelihood estimates for generalized linear models." Econometric Reviews, 45(9), 1270–1305. · [DOI 10.1080/07474938.2026.2673989](https://doi.org/10.1080/07474938.2026.2673989) (2) Santos Silva, J. M. C. and Silvana Tenreyro (2010): “On the existence of the maximum likelihood estimates in Poisson regression,” *Economics Letters*, 107, 310-312. · [DOI 10.1016/j.econlet.2010.02.020](https://doi.org/10.1016/j.econlet.2010.02.020)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/OrderedAndPoissonCore.lean#L71-L122)

---

### Result (26.11 Poisson QMLE under CEF specification)

**Depends on:** Definition (26.11 count data and Poisson regression), Result (26.11 global concavity of Poisson log-likelihood)

**Regime.** Count outcome Y >= 0 with correctly specified exponential CEF E[Y &#124; X] = exp(X'beta) (or nonparametric positive CEF exp(m(X)) approximated by series exp(X_K'beta_K)), without requiring conditional Poisson distribution.

**Delivers.** Identification and consistency of Poisson QMLE for the CEF parameter beta, series approximation of a nonparametric CEF, and need for misspecification-robust covariance estimation.

**Statement.**
This holds under the conditional expectation assumption $𝔼[Y \mid X]=\exp \left(X^{\prime} \beta\right)$. If the latter is correctly specified, Poisson regression correctly identifies the coeffiicent $\beta$, the MLE is consistent for this value, and the estimated response probabilities are consistent for the true response probabilities.

To explore this concept further, suppose the true CEF is nonparametric. Since it is non-negative we can write it using an exponential link ${ }^{10}$ as $𝔼[Y \mid X]=\exp (m(x))$. The function $m(x)$ is nonparametrically identified and can be approximated by a series $x _ {K}^{\prime} \beta _ {K}$. Thus $𝔼[Y \mid X] \simeq \exp \left(X _ {K}^{\prime} \beta _ {K}\right)$. What this shows is that if Poisson regression is implemented using a flexible set of regressors (as in series regression) the model will approximate the true CEF and hence will consistently estimate the true response probabilities. This is a broad justification for Poisson regression in count data applications if suitable attention is paid to the functional form for the included regressors.

Since the model is an approximation, however, the conventional covariance matrix estimator will be inconsistent. Consequently it is advised to use the robust formula for covariance matrix and standard error estimation.

**Proof.**
In general there is no reason to expect the Poisson model to be correctly specified. Hence we should view the parameter $\beta$ as the best-fitting pseudo-true value. From the first-order condition for maximization we find that this value satisfies

$$
    𝔼\left[X\left(Y-\exp \left(X^{\prime} \beta\right)\right)\right]=0 .
$$

**Note (addendum).** Both paragraphs state that correct specification (or series approximation) of the conditional expectation E[Y &#124; X] = exp(m(X)) implies consistent estimation of the true response probabilities P_j(x) = P[Y = j &#124; X = x]. Correct CEF specification guarantees consistency for beta and the conditional mean E[Y &#124; X], but the fitted Poisson probabilities exp(-lambda(x)) lambda(x)^j / j! converge to P[Y = j &#124; X = x] only if the conditional distribution of Y given X is genuinely Poisson.

**Note (addendum).** Mathematical completion (exact QMLE identification and sandwich asymptotic normality): Dropping $-\log(Y _ {i}!)$ leaves the Poisson pseudo-log-likelihood $Q _ {n}(\beta) := \frac{1}{n}\sum _ {i=1}^{n}(Y _ {i}X _ {i}'\beta - \exp(X _ {i}'\beta))$, which applies to *any* non-negative real or integer outcome $Y \ge 0$ satisfying $𝔼[Y \mid X] = \exp(X'\beta _ {0})$ without distributional Poisson assumptions (Gouriéroux, Monfort, and Trognon (1984, Definition 1 and Theorem 1); Santos Silva and Tenreyro (2006)). (1) *Identification*: Assuming $𝔼[(Y + \exp(X'\beta _ {0}))(1 + \vert X'\beta\vert)] \lt \infty$ and $𝔼[\exp(X'\beta)] \lt \infty$, the Law of Iterated Expectations (`Theorem 2.1`) gives $Q(\beta) := 𝔼[Q _ {n}(\beta)] = 𝔼[\exp(X'\beta _ {0})X'\beta - \exp(X'\beta)]$, so $Q(\beta _ {0}) - Q(\beta) = 𝔼\bigl[\exp(X'\beta _ {0})\bigl(\exp(X'(\beta - \beta _ {0})) - 1 - X'(\beta - \beta _ {0})\bigr)\bigr] \ge 0$ (since $e^{u} - 1 - u \ge 0$, with equality iff $u = 0$). Because $\exp(X'\beta _ {0}) \gt 0$, $Q(\beta) = Q(\beta _ {0}) \iff X'(\beta - \beta _ {0}) = 0$ a.s., so $\beta _ {0}$ uniquely maximizes $Q(\beta)$ if and only if $𝔼[XX'] \gt 0$ (by Gouriéroux, Monfort, and Trognon (1984, Theorem 2), linear exponential families are the *only* pseudo-likelihoods universally consistent under CEF specification alone). (2) *Consistency and robust asymptotics*: Under i.i.d. $(Y _ {i}, X _ {i})$ with $𝔼[Y \mid X] = \exp(X'\beta _ {0})$, $𝑸 := 𝔼[\exp(X'\beta _ {0})XX'] \gt 0$ finite, $\Omega := 𝔼[(Y - \exp(X'\beta _ {0}))^{2}XX'] \lt \infty$, and the envelope condition $𝔼[\sup _ {\beta \in 𝒩}\exp(X'\beta)(1 + \Vert X\Vert^{2})] \lt \infty$ for a convex neighborhood $𝒩$ of $\beta _ {0}$ (finiteness of $𝑸$ at $\beta _ {0}$ alone gives neither the pointwise limits on $𝒩$ nor a Hessian envelope), global concavity of $Q _ {n}(\beta)$ yields $\widehat{\beta} \xrightarrow{p} \beta _ {0}$ without compactness (Newey and McFadden (1994, Theorem 2.7), applied on $𝒩$ and extended to the global maximizer by concavity), and Newey and McFadden (1994, Theorem 3.1) (Gouriéroux, Monfort, and Trognon (1984, Theorem 3)) gives $\sqrt{n}(\widehat{\beta} - \beta _ {0}) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1})$. Whenever $\mathop{\mathrm{var}}\nolimits[Y \mid X] \ne \exp(X'\beta _ {0})$ (over- or underdispersion), $\Omega = 𝔼[\mathop{\mathrm{var}}\nolimits(Y \mid X)XX'] \ne 𝑸$, so inverse-Hessian covariance $\widehat{𝑸} _ {n}^{-1}$ is inconsistent and the sandwich estimator $\widehat{𝑸} _ {n}^{-1}\widehat{\Omega} _ {n}\widehat{𝑸} _ {n}^{-1}$ is required. Note also that writing a nonparametric CEF as $𝔼[Y \mid X = x] = \exp(m(x))$ (Footnote 10) requires strict positivity $𝔼[Y \mid X = x] \gt 0$ on $\mathop{\mathrm{supp}}\nolimits(P _ {X})$ so $m(x) = \log 𝔼[Y \mid X = x] \gt -\infty$ is finite.

**Note.** Section 26.11 obtains the population first-order condition E[X(Y - exp(X'beta))] = 0 immediately before stating identification under the conditional expectation assumption. Footnote 10 notes the equivalent identity m(x) = log(E[Y &#124; X]). Section 26.11 Count Data. Source passage: Ch_26/Ch_26.md, lines 607-611; proof lines 601-605; manuscript p. 846.

**Note (references).** (1) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Santos Silva, J. M. C. and Silvana Tenreyro (2006): “The log of gravity,” *The Review of Economics and Statistics*, 88, 641-658. · [DOI 10.1162/rest.88.4.641](https://doi.org/10.1162/rest.88.4.641)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/PoissonQMLE.lean#L237-L321). Also: [`result_26_11_poisson_qmle_cef_specification_design_necessary`](../../../lean/Hansen_METRICS/Ch26/PoissonQMLE.lean#L323-L348)

---

### Definition (26.11 negative binomial regression model)

**Depends on:** Definition (26.11 count data and Poisson regression)

**Statement.**
For a greater degree of flexibility the Poisson model can be generalized. One approach, similar to mixed logit, is to treat the parameters as random variables, thereby obtaining a mixed probit model. One particular mixed model of importance is the negative binomial model which can be obtained as a mixed model as follows. Specify the Poisson parameter as $\lambda(X)=V \exp \left(X^{\prime} \beta\right)$ where $V$ is a random variable with a Gamma distribution. This is equivalent to treating the regression intercept as random with a log-Gamma distribution. Integrating out $V$, the resulting conditional distribution for $Y$ is Negative Binomial. The Negative Binomial is a popular model for count data regression and has the advantage that the CEF and variance are separately varying.

**Note (printed slip).** The second sentence prints 'thereby obtaining a mixed probit model'; in this generalization of Poisson count regression with random parameters, read 'mixed Poisson model'.

**Note (addendum).** Mathematical completion (derivation of Negative Binomial PMF and quadratic variance from Gamma–Poisson mixing): To identify the intercept in $X'\beta$, normalize the unobserved heterogeneity $V \mid X \sim \mathop{\mathrm{Gamma}}\nolimits(\alpha^{-1}, \alpha)$ (${\alpha \gt 0}$) to have unit mean $𝔼[V \mid X] = 1$ and variance $\mathop{\mathrm{var}}\nolimits[V \mid X] = \alpha$, with density $f _ {V}(v) = \frac{\alpha^{-1/\alpha}}{\Gamma(\alpha^{-1})}v^{\alpha^{-1}-1}e^{-v/\alpha}$ for $v \gt 0$ (`hansen_2022_probabilitystatistics :: Definition (3.17 gamma distribution)`). Writing $\mu := \exp(X'\beta) \gt 0$ and integrating $Y \mid (X, V) \sim \mathop{\mathrm{Poisson}}\nolimits(V\mu)$ over $v \in (0, \infty)$ via the substitution $t = v(\mu + \alpha^{-1})$ yields for every $j \in \lbrace0, 1, 2, \dots\rbrace$ the Negative Binomial (NB2) mass function $ℙ[Y = j \mid X] = \int _ {0}^{\infty} \frac{e^{-v\mu}(v\mu)^{j}}{j!}f _ {V}(v)\thinspace dv = \frac{\mu^{j}\alpha^{-1/\alpha}}{j!\thinspace\Gamma(\alpha^{-1})}\int _ {0}^{\infty} v^{j + \alpha^{-1} - 1}e^{-v(\mu + \alpha^{-1})}\thinspace dv = \frac{\Gamma(j + \alpha^{-1})}{\Gamma(j + 1)\Gamma(\alpha^{-1})}\bigl(\frac{\alpha^{-1}}{\alpha^{-1} + \mu}\bigr)^{\alpha^{-1}}\bigl(\frac{\mu}{\alpha^{-1} + \mu}\bigr)^{j}$ (Cameron and Trivedi (1998, Section 3.3)). By iterated expectations and the Law of Total Variance (`Theorem 2.1`; `hansen_2022_probabilitystatistics :: Theorem 4.14`), $𝔼[Y \mid X] = 𝔼[V\mu \mid X] = \mu = \exp(X'\beta)$ and $\mathop{\mathrm{var}}\nolimits[Y \mid X] = 𝔼[\mathop{\mathrm{var}}\nolimits(Y \mid X, V) \mid X] + \mathop{\mathrm{var}}\nolimits(𝔼[Y \mid X, V] \mid X) = 𝔼[V\mu \mid X] + \mu^{2}\mathop{\mathrm{var}}\nolimits[V \mid X] = \mu + \alpha\mu^{2} \gt \mu$ (strict overdispersion, converging to Poisson as ${\alpha \downarrow 0}$). Note that NB2 with *fixed* ${\alpha \gt 0}$ belongs to the linear exponential family (Gouriéroux, Monfort, and Trognon (1984, Table I)), and the joint NB2 QMLE of $(\beta, \alpha)$ remains consistent for $\beta$ when only $𝔼[Y \mid X] = \exp(X'\beta _ {0})$ is correctly specified (under the usual identification and regularity conditions): for every fixed $a = 1/\alpha$, the $m$-dependent part $a\log\frac{a}{a + m} + m _ {0}\log\frac{m}{a + m}$ of the expected log-density at conditional mean $m _ {0}$ has derivative $\frac{a(m _ {0} - m)}{m(a + m)}$ in $m$ and is uniquely maximized at $m = m _ {0}$, so $\beta _ {0}$ maximizes the expected NB2 log-likelihood for every $\alpha$; misspecification of $\mathop{\mathrm{var}}\nolimits[Y \mid X]$ or of the Gamma frailty law only invalidates the inverse-information covariance, which must then be replaced by a sandwich.

**Note.** Section 26.11 Count Data. Source passage: Ch_26/Ch_26.md, lines 613-613; manuscript p. 847.

**Note (references).** (1) Cameron, A. Colin and Pravin K. Trivedi (1998): *Regression Analysis of Count Data*, Cambridge University Press. · [DOI 10.1017/cbo9780511814365](https://doi.org/10.1017/cbo9780511814365) (2) Gourieroux, C., Monfort, A., and Trognon, A. (1984). "Pseudo Maximum Likelihood Methods: Theory." Econometrica, 52(3), 681–700. · [DOI 10.2307/1913471](https://doi.org/10.2307/1913471) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (26.12 BLP demand model and market share)

**Depends on:** Definition (26.7 mixed logit model and log-likelihood), Definition (26.7 Monte Carlo integration for mixed logit)

**Statement.**
A major development in the 1990s was the extension of conditional logit to models of aggregate market demand. Many of the ideas were developed in the seminal papers of Berry (1994) and Berry, Levinsohn, and Pakes (1995). For a review see Ackerberg, Benkard, Berry, and Pakes (2007). This model - widely known as the **BLP model** - has become popular in applied industrial organization. To discuss implementation we use as examples the applications in Berry, Levinsohn, and Pakes (1995) and Nevo (2001).

The context is market-level observations. A "market" is typically a time period matched with a location. For example, a market in Berry, Levinsohn, and Pakes (1995) is the United States for one calendar year. A market in Nevo (2001) is one of 65 U.S. cities for one quarter of a year. An observation contains a set of $J$ goods. In Berry, Levinsohn, and Pakes (1995) the goods are 997 distinct automobile models. In Nevo (2001) the goods are 25 ready-to-eat breakfast cereals. Observations typically include the price and sale quantities of each good, a set of characteristics of each good, and possibly information on demographic characteristics of the market population.

The model is derived from a conditional logit specification of individual behavior. The standard assumption is that each individual in the market purchases one of the $J$ goods or makes no purchase (the latter is called the outside alternative). This requires taking a stand on the number of individuals in the market. For example, in Berry, Levinsohn, and Pakes (1995) the number of individuals is the entire U.S. population. Their assumption is that each individual makes at most one automobile purchase during each calendar year. In Nevo (2001) the population is the number of individuals in each city. He assumes that each individual purchases a one-quarter (91-day) supply of one brand of breakfast cereal, or purchases no breakfast cereal (the outside alternative). By explicitly including the outside option as a choice these authors model aggregate demand. Alternatively, they could have excluded the outside option and examined choice among the $J$ goods. This would have modelled market shares (percentages of total purchases) but not aggregate demand. The trade-off is the need to take a stand on the number of individuals in the market.

The model is that each individual purchases one of a set of $J$ goods indexed $j=1, \ldots, J$ or an unobserved outside good. The utility from good $j$ takes a mixed logit form:

$$
    U _ {j}^{\ast}=X _ {j}^{\prime} \eta+\xi _ {j}+\varepsilon _ {j} \qquad (26.21)
$$

where $X _ {j}$ includes the price and characteristics of good $j$. The coefficient $\eta$ is random (specific to an individual) as in the mixed logit model. The variables $\xi _ {j}$ and $\varepsilon _ {j}$ are unobserved errors. $\xi _ {j}$ is market-level and $\varepsilon _ {j}$ is specific to the individual.

The market error $\xi _ {j}$ may contain unobserved product characteristics so is likely correlated with product price. Identification requires a vector of instruments $Z _ {j}$ which satisfy

$$
    𝔼\left[Z _ {j} \xi _ {j}\right]=0 . \qquad (26.22)
$$

Berry, Levinsohn, and Pakes (1995) recommend as instruments the non-price characteristics in $X _ {j}$, the sum of characteristics of goods sold by the same firm, and the sum of characteristics of goods sold by other firms. Nevo (2001) also includes the prices of goods in other markets, which is valid if demand shocks are uncorrelated across markets. There is considerable attention in the literature given to the choice and construction of instruments.

Write $\gamma=𝔼[\eta], V=\eta-\gamma$, and assume that $V$ has distribution $F(V \mid \alpha)$ with parameters $\alpha$ (typically $\mathrm{N}(0, \Sigma))$. Set

$$
    \delta _ {j}=X _ {j}^{\prime} \gamma+\xi _ {j} . \qquad (26.23)
$$

Since the model is mixed logit, (26.14) shows that the response probabilities given $\delta=\left(\delta _ {1}, \ldots, \delta _ {J}\right)$ are

$$
    P _ {j}(\delta, \alpha)=\int \frac{\exp \left(\delta _ {j}+X _ {j}^{\prime} V\right)}{\sum _ {\ell=1}^{J} \exp \left(\delta _ {\ell}+X _ {\ell}^{\prime} V\right)} d F(V \mid \alpha) d V .
$$

As discussed in Section 26.7 the integral in (26.14) is typically evaluated by numerical simulation. Let $\left\lbrace V _ {1}, \ldots, V _ {G}\right\rbrace$ be i.i.d. pseudo-random draws from $F(V \mid \alpha)$. The simulation estimator is

$$
    \widetilde{P} _ {j}(\delta, \alpha)=\frac{1}{G} \sum _ {g=1}^{G} \frac{\exp \left(\delta _ {j}+X _ {j}^{\prime} V _ {g}\right)}{\sum _ {\ell=1}^{J} \exp \left(\delta _ {\ell}+X _ {\ell}^{\prime} V _ {g}\right)} . \qquad (26.24)
$$

In each market we observe the quantity purchased $Q _ {j}$ of each good and we are assumed to know the number of individuals $M$. The **market share** of good $j$ is defined as $S _ {j}=Q _ {j} / M$ which is a direct estimate of the probability $P _ {j}$. If the number of individuals $M$ is large then $S _ {j}$ approximately equals $P _ {j}$ by the WLLN. The BLP approach assumes that $M$ is large enough that we can treat these two as equal. This implies the set of $J$ equalities

$$
    S _ {j}=\widetilde{P} _ {j}(\delta, \alpha) \qquad (26.25)
$$

where $S=\left(S _ {1}, \ldots, S _ {J}\right)$. The left side of (26.25) is the observed market share of good $j$ (that is, the ratio of sales to individuals in the market). The right side is the estimated probability that the good is selected given the market attributes and parameters. As there are $J$ elements in each of $\delta$ and $S$ (and $\widetilde{P} _ {j}(\delta, \alpha)$ is monotonically increasing in each element of $\delta$ ) there is a one-to-one and invertible mapping between $\delta$ and $S$. Thus given the market shares $S$ and parameters $\alpha$ we can numerically calculate the elements $\delta$ which solve the $J$ equations (26.25).

**Referenced equations:**

$$
    P _ {j}(w, x)=\int P _ {j}(w, x \mid \eta) d F(\eta \mid \alpha) . \qquad (26.14)
$$

**Note (printed slip).** The display for P_j(delta, alpha) prints the duplicated differential dF(V &#124; alpha) dV; read dF(V &#124; alpha) as in (26.14).

**Note (addendum).** In the display for P_j(delta, alpha) and in (26.24), the logit denominator sums only over the J inside goods ell = 1, ..., J, omitting the normalized outside good term 1 = exp(0) despite the model including an outside option with positive share 1 - sum\_{j=1}^J S_j. Without 1 + sum\_{ell=1}^J exp(delta_ell + X_ell' V) in the denominator, sum\_{j=1}^J tilde{P}\_j(delta, alpha) = 1 identically and tilde{P}(delta, alpha) is invariant to adding a constant to delta, so (26.25) cannot hold when the outside good has positive share and is not invertible (moreover, tilde{P}\_j is increasing in delta_j but decreasing in delta_ell for ell != j).

**Note (addendum).** Mathematical completion: Normalizing the outside option $j = 0$ to $U _ {0}^{\ast} = \varepsilon _ {0}$ ($\delta _ {0} = 0, X _ {0} = 0$) with $(\varepsilon _ {0}, \varepsilon _ {1}, \dots, \varepsilon _ {J}) \mid (X, \xi, V) \stackrel{\mathrm{i.i.d.}}{\sim} \text{Type I EV}$ and $V \perp (X, \xi)$ restores the outside-good term $1 = \exp(0)$ in the logit denominator so $s _ {jg}(\delta, \alpha) := \frac{\exp(\delta _ {j} + X _ {j}'V _ {g})}{1 + \sum _ {\ell=1}^{J}\exp(\delta _ {\ell} + X _ {\ell}'V _ {g})}$ ($j = 1, \dots, J$), $\widetilde{P} _ {j}(\delta, \alpha) = \frac{1}{G}\sum _ {g=1}^{G} s _ {jg}(\delta, \alpha)$, and $\widetilde{P} _ {0}(\delta, \alpha) := 1 - \sum _ {j=1}^{J}\widetilde{P} _ {j}(\delta, \alpha) = \frac{1}{G}\sum _ {g=1}^{G}\bigl(1 + \sum _ {\ell=1}^{J}\exp(\delta _ {\ell} + X _ {\ell}'V _ {g})\bigr)^{-1} \gt 0$. Existence and uniqueness of a finite mean-utility vector $\delta \in ℝ^{J}$ solving $S _ {j} = \widetilde{P} _ {j}(\delta, \alpha)$ ($j = 1, \dots, J$) require *strictly positive* observed shares for every inside good AND the outside option, i.e., $S \in \Delta _ {0}^{J} := \lbrace s \in (0, 1)^{J} : \sum _ {j=1}^{J} s _ {j} \lt 1\rbrace$ ($S _ {0} := 1 - \sum _ {j=1}^{J} S _ {j} \gt 0$; if $S _ {j} = 0$ in a finite consumer sample, no finite $\delta _ {j}$ solves (26.25)). For any fixed $\alpha$ and $V _ {1}, \dots, V _ {G}$, $\widetilde{P}(\cdot, \alpha) : ℝ^{J} \to \Delta _ {0}^{J}$ satisfies $\frac{\partial\widetilde{P} _ {j}}{\partial\delta _ {j}} = \frac{1}{G}\sum _ {g=1}^{G} s _ {jg}(1 - s _ {jg}) \gt 0$, $\frac{\partial\widetilde{P} _ {j}}{\partial\delta _ {\ell}} = -\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}s _ {\ell g} \lt 0$ ($\ell \ne j$), and strict row diagonal dominance $\bigl\vert\frac{\partial\widetilde{P} _ {j}}{\partial\delta _ {j}}\bigr\vert - \sum _ {\ell \ne j}\bigl\vert\frac{\partial\widetilde{P} _ {j}}{\partial\delta _ {\ell}}\bigr\vert = \sum _ {\ell=1}^{J}\frac{\partial\widetilde{P} _ {j}}{\partial\delta _ {\ell}} = \frac{1}{G}\sum _ {g=1}^{G} s _ {jg}s _ {0g} \gt 0$, so the Jacobian $\frac{\partial\widetilde{P}(\delta, \alpha)}{\partial\delta'}$ is nonsingular everywhere and $\widetilde{P}(\cdot, \alpha)$ is a global $C^{\infty}$ diffeomorphism onto $\Delta _ {0}^{J}$ (Berry (1994, Theorem)).

**Note.** Section 26.12 BLP Demand Model. Source passage: Ch_26/Ch_26.md, lines 621-667; manuscript p. 847-848.

**Note (references).** (1) Ackerberg, Daniel, C. Lanier Benkard, Steven Berry, and Ariel Pakes (2007): “Econometric tools for analyzing market outcomes,” in James J. Heckman and Edward E. Leamer (editors) *Handbook of Econometrics*, Volume 6A, 4171-4276, North Holland. · [DOI 10.1016/s1573-4412(07)06063-1](https://doi.org/10.1016/s1573-4412%2807%2906063-1) (2) Berry, Steven (1994): “Estimating discrete choice models of product differentiation,” *RAND Journal of Economics*, 25, 242-262. · [DOI 10.2307/2555829](https://doi.org/10.2307/2555829) (3) Berry, Steven, James Levinsohn, and Ariel Pakes (1995): “Automobile prices in market equilibrium,” *Econometrica*, 63, 841-890. · [DOI 10.2307/2171802](https://doi.org/10.2307/2171802) (4) Nevo, Aviv (2001): “Measuring market power in the ready-to-eat cereal industry” *Econometrica*, 69, 307-342. · [DOI 10.1111/1468-0262.00194](https://doi.org/10.1111/1468-0262.00194)

---

### Definition (26.12 BLP contraction mapping and nonlinear GMM estimator)

**Depends on:** Definition (26.12 BLP demand model and market share)

**Statement.**
Berry, Levinsohn, and Pakes (1995) show that the solution can be obtained by iterating on

$$
    \delta _ {j}^{i}=\delta _ {j}^{i-1}+\log S _ {j}-\log \widetilde{P} _ {j}\left(\delta^{i-1}, \alpha\right) . \qquad (26.26)
$$

The solution is an implicit set of $J$ equations $\delta _ {j}=\delta _ {j}(S, \alpha)$.

We combine $\delta _ {j}=\delta _ {j}(S, \alpha)$ with (26.23) to obtain the regression-like expression $\delta _ {j}(S, \alpha)=X _ {j}^{\prime} \gamma+\xi _ {j}$. Combined with (26.22) we obtain the moment equations

$$
    𝔼\left[Z _ {j}\left(\delta _ {j}(S, \alpha)-X _ {j}^{\prime} \gamma\right)\right]=0
$$

for $j=1, \ldots, J$.

Estimation is by nonlinear GMM. The observations are markets indexed $t=1, \ldots, T$, including quantities $Q _ {j t}$, prices and characteristics $X _ {j t}$, and instruments $Z _ {j t}$. Market shares are $S _ {j t}=Q _ {j t} / M _ {t}$, where $M _ {t}$ is the number of individuals in the market. Let $S _ {t}=\left(S _ {1 t}, \ldots, S _ {J t}\right)$. The moment equation is

$$
    \bar{g}(\gamma, \alpha)=\frac{1}{T J} \sum _ {t=1}^{T} \sum _ {j=1}^{J} Z _ {j t}\left(\delta _ {j t}\left(S _ {t}, \alpha\right)-X _ {j t}^{\prime} \gamma\right) .
$$

The GMM estimator $(\widehat{\gamma}, \widehat{\alpha})$ minimizes the criterion $\bar{g}(\gamma, \alpha)^{\prime} 𝑾 \bar{g}(\gamma, \alpha)$ for a weight matrix $𝑾$.

We mentioned earlier that observations may include demographic information. This can be incorporated as follows. We can add individual characteristics (e.g. income) to the utility model (26.21) as interactions with the product characteristics $X _ {j}$. Since individual characteristics are unobserved they can be treated as random but with a known distribution (taken from the known market-level demographic data). For example, Berry, Levinsohn, and Pakes (1995) treat individual income as log-normally distributed. These random variables are then treated jointly with the random coefficients with no effective change in the estimation method.

An asymptotic theory developed by Berry, Linton, and Pakes (2004) shows that this GMM estimator is consistent and asymptotically normal as $J \rightarrow \infty$ under certain assumptions. This means that the estimator can be applied in contexts with small $T$ and large $J$, as well as in contexts with large $T$.

**Referenced equations:**

$$
    U _ {j}^{\ast}=X _ {j}^{\prime} \eta+\xi _ {j}+\varepsilon _ {j} \qquad (26.21)
$$

$$
    𝔼\left[Z _ {j} \xi _ {j}\right]=0 . \qquad (26.22)
$$

$$
    \delta _ {j}=X _ {j}^{\prime} \gamma+\xi _ {j} . \qquad (26.23)
$$

$$
    S _ {j}=\widetilde{P} _ {j}(\delta, \alpha) \qquad (26.25)
$$

**Note (addendum).** Mathematical completion (proof of BLP contraction (26.26) and $\text{large-}J$ GMM regularity): (1) *Contraction mapping proof (Berry, Levinsohn, and Pakes (1995, Appendix I))*: With the outside-good denominator restored ($s _ {jg}(\delta) = \frac{\exp(\delta _ {j} + X _ {j}'V _ {g})}{1 + \sum _ {m=1}^{J}\exp(\delta _ {m} + X _ {m}'V _ {g})}$, $s _ {0g}(\delta) = 1 - \sum _ {m=1}^{J} s _ {mg}(\delta) \gt 0$) and $S _ {0}, S _ {1}, \dots, S _ {J} \gt 0$, define $T _ {j}(\delta) := \delta _ {j} + \log S _ {j} - \log\widetilde{P} _ {j}(\delta, \alpha)$ ($j = 1, \dots, J$). Differentiating gives strictly positive Jacobian entries $\frac{\partial T _ {j}}{\partial\delta _ {j}} = 1 - \frac{1}{\widetilde{P} _ {j}}\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}(1 - s _ {jg}) = \frac{\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}^{2}}{\widetilde{P} _ {j}} \gt 0$ and $\frac{\partial T _ {j}}{\partial\delta _ {\ell}} = \frac{\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}s _ {\ell g}}{\widetilde{P} _ {j}} \gt 0$ ($\ell \ne j$), whose $\ell _ {\infty}$ row sum satisfies $\sum _ {\ell=1}^{J}\bigl\vert\frac{\partial T _ {j}}{\partial\delta _ {\ell}}\bigr\vert = \frac{\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}(1 - s _ {0g})}{\widetilde{P} _ {j}} = 1 - \frac{\frac{1}{G}\sum _ {g=1}^{G} s _ {jg}s _ {0g}}{\widetilde{P} _ {j}} \lt 1$. Because $T$ is monotone and maps a compact invariant box $[\underline{\delta}, \overline{\delta}] \subset ℝ^{J}$ into itself on which $\sup _ {\delta \in [\underline{\delta}, \overline{\delta}]}\Vert DT(\delta)\Vert _ {\infty} \le \kappa \lt 1$, the Banach Contraction Mapping Theorem guarantees a unique fixed point $\delta(S, \alpha)$ and geometric convergence $\Vert\delta^{i} - \delta(S, \alpha)\Vert _ {\infty} \le \kappa^{i}\Vert\delta^{0} - \delta(S, \alpha)\Vert _ {\infty}$ (when $V \equiv 0$, $\delta _ {j}(S) = \log(S _ {j}/S _ {0})$ in closed form, Berry (1994)). (2) *GMM identification and large-*$J$ *asymptotics*: Point identification of $(\gamma, \alpha) \in ℝ^{k _ {X}+k _ {\alpha}}$ requires $\dim(Z _ {jt}) \ge k _ {X} + k _ {\alpha}$, $𝑾 \gt 0$ (or nonsingular on the Jacobian range), and full column rank of $𝔼\bigl[Z _ {jt}\bigl(\frac{\partial\delta _ {jt}(S _ {t}, \alpha _ {0})}{\partial\alpha'},\thinspace -X _ {jt}'\bigr)\bigr]$ (for fixed $\alpha$, $\widehat{\gamma}(\alpha)$ concentrates out via linear 2SLS/GMM). In the $J \to \infty$ ($\text{fixed-}T$) regime of Berry, Linton, and Pakes (2004, Theorem 2), consistency and $\sqrt{J}$-asymptotic normality require consumer market size $M _ {t}$ and simulation draws $G$ to satisfy $J^{2}/M _ {t} \to 0$ and $J^{2}/G \to 0$ so share-sampling and simulation nonlinearities in $\delta _ {jt}(S _ {t}, \alpha)$ are $o _ {p}(J^{-1/2})$.

**Note.** Section 26.12 BLP Demand Model. Source passage: Ch_26/Ch_26.md, lines 668-694; manuscript p. 848-849.

**Note (references).** (1) Berry, Steven (1994): “Estimating discrete choice models of product differentiation,” *RAND Journal of Economics*, 25, 242-262. · [DOI 10.2307/2555829](https://doi.org/10.2307/2555829) (2) Berry, Steven, James Levinsohn, and Ariel Pakes (1995): “Automobile prices in market equilibrium,” *Econometrica*, 63, 841-890. · [DOI 10.2307/2171802](https://doi.org/10.2307/2171802) (3) Berry, Steven, Oliver Linton, and Ariel Pakes (2004): “Limit theorems for estimating the parameters of differentiated product demand systems,” *Review of Economic Studies*, 71, 613-654. · [DOI 10.1111/j.1467-937x.2004.00298.x](https://doi.org/10.1111/j.1467-937x.2004.00298.x)

---

[Previous part](part_03.md) · End of [`ch26`](../ch26.md)
