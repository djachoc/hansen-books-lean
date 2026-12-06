[Econometrics: records](../README.md) / [`exercises_ch25`](README.md)

### Exercise 25.7

**Depends on:** Definition (25.5 binary choice log-likelihood and MLE), Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.5 binary choice score and Hessian)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 25.7**

(a) Verify equations (25.6) and (25.7).
(b) Verify the assertion that $H(x)\gt0$ implies that $ℋ _ {n}(\beta)\gt0$ globally in $\beta$.
(c) Verify the assertion that part (b) implies that $\ell _ {n}(\beta)$ is globally concave in $\beta$.

**Referenced equations:**

$$
    \begin{aligned}
    S _ {n}(\beta) & =\frac{\partial}{\partial \beta} \ell _ {n}(\beta)=\sum _ {i=1}^{n} Z _ {i} h\left(Z _ {i}^{\prime} \beta\right)  \qquad (25.6)
    \end{aligned}
$$

$$
    \begin{aligned}
    ℋ _ {n}(\beta) & =-\frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell _ {n}(\beta)=\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} H\left(Z _ {i}^{\prime} \beta\right) . \qquad (25.7)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y _ {i} \in \lbrace0, 1\rbrace$, $Z _ {i} = (2Y _ {i} - 1)X _ {i}$, and $G \in C^{2}(ℝ)$ with $G(x) \gt 0$ for all $x \in ℝ$. Crucially, in part (b), strict positivity $H(x) \gt 0$ on $ℝ$ alone guarantees only positive semidefiniteness $ℋ _ {n}(\beta) \ge 0$; strict positive definiteness $ℋ _ {n}(\beta) \gt 0$ globally on $ℝ^{k}$ (and strict concavity in part (c)) additionally requires the omitted full-rank design condition $\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits([X _ {1}, \dots, X _ {n}]^{\prime}) = k$).

**Note.** Asks to verify (25.6)-(25.7) and the concavity assertions in Result (25.5 global concavity of probit and logit log-likelihoods). Section 25.15 Exercises. Source passage: Ch_25/Ch_25.md, lines 770-774; manuscript p. 827.
