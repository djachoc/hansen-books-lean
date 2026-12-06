[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Result (14.6 interval for an asymptotically normal t-ratio)

**Depends on:** Definition (14.3 normal-based interval), Definition 14.5

**Regime.** The estimator centered at the true parameter and divided by its standard error converges in distribution to the standard normal. No separate moment condition is stated.

**Delivers.** Coverage of the normal-based parameter interval converges to the nominal level.

**Statement.**
Suppose we have a parameter $\theta$, an estimator $\widehat{\theta}$, and a standard error $s(\widehat{\theta})$. Assume that they satisfy a central limit theorem

$$
    T=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \xrightarrow[d]{ } \mathrm{N}(0,1) \text {. }
$$

The interval (14.2) equals

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] .
$$

This shows that the interval $C$ is a $1-\alpha$ asymptotic confidence interval.

**Referenced equations:**

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.2)
$$

**Proof.**
Using the same steps as in the previous sections, the coverage probability is

$$
    \begin{aligned}
    ℙ[\theta \in C] & =ℙ\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}) \leq \theta \leq \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \cr
    & =ℙ\left[-Z _ {1-\alpha / 2} \leq \frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \leq Z _ {1-\alpha / 2}\right] \cr
    & =ℙ\left[Z _ {\alpha / 2} \leq T \leq Z _ {1-\alpha / 2}\right] \cr
    & =G _ {n}\left(Z _ {1-\alpha / 2} \mid F\right)-G _ {n}\left(Z _ {\alpha / 2} \mid F\right) \cr
    & \rightarrow \Phi\left(Z _ {1-\alpha / 2}\right)-\Phi\left(Z _ {\alpha / 2}\right) \cr
    & =1-\frac{\alpha}{2}-\frac{\alpha}{2}=1-\alpha .
    \end{aligned}
$$

In the fourth line, $G _ {n}(x \mid F)$ is the sampling distribution of $T$.

**Note (addendum).** Mathematical completion: Complete hypotheses, proof steps, and nonlinear scope (`hansen_2022_econometrics :: Theorem 7.11`; `hansen_2022_econometrics :: Theorem 7.12`; `hansen_2022_econometrics :: Result (7.12 distribution of the absolute standard normal)`): (1) *Indispensable positivity hypothesis* $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$: Assume $\alpha \in (0, 1)$ and measurable statistics $(\widehat{\theta} _ {n}, s(\widehat{\theta} _ {n}))$ satisfying $T _ {n} = (\widehat{\theta} _ {n} - \theta)/s(\widehat{\theta} _ {n}) \xrightarrow{d} \mathrm{N}(0, 1)$ *and* $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$ as $n \to \infty$. Notice that $T _ {n} \xrightarrow{d} \mathrm{N}(0, 1)$ alone does *not* imply $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$: if $\sqrt{n}(\widehat{\theta} _ {n} - \theta) \xrightarrow{d} \mathrm{N}(0, 1)$ and one sets $s(\widehat{\theta} _ {n}) := -n^{-1/2} \lt 0$, then $T _ {n} \xrightarrow{d} -\mathrm{N}(0, 1) \stackrel{d}{=} \mathrm{N}(0, 1)$ still holds, yet $L _ {n} \gt U _ {n}$ so $C _ {n} = [L _ {n}, U _ {n}] = \varnothing$ has coverage $0 \ne 1 - \alpha$! Under $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$, on $A _ {n} := \lbrace s(\widehat{\theta} _ {n}) \gt 0\rbrace$ dividing by $s(\widehat{\theta} _ {n}) \gt 0$ preserves inequalities and gives $\vert ℙ[\theta \in C _ {n}] - ℙ[Z _ {\alpha/2} \le T _ {n} \le Z _ {1-\alpha/2}]\vert \le ℙ[A _ {n}^{c}] \to 0$. (2) *Portmanteau continuity at* $\pm Z _ {1-\alpha/2}$: The fourth line writes $ℙ[Z _ {\alpha/2} \le T _ {n} \le Z _ {1-\alpha/2}] = G _ {n}(Z _ {1-\alpha/2} \mid F) - G _ {n}(Z _ {\alpha/2} \mid F)$, omitting $+ℙ[T _ {n} = Z _ {\alpha/2}]$ when $G _ {n}$ jumps at $Z _ {\alpha/2}$. Passing to the limit $\Phi(Z _ {1-\alpha/2}) - \Phi(Z _ {\alpha/2}) = 1 - \alpha$ holds by `Definition 8.1` and van der Vaart (1998, Lemma 2.2) because $\mathrm{N}(0, 1)$ has zero boundary mass $ℙ[\mathrm{N}(0, 1) \in \lbrace Z _ {\alpha/2}, Z _ {1-\alpha/2}\rbrace] = 0$ (so $ℙ[T _ {n} = Z _ {\alpha/2}] \to 0$; for a limit $\xi$ with an atom at $c$, $T _ {n} = c + 1/n \xrightarrow{d} c$ has $ℙ[T _ {n} \le c] = 0 \not\to 1$). (3) *Delta-method parameters and breakdown at singularities*: For smooth functions $\theta = g(\beta)$ of an estimator $\sqrt{n}(\widehat{\beta} _ {n} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽)$ with $\widehat{𝑽} _ {n} \xrightarrow{p} 𝑽$, `Theorem 8.8`, `Theorem 8.7`, and van der Vaart (1998, Theorem 3.1) validate (14.2) with $\widehat{\theta} _ {n} = g(\widehat{\beta} _ {n})$ and $s(\widehat{\theta} _ {n}) = n^{-1/2}\sqrt{\nabla g(\widehat{\beta} _ {n})'\widehat{𝑽} _ {n}\nabla g(\widehat{\beta} _ {n})}$ whenever $g$ is continuously differentiable near $\beta$ with $\nabla g(\beta)'𝑽\nabla g(\beta) \gt 0$ (`hansen_2022_econometrics :: Theorem 9.1`), whereas (14.2) fails asymptotic nominal coverage if $\nabla g(\beta) = 0$ (producing a second-order $\chi^{2}$ mixture limit; van der Vaart (1998, Example 3.7)) or if $g$ is only directionally differentiable at $\beta$, such as $g(\beta) = \max(\beta, 0)$ at $\beta = 0$ (Fang and Santos (2019, Theorem 2.1)).

**Note.** The calculation between the interval formula and the concluding sentence uses the CDF of the t-ratio and its standard normal limit, whose CDF is denoted by Phi. Section 14.6 Confidence Intervals for Estimated Parameters. Source passage: Ch_14/Ch_14.md, lines 164-174, 191-191; proof lines 176-189; manuscript p. 299.

**Note (references).** (1) Fang, Z. and Santos, A. (2019). "Inference on Directionally Differentiable Functions." Review of Economic Studies 86(1), 377–412. · [DOI 10.1093/restud/rdy049](https://doi.org/10.1093/restud/rdy049) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/ExactAndAsymptoticIntervals.lean#L157-L265)
