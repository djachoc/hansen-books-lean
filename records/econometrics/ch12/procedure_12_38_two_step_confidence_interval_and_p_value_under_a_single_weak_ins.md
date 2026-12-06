[Econometrics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.38 two-step confidence interval and p-value under a single weak instrument)

**Depends on:** Result (12.38 worst-case local-to-zero t-statistic distribution and noncentral chi-square tail probability), Procedure (12.38 Stock-Yogo first-stage F test for weak instruments)

**Statement.**
The augmented procedure suggested here, only for the $\ell _ {2}=1$ case, is

1. Find $\mu _ {L}^{2}$ which solves $G\left(\mathrm{\nobreakspace F}, \mu _ {L}^{2}\right)=0.95$. In MATLAB, the solution is `mu2` when `ncx2cdf(F,1,mu2)` returns `0.95`.
2. Find $c$ which solves $G\left(\mu _ {L}^{2} / 4+c \mu _ {L}, \mu _ {L}^{2} / 4\right)=0.95$. In MATLAB, the command is `c=(ncx2inv(.95,1,mu2/4)-mu2/4)/sqrt(mu2)`
3. Report the confidence interval $\widehat{\beta} _ {2} \pm c s\left(\widehat{\beta} _ {2}\right)$ for $\beta _ {2}$.
4. For the t statistic $T=\left(\widehat{\beta} _ {2}-\beta _ {2}\right) / s\left(\widehat{\beta} _ {2}\right)$ the asymptotic p-value is

$$
    p=1-G\left(\frac{\mu _ {L}^{2}}{4}+\vert T\vert \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)+G\left(\frac{\mu _ {L}^{2}}{4}-\vert T\vert \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)
$$

which is computed in MATLAB by `T1=mu2/4+abs(T)*sqrt(mu2); T2=mu2/4-abs(T)*sqrt(mu2);` and `p=1-ncx2cdf(T1,1,mu2/4)+ncx2cdf(T2,1,mu2/4)`.

**Referenced equations:**

$$
    \begin{aligned}
    ℙ\left[\left\vert S _ {1}\right\vert \geq x\right] & =ℙ\left[\chi _ {1}^{2}\left(\frac{\mu^{2}}{4}\right) \geq \frac{\mu^{2}}{4}+x \mu\right]+ℙ\left[\chi _ {1}^{2}\left(\frac{\mu^{2}}{4}\right) \leq \frac{\mu^{2}}{4}-x \mu\right] \cr
    & =1-G\left(\frac{\mu^{2}}{4}+x \mu, \frac{\mu^{2}}{4}\right)+G\left(\frac{\mu^{2}}{4}-x \mu, \frac{\mu^{2}}{4}\right) \qquad (12.84)
    \end{aligned}
$$

**Proof.**
A more substantive extension, which we now discuss, reverses the steps. Unfortunately this discussion will be limited to the case $\ell _ {2}=1$. First, use the reduced form $F$ statistic to find a one-sided confidence interval for $\mu^{2}$ of the form $\left[\mu _ {L}^{2}, \infty\right)$. Second, use the lower bound $\mu _ {L}^{2}$ to calculate a critical value $c$ for $S _ {1}$ such that the 2SLS test has asymptotic size bounded below 0.05. This produces better size control than the Stock-Yogo procedure and produces more informative confidence intervals for $\beta _ {2}$. We now describe the steps in detail.

The first goal is to find a one-sided confidence interval for $\mu^{2}$. This is found by test inversion. As we described earlier, for any $\tau^{2}$ we reject $ℍ _ {0}: \mu^{2}=\tau^{2}$ in favor of $ℍ _ {1}: \mu^{2}\gt\tau^{2}$ if $\mathrm{F}\gt c$ where $G\left(c, \tau^{2}\right)=0.95$. Equivalently, we reject if $G\left(\mathrm{\nobreakspace F}, \tau^{2}\right)\gt0.95$. By the test inversion principle an asymptotic 95\% confidence interval $\left[\mu _ {L}^{2}, \infty\right)$ is the set of all values of $\tau^{2}$ which are not rejected. Since $G\left(\mathrm{\nobreakspace F}, \tau^{2}\right) \geq 0.95$ for all $\tau^{2}$ in this set, the lower bound $\mu _ {L}^{2}$ satisfies $G\left(\mathrm{\nobreakspace F}, \mu _ {L}^{2}\right)=0.95$, and is found numerically. In MATLAB, the solution is `mu2` when `ncx2cdf(F,1,mu2)` returns `0.95`.

The second goal is to find the critical value $c$ such that $ℙ\left(\left\vert S _ {1}\right\vert \geq c\right)=0.05$ when $\mu^{2}=\mu _ {L}^{2}$. From (12.84) this is achieved when

$$
    1-G\left(\frac{\mu _ {L}^{2}}{4}+c \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)+G\left(\frac{\mu _ {L}^{2}}{4}-c \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)=0.05 . \qquad (12.85)
$$

This can be solved as

$$
    G\left(\frac{\mu _ {L}^{2}}{4}+c \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)=0.95 .
$$

(The third term on the left-hand-side of (12.85) is zero for all solutions so can be ignored.) Using the non-central chi-square quantile function $Q(p, d)$, this $C$ equals

$$
    c=\frac{Q\left(0.95, \frac{\mu _ {L}^{2}}{4}\right)-\frac{\mu _ {L}^{2}}{4}}{\mu _ {L}} .
$$

For example, in MATLAB this is found as `c=(ncx2inv(.95,1,mu2/4)-mu2/4)/sqrt(mu2)`. 95\% confidence intervals for $\beta _ {2}$ are then calculated as $\widehat{\beta} _ {\mathrm{iv}} \pm c s\left(\widehat{\beta} _ {\mathrm{iv}}\right)$.

We can also calculate a p-value for the t-statistic $T$ for $\beta _ {2}$. This is

$$
    p=1-G\left(\frac{\mu _ {L}^{2}}{4}+\vert T\vert \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)+G\left(\frac{\mu _ {L}^{2}}{4}-\vert T\vert \mu _ {L}, \frac{\mu _ {L}^{2}}{4}\right)
$$

where the third term equals zero if $\vert T\vert \geq \mu _ {L} / 4$. In MATLAB, for example, this can be calculated by the commands

```matlab
T1 = mu2/4 + abs(T) * sqrt(mu2);
T2 = mu2/4 - abs(T) * sqrt(mu2);
p = -ncx2cdf(T1,1,mu2/4) + ncx2cdf(T2,1,mu2/4);
```

These confidence intervals and p-values will be larger than the conventional intervals and p-values, reflecting the incorporation of information about the strength of the instruments through the first-stage $F$ statistic. Also, by the Bonferroni bound these tests have asymptotic size bounded below 10\% and the confidence intervals have asymptotic converage exceeding 90\%, unlike the Stock-Yogo method which has size of 20\% and coverage of 80\%.

**Note (printed slip).** In the proof, the third line of the standalone MATLAB block prints `p = -ncx2cdf(T1,1,mu2/4) + ncx2cdf(T2,1,mu2/4);`, omitting the leading `1` before `-ncx2cdf(...)` (step 4 of the procedure prints `p=1-ncx2cdf(T1,1,mu2/4)+ncx2cdf(T2,1,mu2/4)`).

**Note (addendum).** Mathematical completion: **Two critical boundary regimes** in Steps 1–2 must be specified explicitly for mathematical correctness and Lean 4 formalization: (1) *Small-*$F$ *regime* $\mathrm{F} \le \chi _ {1, 0.95}^{2} \approx 3.8415$: Because $\mu^{2} \mapsto G(\mathrm{F}, \mu^{2})$ is continuous and strictly decreasing from $G(\mathrm{F}, 0) = F _ {\chi _ {1}^{2}}(\mathrm{F})$ to ${0}$ as $\mu^{2} \to \infty$, Step 1's equation $G(\mathrm{F}, \mu _ {L}^{2}) = 0.95$ admits a positive root $\mu _ {L}^{2} \gt 0$ **if and only if $\mathrm{F} \gt \chi _ {1, 0.95}^{2} \approx 3.8415$**! Whenever $\mathrm{F} \le 3.8415$, $G(\mathrm{F}, \tau^{2}) \le G(\mathrm{F}, 0) \le 0.95$ for all $\tau^{2} \ge 0$, so $\tau^{2} = 0$ is not rejected ($\mu _ {L}^{2} = 0$), $c = +\infty$, Step 3 MUST return the entire real line $(-\infty, \infty)$, and Step 4 returns $p = 1$—consistent with the Gleser and Hwang (1987, Theorem 1) and Dufour (1997, Theorem 3.1) impossibility theorem proving that any confidence set with uniform asymptotic coverage $1 - \alpha$ across $\mu \in ℝ$ must have infinite length with probability at least $1 - \alpha$ at $\mu = 0$! (2) *Large-*$F$ *regime* $\mathrm{F} \gt 91.908$ ($\mu _ {L}^{2} \gt 63.084$*) where the third term of (12.85) is NON-ZERO*: Contrary to the parenthetical remark in the proof that 'The third term on the left-hand-side of (12.85) is zero for all solutions so can be ignored', $G(\frac{\mu _ {L}^{2}}{4} - c\mu _ {L}, \frac{\mu _ {L}^{2}}{4}) = 0$ holds if and only if $\frac{\mu _ {L}^{2}}{4} - c\mu _ {L} \le 0 \iff Q(0.95, \frac{\mu _ {L}^{2}}{4}) \le \frac{\mu _ {L}^{2}}{2}$, which holds **if and only if $0 \lt \mu _ {L}^{2} \le 63.084$ (equivalently $3.8415 \lt \mathrm{F} \le 91.908$)**! For strong instruments with $\mu _ {L}^{2} \gt 63.084$ ($\mathrm{F} \gt 91.908$), $\frac{\mu _ {L}^{2}}{4} - c\mu _ {L} \gt 0$, and solving Step 2's truncated equation $G(\frac{\mu _ {L}^{2}}{4} + c\mu _ {L}, \frac{\mu _ {L}^{2}}{4}) = 0.95$ yields $c = \frac{(\mu _ {L}/2 + z _ {0.95} + o(1))^{2} - \mu _ {L}^{2}/4}{\mu _ {L}} \to z _ {0.95} \approx 1.6449$ as $\mu _ {L} \to \infty$ (a *90%* two-sided normal interval!) rather than solving the full two-tailed equation (12.85), whose root converges properly to $z _ {0.975} \approx 1.9600$! (3) *Rigorous Bonferroni coverage proof*: With $\mu _ {L}^{2} := 0$ ($c := +\infty$) for $\mathrm{F} \le 3.8415$ and $c = c(\mu _ {L}^{2})$ solving the full equation (12.85) for $\mathrm{F} \gt 3.8415$, note that $\mu^{2} \mapsto c(\mu^{2})$ is strictly decreasing (since $\vert S _ {1}(\mu)\vert$ is stochastically decreasing in $\vert\mu\vert$); on the asymptotic $\text{probability-}{0.95}$ event $E _ {n} := \lbrace\mu _ {L}^{2} \le \mu^{2}\rbrace$, we have $c(\mu _ {L}^{2}) \ge c(\mu^{2})$, so $\limsup _ {n \to \infty}ℙ _ {\rho, \mu}(\beta _ {2} \notin \widehat{\beta} _ {2} \pm c(\mu _ {L}^{2})s(\widehat{\beta} _ {2})) \le \lim _ {n \to \infty}ℙ _ {\mu}(E _ {n}^{c}) + \lim _ {n \to \infty}ℙ _ {\rho, \mu}(\vert T\vert \gt c(\mu^{2})) \le 0.05 + 0.05 = 0.10$ (asymptotic coverage $\ge 90{\char"25}$; Lee, McCrary, Moreira, and Porter (2022, Theorem 1) eliminate the $5{\char"25}$ Bonferroni loss via their exact single-step $t F$ critical-value function!).

**Note.** The derivation inverting the first-stage noncentral chi-square CDF for $\mu _ L^2$ and solving (12.85) for the adjusted critical value and p-value precedes the four-step summary. Section 12.38 Testing for Weak Instruments. Source passage: Ch_12/Ch_12.md, lines 3180-3191; proof lines 3140-3178; manuscript p. 398.

**Note (references).** (1) Dufour, Jean-Marie (1997): “Some impossibility theorems in econometrics with applications to structural and dynamic models,” *Econometrica*, 65, 1365-1387. · [DOI 10.2307/2171740](https://doi.org/10.2307/2171740) (2) Gleser, Leon Jay and Jiunn Tzon Hwang (1987): “The nonexistence of 100(1 − α)% confidence sets of finite expected diameter in errors-in-variables and related models,” *The Annals of Statistics*, 15, 1351-1362. · [DOI 10.1214/aos/1176350597](https://doi.org/10.1214/aos/1176350597) (3) Lee, David S., Justin McCrary, Marcelo J. Moreira, and Jack Porter (2022): “Valid t-ratio inference for IV,” *American Economic Review*, 112, 3260-3290. · [DOI 10.1257/aer.20211063](https://doi.org/10.1257/aer.20211063)
