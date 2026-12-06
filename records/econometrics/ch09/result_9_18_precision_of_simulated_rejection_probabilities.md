[Econometrics: records](../README.md) / [`ch09`](README.md)

### Result (9.18 precision of simulated rejection probabilities)

**Depends on:** Example (9.18 simulated test size), Definition (9.18 number of replications)

**Regime.** Independent identically distributed simulation replications with Bernoulli rejection indicators.

**Delivers.** Unbiasedness and standard error of the simulated rejection probability.

**Statement.**
In particular, it is simple to make inferences about rejection probabilities from statistical tests, such as the percentage estimate reported in (9.15).
The random variable $\mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace$ is i.i.d. Bernoulli, equalling 1 with probability $p=𝔼\left[\mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace\right]$.
The average (9.15) is therefore an unbiased estimator of $p$ with standard error $s(\widehat{p})=\sqrt{p(1-p) / B}$. As $p$ is unknown, this may be approximated by replacing $p$ with $\widehat{p}$ or with an hypothesized value.

**Referenced equations:**

$$
    \widehat{P}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace, \qquad (9.15)
$$

**Proof.**
The random variable $\mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace$ is i.i.d. Bernoulli, equalling 1 with probability $p=𝔼\left[\mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace\right]$.

**Note (printed slip).** The simulated rejection frequency is written P̂ in (9.15) and p̂ in the standard-error formulas; both denote the same average.

**Note (addendum).** Mathematical completion: Across independent Monte Carlo replications $b = 1, \dots, B$, the indicators $I _ {b} := \mathbb{1}\lbrace T _ {b} \ge 1.96\rbrace \in \lbrace0, 1\rbrace$ are i.i.d. $\mathop{\mathrm{Bernoulli}}\nolimits(p)$ with $p = ℙ _ {F}[T _ {b} \ge 1.96] \in [0, 1]$, so $B\widehat{P} = \sum _ {b=1}^{B}I _ {b} \sim \mathop{\mathrm{Binomial}}\nolimits(B, p)$ (`hansen_2022_probabilitystatistics :: Result (3.4 binomial moments)`). Linearity of expectation and independence give $𝔼[\widehat{P}] = p$ and $\mathop{\mathrm{var}}\nolimits[\widehat{P}] = \frac{p(1 - p)}{B} \le \frac{1}{4B}$ (since $p(1 - p) \le 1/4$ on $[0, 1]$), with $\text{finite-}B$ Hoeffding concentration $ℙ[\vert\widehat{P} - p\vert \ge \epsilon] \le 2e^{-2B\epsilon^{2}}$ for all ${\epsilon \gt 0}$ (Boucheron, Lugosi, and Massart (2013, Theorem 2.8), applied to $I _ {b}$ and to $1 - I _ {b}$, adding the two one-sided tails). When $0 \lt p \lt 1$, as $B \to \infty$, $\sqrt{B}(\widehat{P} - p) \xrightarrow{d} \mathrm{N}(0, p(1 - p))$ (`hansen_2022_probabilitystatistics :: Theorem 11.5`) and $\widehat{P}(1 - \widehat{P}) \xrightarrow{p} p(1 - p) \gt 0$, so $(\widehat{P} - p)/\sqrt{\widehat{P}(1 - \widehat{P})/B} \xrightarrow{d} \mathrm{N}(0, 1)$ (whereas on the $\text{finite-}B$ boundary event $\lbrace\widehat{P} \in \lbrace0, 1\rbrace\rbrace$ the plug-in standard error vanishes, which replacing $p$ by a hypothesized $p _ {0} \in (0, 1)$ avoids).

**Note.** The middle sentence of the passage identifies the independent Bernoulli indicators whose average is (9.15). Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 797-799; proof lines 798-798; manuscript p. 242.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L338-L411)
