[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.18 number of replications)

**Depends on:** Procedure (9.18 Monte Carlo simulation)

**Statement.**
As discussed above the researcher must select the number of experiments $B$. Often this is called the number of **replications**.

**Note (addendum).** Mathematical completion: To guarantee that a simulated rejection probability $\widehat{P}$ estimates $p = G\text{-tail} \in (0, 1)$ within margin of error $\pm \epsilon$ at asymptotic confidence level $1 - \gamma$, `Result (9.18 precision of simulated rejection probabilities)` requires $B \ge \lceil \Phi^{-1}(1 - \gamma/2)^{2}p(1 - p)/\epsilon^{2} \rceil$ replications (for example, at $p = 0.05$ and $1 - \gamma = 0.95$, achieving $\epsilon = 0.005$ requires $B \ge \lceil \Phi^{-1}(0.975)^{2}(0.0475)/0.005^{2} \rceil = 7{,}299$ (with $\Phi^{-1}(0.975) = 1.95996\ldots$; the rounded value ${1.96}$ gives $\lceil 7{,}299.04 \rceil = 7{,}300$), motivating $B \ge 10{,}000$).

**Note.** The rest of the paragraph relates precision to the simulation cost and suggests 10,000 replications when feasible. Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 794-794; manuscript p. 242.
