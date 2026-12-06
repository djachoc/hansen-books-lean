[Econometrics: records](../README.md) / [`exercises_ch18`](README.md)

### Exercise 18.1

**Depends on:** Definition (18.2 difference and difference-in-difference estimators), Definition (18.2 basic difference-in-difference model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.1 In the text it was claimed that in a balanced sample individual-level fixed effects are orthogonal to any variable demeaned at the state level.

(a) Show this claim.
(b) Does this claim hold in unbalanced samples?
(c) Explain why this claim implies that the regressions

$$
    Y _ {i t}=\beta _ {0}+\beta _ {1} \mathit{State} _ {i}+\beta _ {2} \mathit{Time} _ {t}+\theta D _ {i t}+\varepsilon _ {i t}
$$

and

$$
    Y _ {i t}=\theta D _ {i t}+u _ {i}+\delta _ {t}+\varepsilon _ {i t}
$$

yield identical estimates of $\theta$.

**Note (addendum).** Mathematical completion (problem hypotheses): For parts (a)–(c) to hold as invoked in Section 18.2 (line 63), assume each individual $i \in \lbrace1, \dots, N\rbrace$ belongs to a *time-invariant* state $s(i) \in \lbrace1, \dots, S\rbrace$ across all periods $t$, and in parts (a)–(b) interpret "any variable demeaned at the state level" as a *state-period variable* $Z _ {i t} = Z _ {s(i),t}$ (constant across individuals within each state-period cell, such as $D _ {it} = \mathit{State} _ {i}\mathit{Time} _ {t}$) demeaned by subtracting its state sample mean $\bar{Z} _ {s(i)}$ (if $Z _ {i t}$ varied across individuals within a state with $\bar{Z} _ {i\cdot} \ne \bar{Z} _ {s(i)}$, an individual dummy would have nonzero inner product $T(\bar{Z} _ {i\cdot} - \bar{Z} _ {s(i)})$ with $Z _ {it} - \bar{Z} _ {s(i)}$ even in a balanced panel). In part (c), assume a balanced two-state, two-period panel ($\mathit{State} _ {i} \in \lbrace0, 1\rbrace$, $\mathit{Time} _ {t} \in \lbrace0, 1\rbrace$, $D _ {it} = \mathit{State} _ {i}\mathit{Time} _ {t}$) with at least one individual in each state ($N _ {0}, N _ {1} \ge 1$) so $\widehat{\theta}$ is uniquely defined in both regressions.

**Note.** Justifies the equivalence claimed in Example (Section 18.2 Minimum Wage in New Jersey) between the two-group two-period dummy regression (18.1) and the individual-level and time two-way fixed-effects regression (18.3) in a balanced panel. Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 330-343; manuscript p. 666-667.
