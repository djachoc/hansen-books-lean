[Econometrics: records](../README.md) / [`exercises_ch14`](README.md)

### Exercise 14.13

**Depends on:** Definition (14.4 autocorrelations), Definition 14.6, Definition (14.20 MA(1) and MA(q) processes), Result (14.20 moments of MA(1) and MA(q) processes)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 14.13** Suppose that $Y _ {t}=e _ {t}+u _ {t}+\theta u _ {t-1}$ where $u _ {t}$ and $e _ {t}$ are mutually independent i.i.d. $(0,1)$ processes.

(a) Show that $Y _ {t}$ is a MA(1) process $Y _ {t}=\eta _ {t}+\psi \eta _ {t-1}$ for a white noise error $\eta _ {t}$.

(b) Find an expression for $\psi$ in terms of $\theta$.
(c) Suppose $\theta=1$. Find $\psi$.

**Hint (unverified, from source exercise, not a proof):**
Hint: Calculate the autocorrelation function of $Y _ {t}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Index $(u _ t) _ {t \in ℤ}$ and $(e _ t) _ {t \in ℤ}$ over $t \in ℤ$, and in parts (b) and (c) impose the invertibility condition ${\vert\psi\vert \le 1}$ (`Result (14.29 non-identification of MA and ARMA models)`) so that $\psi$ is uniquely determined rather than determined only up to reciprocal pair $\lbrace\psi, \psi^{-1}\rbrace$.

**Note.** The source hint sits immediately after part (a). Section 14.48 Exercises. Source passage: Ch_14/Ch_14.md, lines 2737-2739, 2741-2742; manuscript p. 509.
