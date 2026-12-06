[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.15 p-value)

**Depends on:** Definition (13.4 null sampling distribution)

**Statement.**
Suppose we use a test which has the form: "Reject $ℍ _ {0}$ when $T\gt c$". How should we report our result? Should we report only "Accept" or "Reject"? Should we report the value of $T$ and the critical value $c$? Or, should we report the value of $T$ and the null distribution of $T$?

A simple choice is to report the **p-value**, which is

$$
    p=1-G _ {0}(T)
$$

where $G _ {0}(x)$ is the null sampling distribution.

**Note (addendum).** Mathematical completion: For a general (possibly discrete or mixed) upper-tail test statistic $T$ under $F _ {0}$, the valid finite-sample p-value is $p^{\ast}(t) := ℙ _ {F _ {0}}[T \ge t] = 1 - G _ {0}(t-)$ (and $p^{\ast}(t) := \sup _ {F _ {0} \in ℱ _ {0}} ℙ _ {F _ {0}}[T \ge t]$ for a composite null $ℱ _ {0}$), which agrees with the printed formula $p(t) = 1 - G _ {0}(t)$ whenever $G _ {0}$ is continuous at $t$ (compare the large-sample counterpart in `hansen_2022_econometrics :: Definition (9.7 asymptotic p-value)` and `hansen_2022_econometrics :: Result (9.7 uniform null limit of the p-value)`). *Exact* $\mathrm{Uniform}(0, 1)$ *characterization and discrete stochastic dominance*: (1) $\mathrm{Uniform}(0, 1)$ *exactness iff* $G _ {0}$ *is continuous*: Under $F _ {0}$, $p(T) = 1 - G _ {0}(T) \sim \mathrm{Uniform}(0, 1)$ (equivalently $p^{\ast}(T) \sim \mathrm{Uniform}(0, 1){}$) **if and only if $G _ {0}$ is continuous on $ℝ$**. Indeed, if $G _ {0}$ is continuous, then for every $\alpha \in (0, 1)$, letting $q = G _ {0}^{-1}(1 - \alpha)$, the Galois equivalence $G _ {0}(T) \ge 1 - \alpha \iff T \ge q$ (van der Vaart (1998, Lemma 21.1)) and continuity give $ℙ _ {F _ {0}}[p(T) \le \alpha] = ℙ _ {F _ {0}}[T \ge q] = 1 - G _ {0}(q-) = 1 - G _ {0}(q) = \alpha$. Conversely, if $G _ {0}$ jumps at $x _ {0} \in ℝ$ with $\Delta := G _ {0}(x _ {0}) - G _ {0}(x _ {0}-) \gt 0$, then $ℙ _ {F _ {0}}[p(T) = 1 - G _ {0}(x _ {0})] \ge \Delta \gt 0$ and $ℙ _ {F _ {0}}[p^{\ast}(T) = 1 - G _ {0}(x _ {0}-)] \ge \Delta \gt 0$ (and neither $p(T)$ nor $p^{\ast}(T)$ ever enters $(1 - G _ {0}(x _ {0}), 1 - G _ {0}(x _ {0}-)){}$), contradicting atomlessness of $\mathrm{Uniform}(0, 1)$. (2) *Super-uniformity for discrete/general* $G _ {0}$: Without continuity, $p^{\ast}(T) = 1 - G _ {0}(T-)$ satisfies $ℙ _ {F _ {0}}[p^{\ast}(T) \le \alpha] \le \alpha$ for **every** $\alpha \in [0, 1]$ (first-order stochastic dominance over $\mathrm{Uniform}(0, 1){}$): for $\alpha \in (0, 1)$, let $A _ {\alpha} := \lbrace t \in ℝ : G _ {0}(t-) \ge 1 - \alpha\rbrace$ and $t _ {\alpha} := \inf A _ {\alpha}$; if $A _ {\alpha} = \emptyset$ the probability is ${0 \le \alpha}$, if $t _ {\alpha} \in A _ {\alpha}$ then $A _ {\alpha} = [t _ {\alpha}, \infty)$ has probability $1 - G _ {0}(t _ {\alpha}-) \le \alpha$, and if $t _ {\alpha} \notin A _ {\alpha}$ then $A _ {\alpha} = (t _ {\alpha}, \infty)$ with $G _ {0}(t _ {\alpha}) = \lim _ {t \downarrow t _ {\alpha}} G _ {0}(t-) \ge 1 - \alpha$, giving probability $1 - G _ {0}(t _ {\alpha}) \le \alpha$. By contrast, applying $1 - G _ {0}(T)$ to discrete $T$ violates size control at atoms: for $T \sim \mathrm{Bernoulli}(0.5)$, $1 - G _ {0}(1) = 0$, so $ℙ _ {F _ {0}}[1 - G _ {0}(T) \le 0.05] = 0.5 \gt 0.05$.

**Note.** Section 13.15 P-Value. Source passage: Ch_13/Ch_13.md, lines 588-596; manuscript p. 289-290.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
