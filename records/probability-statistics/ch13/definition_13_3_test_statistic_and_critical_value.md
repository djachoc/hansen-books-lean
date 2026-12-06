[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.3 test statistic and critical value)

**Depends on:** Definition (13.3 acceptance and rejection regions)

**Statement.**
An alternative way to express a decision rule is to construct a real-valued function of the data called a **test statistic**

$$
    T=T\left(X _ {1}, \ldots, X _ {n}\right)
$$

together with a **critical region** $C$. The statistic and critical region are constructed so that $T \in C$ for all samples in $S _ {1}$ and $T \notin C$ for all samples in $S _ {0}$. For many tests the critical region can be simplified to a **critical value** $c$, where $T \leq c$ for all samples in $S _ {0}$ and $T\gt c$ for all samples in $S _ {1}$. This is typical for most one-sided tests and most two-sided tests of multiple hypotheses. Two-sided tests of a scalar hypothesis typically take the form $\vert T\vert\gt c$ so the critical region is $C=\lbrace x:\vert x\vert\gt c\rbrace$.

**Note (addendum).** Mathematical completion: Well-posedness requires the test statistic $T : 𝒳^{n} \to ℝ$ (or $T : 𝒳^{n} \to [-\infty, +\infty]$) to be Borel measurable and the critical region $C \in ℬ(ℝ)$ to be a Borel set so that $S _ {1} = T^{-1}(C)$ and $S _ {0} = T^{-1}(ℝ \setminus C)$ are measurable events; when $T$ involves random denominators (such as $s^{2}$ in `Definition (13.8 t statistic for a mean)`), $T$ must either be assigned a measurable fallback convention on the zero-denominator event or evaluated under laws for which that event has probability zero. For symmetric two-sided critical regions $C = \lbrace x \in ℝ : \vert x\vert \gt c\rbrace$ (`hansen_2022_econometrics :: Definition (9.2 absolute t-statistic)`), one restricts to $c \ge 0$ (for $c \lt 0$, $C = ℝ$ rejects identically).

**Note.** Section 13.3 Acceptance and Rejection. Source passage: Ch_13/Ch_13.md, lines 69-75; manuscript p. 274.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
