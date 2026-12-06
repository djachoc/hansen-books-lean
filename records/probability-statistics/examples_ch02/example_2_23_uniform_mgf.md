[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.23 uniform MGF)

**Depends on:** Definition 2.21, Definition 2.12

**Statement.**
**Example**: $U[0,1]$. The density is $f(x)=1$ for $0 \leq x \leq 1$. The MGF is

$$
    M(t)=\int _ {-\infty}^{\infty} \exp (t x) f(x) d x=\int _ {0}^{1} \exp (t x) d x=\frac{\exp (t)-1}{t}.
$$

**Note (addendum).** Mathematical completion: Because $\frac{\exp(t) - 1}{t}$ divides by zero at $t = 0$, the displayed quotient holds for $t \ne 0$, supplemented at $t = 0$ by $M(0) = \int _ {0}^{1}1\thinspace dx = 1$, which together form the entire real-analytic function $M(t) = \sum _ {k=0}^{\infty}\frac{t^{k}}{(k + 1)!}$ for all $t \in ℝ$ (`Result (3.8 uniform moments)`).

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1143-1147; manuscript p. 48.
