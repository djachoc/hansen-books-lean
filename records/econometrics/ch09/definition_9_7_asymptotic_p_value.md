[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.7 asymptotic p-value)

**Depends on:** Definition (9.3 asymptotic null distribution), Definition (9.3 significance level and asymptotic critical value)

**Statement.**
The answer is to report what is known as the **asymptotic p-value**

$$
    p=1-G(T) .
$$

Since the distribution function $G$ is monotonically increasing, the p-value is a monotonically decreasing function of $T$ and is an equivalent test statistic. Instead of rejecting $ℍ _ {0}$ at the significance level $\alpha$ if $T\gt c$, we can reject $ℍ _ {0}$ if $p\lt\alpha$. Thus it is sufficient to report $p$, and let the reader decide. In practice, the p-value is calculated numerically. For example, in MATLAB the command is `2*(1-normalcdf(abs(t)))`.

It is instructive to interpret $p$ as the **marginal significance level**: the smallest value of $\alpha$ for which the test $T$ "rejects" the null hypothesis. That is, $p=0.11$ means that $T$ rejects $ℍ _ {0}$ for all significance levels greater than 0.11, but fails to reject $ℍ _ {0}$ for significance levels less than 0.11.

**Note (printed slip).** The MATLAB command printed for the p-value calls normalcdf; the MATLAB function for the normal distribution function is normcdf.

**Note (addendum).** Mathematical completion: For a general right-continuous nondecreasing CDF $G$ and critical value $c(\alpha) := G^{-1}(1 - \alpha) = \inf\lbrace u \in ℝ : G(u) \ge 1 - \alpha\rbrace$ ($\alpha \in (0, 1){}$), the Galois equivalence $G(t) \ge 1 - \alpha \iff t \ge c(\alpha)$ gives $\lbrace p \lt \alpha\rbrace = \lbrace G(T) \gt 1 - \alpha\rbrace \subseteq \lbrace T \ge c(\alpha)\rbrace$ and $\lbrace T \gt c(\alpha)\rbrace \subseteq \lbrace G(T) \ge 1 - \alpha\rbrace = \lbrace p \le \alpha\rbrace$; the exact sample-by-sample equivalence $\lbrace p \lt \alpha\rbrace = \lbrace T \gt c(\alpha)\rbrace$ and the marginal-significance identity $p = 1 - G(T) = \inf\lbrace\alpha \in (0, 1) : T \gt c(\alpha)\rbrace$ hold whenever $G$ is continuous on $ℝ$ and strictly increasing on $\lbrace u \in ℝ : 0 \lt G(u) \lt 1\rbrace$ (`hansen_2022_probabilitystatistics :: Result (13.15 p-value rejection rule)`).

**Note.** Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 180-188; manuscript p. 227.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
