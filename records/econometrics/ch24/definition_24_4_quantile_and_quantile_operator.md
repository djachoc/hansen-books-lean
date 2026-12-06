[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.4 quantile and quantile operator)

**Depends on:** none

**Statement.**
The mean and median are measures of the central tendency of a distribution. A measure of the spread of the distribution is its quantiles. Recall that for $\tau \in[0,1]$ the $\tau^{th}$ quantile $q _ {\tau}$ of $Y$ is defined as the value such that $ℙ\left[Y \leq q _ {\tau}\right]=\tau$. The median is the special case $\tau=0.5$. It will be convenient to define the quantile operator $ℚ _ {\tau}[Y]$ as the solution to the equation

$$
    ℙ\left[Y \leq ℚ _ {\tau}[Y]\right]=\tau .
$$

**Note (addendum).** Mathematical completion: Although the text writes $\tau \in [0, 1]$, at $\tau = 0$ and $\tau = 1$ no finite solution $q _ {\tau} \in ℝ$ to $ℙ[Y \le q _ {\tau}] = \tau$ exists whenever the support of $Y$ is unbounded below or above respectively (e.g., $Y \sim \mathrm{N}(0, 1)$ has $0 \lt F(y) \lt 1$ for all $y \in ℝ$), and even for $\tau \in (0, 1)$ the equation $F(q _ {\tau}) = \tau$ has no solution if $F$ jumps across $\tau$ and an interval of solutions if $F$ is flat at height $\tau$. Restricting to $\tau \in (0, 1)$, the canonical generalized quantile (`hansen_2022_probabilitystatistics :: Definition 11.2`; van der Vaart (1998, Lemma 21.1)) is $ℚ _ {\tau}[Y] := \inf\lbrace y \in ℝ : F(y) \ge \tau\rbrace \in ℝ$, which satisfies the Galois connection $ℚ _ {\tau}[Y] \le y \iff \tau \le F(y)$ and $F(ℚ _ {\tau}[Y]-) \le \tau \le F(ℚ _ {\tau}[Y])$, solves $F(ℚ _ {\tau}[Y]) = \tau$ iff $\tau$ lies in the range of $F$ (automatic when $F$ is continuous), and is the unique solution to $F(q) = \tau$ iff $F(ℚ _ {\tau}[Y]) = \tau \lt F(ℚ _ {\tau}[Y] + \varepsilon)$ for all ${\varepsilon \gt 0}$ ($F(ℚ _ {\tau}[Y] - \varepsilon) \lt \tau$ always holds).

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 143-147; manuscript p. 792.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
