[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition (2.21 truncated distribution)

**Depends on:** Definition 2.7, Definition 2.9

**Statement.**
If $X$ is a random variable with distribution $F(x)$ and $X$ is truncated to satisfy $X \leq c$ (truncated from above) then the truncated distribution function is

$$
    F^{\ast}(x)=ℙ[X \leq x \mid X \leq c]=\left\lbrace\begin{array}{cl}
    \frac{F(x)}{F(c)}, & x\lt c \cr
    1, & x \geq c .
    \end{array}\right.
$$

If $F(x)$ is continuous then the density of the truncated distribution is

$$
    f^{\ast}(x)=f(x \mid X \leq c)=\frac{f(x)}{F(c)}
$$

for $x \leq c$.

If $X$ is truncated to satisfy $X \geq c$ (truncated from below) then the truncated distribution and density functions are

$$
    F^{\ast}(x)=ℙ[X \leq x \mid X \geq c]=\left\lbrace\begin{array}{cl}
    0, & x\lt c \cr
    \frac{F(x)-F(c)}{1-F(c)}, & x \geq c
    \end{array}\right.
$$

and

$$
    f^{\ast}(x)=f(x \mid X \geq c)=\frac{f(x)}{1-F(c)}
$$

for $x \geq c$.

**Note (addendum).** Mathematical completion: (1) *Conditioning-event positivity*: Upper truncation ($X \le c$) requires $F(c) = ℙ[X \le c] \gt 0$, and lower truncation ($X \ge c$) requires $ℙ[X \ge c] = 1 - F(c-) \gt 0$ (which reduces to $F(c) \lt 1$ when $F$ is continuous at $c$), so conditional probabilities (Definition 1.3) do not divide by zero. (2) *Atoms at* $c$ *in lower truncation*: For a general (possibly discrete or mixed) CDF $F$ with $ℙ[X = c] \gt 0$, $\lbrace X \le x\rbrace \cap \lbrace X \ge c\rbrace = \lbrace c \le X \le x\rbrace$ for $x \ge c$, so $ℙ[X \le x \mid X \ge c] = \frac{F(x) - F(c-)}{1 - F(c-)}$ (whereas the printed ratio $\frac{F(x) - F(c)}{1 - F(c)}$ equals $ℙ[X \le x \mid X \gt c]$ when $F(c) \lt 1$, and agrees with $ℙ[X \le x \mid X \ge c]$ iff $ℙ[X = c] = 0$). (3) *Truncated densities*: Existence of $f^{\ast}(x)$ requires $X$ to be *absolutely continuous* with density $f$ (not merely continuous $F$ as written), with $f^{\ast}(x) = \frac{f(x)}{F(c)}\mathbb{1} _ {(-\infty, c]}(x)$ for upper truncation and $f^{\ast}(x) = \frac{f(x)}{1 - F(c)}\mathbb{1} _ {[c, \infty)}(x)$ for lower truncation; compare companion `hansen_2022_econometrics :: Definition (27.2 truncated distribution)`.

**Note.** Section 2.21 Truncated Distributions. Source passage: Ch_02/Ch_02.md, lines 1043-1058, 1065-1080; manuscript p. 46.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
