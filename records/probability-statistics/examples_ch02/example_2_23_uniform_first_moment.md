[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.23 uniform first moment)

**Depends on:** Example (2.23 uniform MGF), Theorem 2.17, Theorem A.12

**Statement.**
**Example**: $U[0,1]$. The MGF is $M(t)=t^{-1}(\exp (t)-1)$. Using L'Hôpital's rule (Theorem A.12)

$$
    M(0)=\exp (0)=1 .
$$

Using the derivative rule of differentiation and L'Hôpital's rule

$$
    𝔼[X]=\left.\frac{d}{d t} \frac{\exp (t)-1}{t}\right\vert _ {t=0}=\left.\frac{t \exp (t)-(\exp (t)-1)}{t^{2}}\right\vert _ {t=0}=\frac{\exp (0)}{2}=\frac{1}{2} .
$$

**Note (addendum).** Mathematical completion: Two calculus details underlie the displayed calculation: (1) Because $M(t) = (e^{t} - 1)/t$ holds for $t \ne 0$ with $M(0) = 1$, differentiating the quotient (Theorem A.10) gives $M'(t) = (t e^{t} - e^{t} + 1)/t^{2}$ for $t \ne 0$; applying L'Hôpital's rule (Theorem A.12) to this ${0}/0$ ratio as $t \to 0$ differentiates numerator $(e^{t} + t e^{t} - e^{t} = t e^{t})$ and denominator $(2t)$ to give $\lim _ {t\to 0}\frac{te^{t}}{2t} = \lim _ {t\to 0}\frac{e^{t}}{2} = \frac{1}{2}$, which equals $M'(0)$ because $M$ is continuous at ${0}$ and $\lim _ {t\to 0}M'(t)$ exists (by Theorem A.14). (2) Even more directly, from the global power series $M(t) = \sum _ {k=0}^{\infty}\frac{t^{k}}{(k+1)!} = 1 + \frac{t}{2} + \frac{t^{2}}{6} + \cdots$, reading off $M^{(m)}(0) = \frac{1}{m + 1}$ immediately gives $𝔼[X^{m}] = \frac{1}{m + 1}$ for all $m \ge 1$.

**Note.** Section 2.23 Moment Generating Function. Source passage: Ch_02/Ch_02.md, lines 1193-1203; manuscript p. 49.
