[Probability and Statistics: records](../README.md) / [`examples_ch03`](README.md)

### Example (3.14 Student t tail comparison)

**Depends on:** Definition (3.14 Student t distribution), Definition (3.13 Cauchy distribution), Definition (3.12 standard normal and scaled density notation)

**Statement.**
Plots of the student $t$ density function are displayed in Figure 3.3(a) for $r=1$ (Cauchy), 2, 5, and $\infty$ (Normal). The density function of the student $t$ is bell-shaped like the normal, but the $t$ has thicker tails.

**Note (addendum).** Mathematical completion: Analytically, for every $r \gt 0$, $f(x \mid r)$ in (3.1) is smooth, symmetric about ${0}$, and strictly unimodal with unique mode at $x = 0$ since $f'(x \mid r) = -\frac{r+1}{r}x(1 + x^{2}/r)^{-1}f(x \mid r)$ has the strict sign of $-x$ on $ℝ \setminus \lbrace0\rbrace$. As $\vert x\vert \to \infty$, $f(x \mid r) \sim c _ {r}\vert x\vert^{-(r+1)}$ with $c _ {r} := \frac{\Gamma((r+1)/2)r^{r/2}}{\sqrt{\pi}\Gamma(r/2)}$ decays algebraically, so $1 - F _ {r}(x) \sim \frac{c _ {r}}{r}x^{-r}$ is regularly varying of index $-r$ and lies in the Fréchet maximum domain of attraction $D(\Phi _ {r})$ (Resnick (1987, Proposition 1.11)), whereas $\phi(x) = (2\pi)^{-1/2}e^{-x^{2}/2}$ decays super-exponentially, giving $\lim _ {\vert x\vert \to \infty} \frac{\phi(x)}{f(x \mid r)} = 0$ (and $\lim _ {\vert x\vert \to \infty} \frac{f(x \mid r _ {2})}{f(x \mid r _ {1})} = 0$ whenever $0 \lt r _ {1} \lt r _ {2} \lt \infty$).

**Note.** Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 343-343; manuscript p. 62.

**Note (references).** (1) Resnick, Sidney I. (1987): *Extreme Values, Regular Variation, and Point Processes*, Springer. · [DOI 10.1007/978-0-387-75953-1](https://doi.org/10.1007/978-0-387-75953-1)
