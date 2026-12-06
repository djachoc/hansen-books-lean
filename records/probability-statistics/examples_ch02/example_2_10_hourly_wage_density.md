[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.10 hourly wage density)

**Depends on:** Definition 2.9, Result (2.10 interval probability from a density)

**Statement.**
**Example**: Hourly Wages. Figure 2.7 plots the density of U.S. hourly wages.

*[Figure 2.7: image not reproduced; see manuscript p. 33.]*
Figure 2.7: Density Function for Wage Distribution

The way to interpret the density function is as follows. The regions where the density $f(x)$ is relatively high are the regions where $X$ has relatively high likelihood of occurrence. The regions where the density is relatively small are the regions where $X$ has relatively low likelihood. The density declines to zero in the tails – this is a necessary consequence of the property that the density function is integrable. Areas underneath the density are probabilities. For example, in Figure 2.7 the shaded region is for $20\lt X\lt30$. This region has area of 0.24, corresponding to the fact that the probability that a wage is between &#8203;\$20 and &#8203;\$30 is 0.24. The density has a single peak around &#8203;\$15. This is the **mode** of the distribution.

The wage density has an asymmetric shape. The left tail has a steeper slope than the right tail, which drops off more slowly. This asymmetry is called **skewness**. This is commonly observed in earnings and wealth distributions. It reflects the fact that there is a small but meaningful probability of a very high wage relative to the general population.

**Note (addendum).** Mathematical completion: The parenthetical claim that $\text{'}f(x)$ declines to zero in the tails' ($\lim _ {\vert x\vert\to\infty}f(x) = 0$) is a necessary consequence of integrability is false in general: a continuous (even $C^{\infty}$) density $f \ge 0$ with $\int _ {-\infty}^{\infty}f(x)\thinspace dx = 1$ can fail to vanish at infinity, for instance by placing narrow triangular spikes of height ${1}$ and base width $2^{1-n}$ (area $2^{-n}$) centered at each integer $n \ge 1$, which satisfies $\int _ {-\infty}^{\infty}f(x)\thinspace dx = \sum _ {n=1}^{\infty}2^{-n} = 1$ while $\limsup _ {x\to\infty}f(x) = 1 \ne 0$. Integrability alone implies vanishing tail probability $\lim _ {T\to\infty}\int _ {\vert x\vert\ge T}f(x)\thinspace dx = 0$ and $\liminf _ {\vert x\vert\to\infty}f(x) = 0$; concluding $\lim _ {\vert x\vert\to\infty}f(x) = 0$ additionally requires a regularity condition such as eventual monotonicity in the tails or uniform continuity of $f$ on $ℝ$ (Barbălat's lemma).

**Note.** Section 2.10 Density Functions. Source passage: Ch_02/Ch_02.md, lines 377-384; manuscript p. 33-34.
