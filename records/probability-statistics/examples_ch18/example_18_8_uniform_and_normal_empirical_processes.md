[Probability and Statistics: records](../README.md) / [`examples_ch18`](README.md)

### Example (18.8 uniform and normal empirical processes)

**Depends on:** Definition (18.3 empirical distribution function), Definition (18.6 normalized empirical distribution function)

**Statement.**
We illustrate in Figures 18.6 (uniform random variables) and 18.7 (normal random variables). In each Figure, panel (a) displays the empirical distribution function calculated on a random sample of $n=100$ observations. Panel (b) displays the normalized empirical distribution function (18.5). In Figure 18.6 (uniform random variables) the empirical distribution function is close to a straight line, as the true distribution function is linear. The normalized empirical distribution has domain [0,1]. In Figure 18.7 (normal random variables) the empirical distribution function is has the curved shape of the normal distribution. The normalized empirical distribution has domain $ℝ$ and we display for the region [-4, 4]. The process has more variation in the center of the domain than at the edges, since this region has the greatest number of observations.

**Referenced equations:**

$$
    \nu _ {n}(\theta)=\sqrt{n}\left(F _ {n}(\theta)-F(\theta)\right) . \qquad (18.5)
$$

**Note (addendum).** Mathematical completion: Analytically, for any i.i.d. sample with CDF $F$, both the exact finite-sample and asymptotic pointwise variance of $\nu _ {n}(\theta) = \sqrt{n}(F _ {n}(\theta) - F(\theta))$ equal $\mathop{\mathrm{var}}\nolimits(\nu _ {n}(\theta)) = F(\theta)(1 - F(\theta))$, which is uniquely maximized over $F(\theta) \in [0, 1]$ at medians $F(\theta) = 1/2$ ($\theta = 1/2$ for $\mathrm{Uniform}[0, 1]$ and $\theta = 0$ for $\mathrm{N}(0, 1)$, where $\mathop{\mathrm{var}}\nolimits(\nu _ {n}(\theta)) = 1/4$) and decays to ${0}$ as $F(\theta) \to 0$ or $F(\theta) \to 1$ ($\theta \to \pm\infty$ for $\mathrm{N}(0, 1){}$). Likewise, when $F$ has a continuous density $f$, the local increment variance over $[\theta, \theta + \Delta\theta]$ (${\Delta\theta \gt 0}$) satisfies $\mathop{\mathrm{var}}\nolimits(\nu _ {n}(\theta + \Delta\theta) - \nu _ {n}(\theta)) = (F(\theta + \Delta\theta) - F(\theta))(1 - (F(\theta + \Delta\theta) - F(\theta))) = f(\theta)\thinspace\Delta\theta + o(\Delta\theta)$, explaining why local sample-path fluctuations are uniform across $[0, 1]$ for $\mathrm{Uniform}[0, 1]$ ($f \equiv 1$) and concentrated near the mode $\theta = 0$ for $\mathrm{N}(0, 1)$ ($f = \phi$).

**Note.** Section 18.8 Donsker's Theorem. Source passage: Ch_18/Ch_18.md, lines 413-413; manuscript p. 368-369.
