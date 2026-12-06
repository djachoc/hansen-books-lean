[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Result (8.5 cumulant generating function of the scaled mean)

**Depends on:** Definition (8.3 centered and scaled sample mean), Theorem 4.6, Definition (2.24 cumulant generating function)

**Regime.** Independent observations with a common MGF, centered to mean zero.

**Delivers.** Exact identity for the cumulant generating function of the scaled sample mean.

**Statement.**
This means that the cumulant generating function of $Z _ {n}$ takes the simple form

$$
    K _ {n}(t)=\log M _ {n}(t)=n K\left(\frac{t}{\sqrt{n}}\right) . \qquad (8.1)
$$

**Proof.**
We now calculate the MGF of $Z _ {n}=\sqrt{n}\left(\bar{X} _ {n}-\mu\right)$. Without loss of generality assume $\mu=0$.

Recall that $M(t)=𝔼[\exp (t X)]$ is the MGF of $X$ and $K(t)=\log M(t)$ is its cumulant generating function. We can write

$$
    Z _ {n}=\sum _ {i=1}^{n} \frac{X _ {i}}{\sqrt{n}}
$$

as the sum of independent random variables. From Theorem 4.6, the MGF of a sum of independent random variables is the product of the MGFs. The MGF of $X _ {i} / \sqrt{n}$ is $𝔼[\exp (t X / \sqrt{n})]=M(t / \sqrt{n})$, so that of $Z _ {n}$ is

$$
    M _ {n}(t)=\prod _ {i=1}^{n} M\left(\frac{t}{\sqrt{n}}\right)=M\left(\frac{t}{\sqrt{n}}\right)^{n} .
$$

**Note (addendum).** Mathematical completion: Assume $X _ 1, \dots, X _ n$ are i.i.d. ($n \ge 1$) with finite mean $\mu = 𝔼[X]$ and centered MGF $M(s) := 𝔼[\exp(s(X - \mu))] \lt \infty$ for $s \in (-t _ 0, t _ 0)$ ($t _ 0 \gt 0$). Iterating `Theorem 4.6` across $n$ mutually independent summands $(X _ i - \mu)/\sqrt{n}$ gives $M _ n(t) = M(t/\sqrt{n})^n$; because $\exp(\cdot) \gt 0$, $0 \lt M(s) \lt \infty$ on $(-t _ 0, t _ 0)$, so $K(s) = \log M(s) \in ℝ$ (`Definition (2.24 cumulant generating function)`) is well-defined there, and (8.1) holds for every $t \in ℝ$ and all $n \gt (t/t _ 0)^2$ (for all $n \ge 1$ when $t _ 0 = \infty$). When ${\mu \ne 0}$, $K(s)$ in (8.1) denotes the CGF of the centered variable $X - \mu$, related to the uncentered CGF $K _ X(s) = \log 𝔼[\exp(sX)]$ by $K(s) = K _ X(s) - s\mu$, so $K _ n(t) = nK(t/\sqrt{n}) = nK _ X(t/\sqrt{n}) - \sqrt{n}\mu t$.

**Note.** The preceding paragraphs express the scaled mean as a sum and multiply the individual MGFs. Taking the logarithm gives the statement. Section 8.5 Convergence of the Moment Generating Function. Source passage: Ch_08/Ch_08.md, lines 91-95; proof lines 77-89; manuscript p. 168.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L931-L961). Also: [`result_8_5_cumulant_generating_function_interior`](../../../lean/Hansen_PSE/Ch08/MomentsAndMGF.lean#L963-L974)
