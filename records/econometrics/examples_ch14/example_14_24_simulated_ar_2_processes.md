[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (14.24 simulated AR(2) processes)

**Depends on:** Definition (14.24 AR(2) process and companion VAR(1) form), Theorem 14.22

**Statement.**
*[Figure 14.7: image not reproduced; see manuscript p. 473.]*
Figure 14.7: AR(2) Processes

To illustrate, Figure 14.7 displays two simulated AR(2) processes. The plot in panel (a) sets $\alpha _ {1}=\alpha _ {2}=$ 0.4. These coefficients produce real factors so the process displays behavior similar to that of the AR(1) processes. The plot in panel (b) sets $\alpha _ {1}=1.3$ and $\alpha _ {2}=-0.8$. These coefficients produce complex factors so the process displays oscillations.

**Note (addendum).** Mathematical completion: Check both parameterizations via `Theorem 14.22`: (a) For $\alpha _ 1 = \alpha _ 2 = 0.4$, $\alpha _ 1 + \alpha _ 2 = 0.8 \lt 1$, $\alpha _ 2 - \alpha _ 1 = 0 \lt 1$, $\alpha _ 2 = 0.4 \gt -1$, and the discriminant $\Delta = \alpha _ 1^2 + 4\alpha _ 2 = 0.16 + 1.60 = 1.76 \gt 0$ yields real eigenvalues $\lambda _ {1,2} = \frac{0.4 \pm \sqrt{1.76}}{2} \approx (0.8633, -0.4633) \in (-1, 1)$ (roots $z _ {1,2} = \lambda _ {1,2}^{-1} \approx (1.1583, -2.1583)$ outside $[-1, 1]$). (b) For $\alpha _ 1 = 1.3$ and $\alpha _ 2 = -0.8$, $\alpha _ 1 + \alpha _ 2 = 0.5 \lt 1$, $\alpha _ 2 - \alpha _ 1 = -2.1 \lt 1$, $\alpha _ 2 = -0.8 \gt -1$, and $\Delta = 1.69 - 3.20 = -1.51 \lt 0$ yields complex conjugate eigenvalues $\lambda _ {1,2} = 0.65 \pm i\frac{\sqrt{1.51}}{2}$ with modulus $\vert\lambda _ {1,2}\vert = \sqrt{-\alpha _ 2} = \sqrt{0.8} \approx 0.8944 \lt 1$, producing damped sinusoidal impulse responses of period $2\pi/\arccos(0.65/\sqrt{0.8}) \approx 8.31$ periods.

**Note.** Section 14.24 Second-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 1074-1077; manuscript p. 473.
