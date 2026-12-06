[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.4 check function)

**Depends on:** none

**Statement.**
Recall that the mean minimizes the squared error loss and the median minimizes the absolute error loss. There is an analog for the quantile. Define the tilted absolute loss function:

$$
    \begin{aligned}
    \rho _ {\tau}(x) & =\left\lbrace\begin{array}{cc}
    -x(1-\tau) & x\lt0 \cr
    x \tau & x \geq 0
    \end{array}\right.  \qquad (24.10)\cr
    & =x(\tau-\mathbb{1}\lbrace x\lt0\rbrace) .
    \end{aligned}
$$

For $\tau=0.5$ this is the scaled absolute loss $\frac{1}{2}\vert x\vert$. For ${\tau\lt0.5}$ the function is tilted to the right. For ${\tau\gt0}$ it is tilted to the left. To visualize, Figure 24.3 displays the functions $\rho _ {\tau}(x)$ for $\tau=0.5$ and $\tau=0.2$. The latter function is a tilted version of the former. The function $\rho _ {\tau}(x)$ has come to be known as the **check function** because it resembles a check mark (✓).

Let $\psi _ {\tau}(x)=\frac{d}{d x} \rho _ {\tau}(x)=\tau-\mathbb{1}\lbrace x\lt0\rbrace$ for $x \neq 0$.

**Note (printed slip).** The paragraph following (24.10) prints "For ${\tau\gt0}$ it is tilted to the left"; read "For ${\tau\gt0.5}$ it is tilted to the left".

**Note (addendum).** Mathematical completion: Equivalently, $\rho _ {\tau}(x) = \frac{1}{2}\vert x\vert + (\tau - \frac{1}{2})x = \max((\tau - 1)x, \tau x) = \tau\max(x, 0) + (1 - \tau)\max(-x, 0)$, which for $\tau \in (0, 1)$ satisfies the coercivity and global Lipschitz bounds $\min(\tau, 1 - \tau)\vert x\vert \le \rho _ {\tau}(x) \le \max(\tau, 1 - \tau)\vert x\vert$ and $\vert\rho _ {\tau}(x _ {1}) - \rho _ {\tau}(x _ {2})\vert \le \max(\tau, 1 - \tau)\vert x _ {1} - x _ {2}\vert$ for all $x, x _ {1}, x _ {2} \in ℝ$, and is convex on $ℝ$ as the pointwise maximum of two linear functions. At the kink $x = 0$, $\rho _ {\tau}$ has left derivative $\tau - 1$, right derivative $\tau$, and convex subdifferential $\partial\rho _ {\tau}(0) = [\tau - 1, \tau]$; in `Theorem 24.4` and Section 24.8, $\psi _ {\tau}(x) = \tau - \mathbb{1}\lbrace x \lt 0\rbrace$ is extended to $x = 0$ by setting $\psi _ {\tau}(0) = \tau \in \partial\rho _ {\tau}(0)$, yielding a right-continuous nondecreasing step function on $ℝ$ with total variation ${1}$ and $\vert\psi _ {\tau}(x)\vert \le \max(\tau, 1 - \tau) \lt 1$.

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 194-208; manuscript p. 794.
