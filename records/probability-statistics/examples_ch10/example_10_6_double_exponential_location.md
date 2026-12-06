[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.6 double exponential location)

**Depends on:** Definition 10.5, Definition 10.4

**Statement.**
**Example**: Double Exponential. The density is $f(x \mid \theta) \sim 2^{-1} \exp (-\vert x-\theta\vert)$. The log density is $\log f(x \mid \theta)=$ $-\log (2)-\vert x-\theta\vert$. The log-likelihood is

$$
    \ell _ {n}(\theta)=-n \log (2)-\sum _ {i=1}^{n}\left\vert X _ {i}-\theta\right\vert .
$$

This function is continuous and piecewise linear in $\theta$, with kinks at the $n$ sample points (when the $X _ {i}$ have no ties). The derivative of $\ell _ {n}(\theta)$ for $\theta$ not at a kink point is

$$
    \frac{d}{d \theta} \ell _ {n}(\theta)=\sum _ {i=1}^{n} \mathop{\mathrm{sgn}}\nolimits\left(X _ {i}-\theta\right)
$$

where $\mathop{\mathrm{sgn}}\nolimits(x)=\mathbb{1}\lbrace x\gt0\rbrace-\mathbb{1}\lbrace x\lt0\rbrace$ is "the sign of $x$ ". $\frac{d}{d \theta} \ell _ {n}(\theta)$ is a decreasing step function with steps of size -2 at each of the the $n$ sample points. $\frac{d}{d \theta} \ell _ {n}(\theta)$ equals $n$ for $\theta\gt\max _ {i} X _ {i}$ and equals $-n$ for $\theta\lt\min X _ {i}$. The F.O.C. for $\widehat{\theta}$ is

$$
    \frac{d}{d \theta} \ell _ {n}(\widehat{\theta})=\sum _ {i=1}^{n} \mathop{\mathrm{sgn}}\nolimits\left(X _ {i}-\widehat{\theta}\right)=0
$$

To find the solution we separately consider the cases of odd and even $n$. If $n$ is odd, $\frac{d}{d \theta} \ell _ {n}(\theta)$ crosses 0 at the $(n+1) / 2$ ordered observation (the $(n+1) / 2$ order statistic) which correspond to the sample mean. Thus the MLE is the sample median. If $n$ is even, $\frac{d}{d \theta} \ell _ {n}(\theta)$ equals 0 on the interval between the $n / 2$ and $n / 2+1$ ordered observations. The F.O.C. holds for all $\theta$ on this interval. Thus any value in this interval is a valid MLE. It is typical to define the MLE as the mid-point, which also corresponds to the sample median. So for both odd and even $n$ the MLE $\widehat{\theta}$ equals the sample median.

Two examples of the log-likelihood are displayed in Figure 10.6. Panel (a) shows the log-likelihood for a sample with observations ${\lbrace1,2,3,3.5,3.75\rbrace}$ and panel (a) shows the case of observations ${\lbrace1,2,3,3.5,3.75,4\rbrace}$. Panel (a) has an odd number of observations so has a unique MLE $\widehat{\theta}=3$ as marked. Panel (b) has an even number of observations so the maximum is achieved by an interval. The midpoint $\widehat{\theta}=3.25$ is marked. In both cases the log-likelihood is continuous piece-wise linear and concave with kinks at the observations.

**Note (printed slip).** The text prints that (d/dθ)ℓₙ(θ) equals n for θ > max_i X_i and −n for θ < min X_i; from the displayed sum of sgn(X_i − θ), read −n for θ > max_i X_i and n for θ < min X_i.

**Note (printed slip).** The middle order statistic is called the sample mean, then correctly identified as the sample median in the next sentence.

**Note (printed slip).** The second sample is assigned to panel (a), but the six-observation sample is in panel (b).

**Note (addendum).** Mathematical completion: Read $f(x \mid \theta) = 2^{-1}\exp(-\vert x - \theta\vert)$ in the opening sentence. When $n$ is odd, $\ell _ {n}(\theta) = -n\log 2 - \sum _ {i=1}^{n}\vert X _ {i} - \theta\vert$ is not differentiable at the kink $\widehat{\theta} = X _ {((n+1)/2)}$, so the classical derivative $\frac{d}{d\theta}\ell _ {n}(\widehat{\theta})$ does not exist there (van der Vaart (1998, Example 5.4)). A rigorous derivation valid for *any* sample $X _ {(1)} \le \dots \le X _ {(n)}$ (with or without ties) uses the one-sided directional derivatives (concave superdifferential) of $\ell _ {n}$: for all $\theta \in ℝ$, $D _ {-}\ell _ {n}(\theta) := \lim _ {h \downarrow 0} h^{-1}(\ell _ {n}(\theta) - \ell _ {n}(\theta - h)) = \sum _ {i=1}^{n}(\mathbb{1}\lbrace X _ {i} \ge \theta\rbrace - \mathbb{1}\lbrace X _ {i} \lt \theta\rbrace) = n - 2{\char"23}\lbrace i : X _ {i} \lt \theta\rbrace$ and $D _ {+}\ell _ {n}(\theta) := \lim _ {h \downarrow 0} h^{-1}(\ell _ {n}(\theta + h) - \ell _ {n}(\theta)) = \sum _ {i=1}^{n}(\mathbb{1}\lbrace X _ {i} \gt \theta\rbrace - \mathbb{1}\lbrace X _ {i} \le \theta\rbrace) = 2{\char"23}\lbrace i : X _ {i} \gt \theta\rbrace - n$. By concavity, $\widehat{\theta} \in ℝ$ globally maximizes $\ell _ {n}$ iff $D _ {+}\ell _ {n}(\widehat{\theta}) \le 0 \le D _ {-}\ell _ {n}(\widehat{\theta})$, i.e., ${\char"23}\lbrace i : X _ {i} \lt \widehat{\theta}\rbrace \le n/2$ and ${\char"23}\lbrace i : X _ {i} \gt \widehat{\theta}\rbrace \le n/2$, yielding the exact argmax set $\lbrace X _ {((n+1)/2)}\rbrace$ for odd $n$ and $[X _ {(n/2)}, X _ {(n/2+1)}]$ for even $n$; see also van der Vaart (1998, Example 5.11) and `hansen_2022_econometrics :: Theorem 22.6`.

**Note.** Section 10.6 Examples. Source passage: Ch_10/Ch_10.md, lines 398-416, 421-421; manuscript p. 201-202.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
