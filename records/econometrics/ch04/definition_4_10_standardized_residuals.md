[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.10 standardized residuals)

**Depends on:** Assumption 4.2

**Statement.**
A residual with constant conditional variance can be obtained by rescaling. The **standardized residuals** are

$$
    \bar{e} _ {i}=\left(1-h _ {i i}\right)^{-1 / 2} \widehat{e} _ {i}, \qquad (4.28)
$$

and in vector notation

$$
    \overline{𝒆}=\left(\bar{e} _ {1}, \ldots, \bar{e} _ {n}\right)^{\prime}=𝑴^{\ast 1 / 2} 𝑴𝒆 . \qquad (4.29)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\bar{e} _ {i} = (1 - h _ {ii})^{-1/2}\widehat{e} _ {i}$ and $𝑴^{\ast1/2} = \mathop{\mathrm{diag}}\nolimits((1 - h _ {11})^{-1/2}, \dots, (1 - h _ {nn})^{-1/2})$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ so that $1 - h _ {ii} \gt 0$ for every $i = 1, \dots, n$ (note $\sum _ {i=1}^{n}h _ {ii} = k$ by `Theorem 3.6`, so $n = k$ forces $h _ {i i} = 1$ for all $i$ and leaves $\bar{e} _ {i} = 0/0$ undefined).

**Note.** Section 4.10 defines the diagonal matrix in (4.29) immediately before its prediction-error calculation, using (3.45). Section 4.10 Residuals. Source passage: Ch_04/Ch_04.md, lines 630-640; manuscript p. 109.
