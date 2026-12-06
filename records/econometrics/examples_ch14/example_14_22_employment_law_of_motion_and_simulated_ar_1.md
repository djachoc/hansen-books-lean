[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example (14.22 employment law of motion and simulated AR(1))

**Depends on:** Definition (14.22 AR(1) process and autoregressive polynomial)

**Statement.**
As a simple motivating example let $Y _ {t}$ be is the employment level (number of jobs) in an economy. Suppose that a fixed fraction $1-\alpha _ {1}$ of employees lose their job and a random number $u _ {t}$ of new employees are hired each period. Setting $\alpha _ {0}=𝔼\left[u _ {t}\right]$ and $e _ {t}=u _ {t}-\alpha _ {0}$, this implies the law of motion (14.25).

To illustrate the behavior of the AR(1) process, Figure 14.4 plots two simulated AR(1) processes. Each is generated using the white noise process $e _ {t}$ displayed in Figure 14.3(a). The plot in Figure 14.4(a) sets $\alpha _ {1}=0.5$ and the plot in Figure 14.4(b) sets $\alpha _ {1}=0.95$. You can see how both are more smooth than the white noise process and that the smoothing increases with $\alpha$.

*[Figure 14.4: image not reproduced; see manuscript p. 467.]*
Figure 14.4: AR(1) Processes

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+e _ {t} \qquad (14.25)
$$

**Note (printed slip).** The second paragraph prints 'smoothing increases with $\alpha$'; read $\alpha _ {1}$, the autoregressive slope parameter of (14.25).

**Note.** Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 798-803; manuscript p. 466-467.
