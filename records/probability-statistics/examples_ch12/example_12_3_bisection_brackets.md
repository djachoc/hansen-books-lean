[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.3 bisection brackets)

**Depends on:** Procedure (12.3 bisection), Example (12.3 Newton root iterations)

**Statement.**
Figure 12.1(b) illustrates the bisection method. The initial bracket is [1,4]. The line segment joining these points is drawn in with midpoint $c=2.5$ marked. The arrow marks $f(c)$. Since $f(c)\gt0$ the bracket is reset as [1,2.5]. The line segment joining this points is drawn with midpoint 1.75 marked as " $d$ ". We find $f(d)\lt0$ so the bracket is reset as [1.75, 2.5]. The following line segment is drawn with midpoint 2.12 marked as " $e$ ". We find $f(e)\gt0$ so the bracket is reset as [1.75,2.12]. The subsequent brackets are [1.94,2.12], [1.94,2.03], [1.98,2.03], [1.98,2.01], and [2.00,2.01]. (These brackets are not marked on the graph as it becomes too cluttered.) Convergence within 0.01 accuracy occurs at the ninth function evaluation. Each iteration reduces the bracket by exactly one-half.

**Note (addendum).** Mathematical completion: On $[1, 4]$, $f(x) = x^{-1/2}e^{x} - 2^{-1/2}e^{2}$ is continuous with $f(1) = e - 2^{-1/2}e^{2} \approx -2.5066 \lt 0 \lt 22.0742 \approx f(4)$. Starting from length $b - a = 3$, the eight listed bracket updates correspond to $N = 1, \dots, 8$ midpoint evaluations, ending at the exact dyadic interval $[511/256, 514/256] = [1.99609375, 2.0078125]$ (which rounds to $[2.00, 2.01]$; its exact bracket width is $3/2^{8} \approx 0.01172 \gt 0.01$, though its midpoint $1025/512 \approx 2.00195$ already has worst-case root error $3/2^{9} \approx 0.00586 \lt 0.01$). A ninth midpoint evaluation ($N = 9$, which is the ${11}\text{th}$ function call if $f(1)$ and $f(4)$ are also counted) gives $[511/256, 1025/512]$ with exact bracket width $3/512 \approx 0.00586 \lt 0.01$.

**Note.** The function being bisected is specified in the Newton example for Figure 12.1(a). Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 218-218; manuscript p. 254.
