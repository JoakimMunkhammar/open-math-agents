# Optimal allocation in the ball-removal game

Correa, Kiwi, Livanos, E. Solan and R. Solan proved the balanced-allocation theorem in 2026. Their proof uses a coupling. Zhou, Wang and Zhang independently proved the uniform result using independent exponential clocks and Erlang emptying times, a method also used below. The argument below establishes strict improvement for a transfer from a largest box to a smallest box using the densities of the emptying times. This write-up is a mathematical argument; the accompanying Lean work verifies individual lemmas. [Correa et al.](https://arxiv.org/abs/2602.12523) · [Zhou, Wang and Zhang](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=6039274)

For any integers \(N\ge M\ge2\), distributing \(N\) balls as evenly as possible among \(M\) boxes maximizes the expected number removed before a single box remains occupied. These are precisely the maximizing allocations. The proof uses transfers from a largest box to a smallest. Transfers between other pairs can increase the expected residue.

## The marginal cost of one ball

Write \(L(x)\) for the expected number of balls left. Give each box an independent Poisson clock of rate one. At each ring of an occupied box remove one ball. The next box chosen among the occupied boxes is uniform. The emptying times are independent; a box with \(k\ge1\) balls has density
\[
 f_k(t)= e^{-t}t^{k-1}/(k-1)!,\qquad t>0.
\]
An empty box has emptying time zero. By the strong Markov property, at the penultimate emptying time the expected additional time needed to empty the last box equals the current number of balls in it. Thus \(L(x)\) is the expected gap between the last two emptying times. If there is only one initially occupied box, \(L(x)\) equals its entire load.

Suppose box \(h\) in allocation \(u\) has \(k\ge1\) balls, and at least two boxes in \(u\) are occupied. Then
\[
 L(u)-L(u-e_h)=\Pr_u(h\text{ finishes last})-\Pr_u(h\text{ finishes second-last}). \tag{1}
\]
To verify this, express the expected time gap as the integral over \(t>0\) of the probability exactly one box survives beyond \(t\). Adding the \(k\)-th ball increases box \(h\)'s survival probability by \(\Pr(\operatorname{Pois}(t)=k-1)=f_k(t)\). The resulting change in the integrand is \(f_k(t)\) times the probability no other box survives minus the probability exactly one other box survives. Integrating gives (1).

In (1), split the signed probability according to the identity \(j\) of the other box among the last two. For fixed last and second-last times \(U>V>0\), swap the boxes at these two times. Both terms have the same domain for every other coordinate (its time is below \(V\)). Their top-two density difference is
\[
 f_{u_h}(U)f_{u_j}(V)-f_{u_h}(V)f_{u_j}(U).
\]
The ratio of the first product to the second is \((U/V)^{u_h-u_j}\). Thus each partner's contribution has the sign of \(u_h-u_j\), and the corresponding inequality is strict for unequal positive loads. Initially empty boxes cannot be partners when two or more boxes are occupied.

## The extremal transfer

Let \(d\) index a box of maximal load \(a\) and \(i\) a box of minimal load \(c\). Suppose \(a\ge c+2\). Put \(z=x-e_d\), so the allocation after transferring one ball from \(d\) to \(i\) is \(z+e_i\). Compare the two marginal costs
\[
 D_d=L(z+e_d)-L(z),\qquad D_i=L(z+e_i)-L(z).
\]
It suffices to show \(D_d>D_i\).

First suppose \(c>0\), so every box of \(z\) is occupied. Write \(z_d=c+k\) with \(k=a-1-c\ge1\). Every partner contribution to \(D_d\) is nonnegative because \(d\) has largest load in \(z+e_d\). Its contribution with partner \(i\) is strictly positive because \(a>c\). In \(D_i\), the partner \(d\) contributes a nonpositive term since \(z_d\ge c+1\). Any other partner \(j\) of load at least \(c+1\) also contributes a nonpositive term to \(D_i\).

It remains to compare the contributions from each other partner \(j\) of load exactly \(c\). In the donor integral, label the last two times \(U>V\) and the time of \(i\) by \(w<V\). In the receiver integral, label the last two times \(U>V\) and the time of \(d\) by \(w<V\). All remaining boxes have the same densities and the same restrictions in the two integrals. After swapping the last two times as in (1), the three relevant factors are
\[
\begin{aligned}
 A&= f_c(w)\big[f_{c+k+1}(U)f_c(V)-f_{c+k+1}(V)f_c(U)\big],\\
 B&= f_{c+k}(w)\big[f_{c+1}(U)f_c(V)-f_{c+1}(V)f_c(U)\big].
\end{aligned}
\]
Both are positive. Substituting the gamma densities and cancelling gives
\[
 \frac AB=\frac{c}{c+k}\left(\frac Vw\right)^k
      \frac{(U/V)^{k+1}-1}{U/V-1}
 \ \ge\ \frac{c(k+1)}{c+k}\ \ge\ 1.
\]
Here the finite geometric sum has \(k+1\) terms each at least one, and \(c\ge1\). Thus every potentially positive contribution to \(D_i\) is bounded by the donor's contribution from the same partner. The already identified strict contribution from the mutual pair gives \(D_d>D_i\).

Now suppose \(c=0\). If \(x\) has a single occupied box, then \(D_d=1\); otherwise formula (1) gives \(D_d\ge0\), with equality only if all occupied boxes have the same load \(a\). In \(z+e_i\), the new box has load one, every other occupied box has load at least one, and at least two boxes are occupied. Consequently \(D_i\le0\). In the only outstanding equality case for \(D_d\), there is another box of load \(a\ge2\), so \(D_i<0\). This proves strict improvement also in the presence of empty boxes.

Each transfer reduces the integer sum of squared loads by \(2(a-c-1)>0\). Iteration finishes at an allocation whose largest and smallest loads differ by at most one. All such allocations are permutations of one another and have the same expected residue. Since each unbalanced allocation admits a strictly improving transfer, precisely the balanced allocations maximize the expected number removed.

Source: [MathOverflow 452400](https://mathoverflow.net/questions/452400).
