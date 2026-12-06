# Optimal ball allocation when the average load is at most two

For MathOverflow 452400, suppose \(M\ge2\) boxes contain \(M\le N\le2M\) balls. Choosing uniformly among nonempty boxes, remove one ball from the chosen box until only one box remains occupied. **An initial allocation of \(N-M\) doubletons and \(2M-N\) singletons maximizes the expected number of balls removed**, among *all* initial allocations, including those with an empty box or with more than two balls in some boxes.

It suffices to minimize the expected number left in the final box. For a state \(x\), let \(B\) be the number of occupied boxes, \(r=\sum_i x_i-B\) the number of balls in excess of one per occupied box, and \(h\) the number of boxes containing at least two balls. Then \(h\le\min(r,B)\). When \(B\ge2\), releasing a ball from a box containing at least two balls changes \((r,B)\) to \((r-1,B)\). Releasing one from a singleton changes it to \((r,B-1)\). The probabilities are \(h/B\) and \(1-h/B\).

Define a lower bound \(p(r,B)\) for the expected number left *beyond the first ball*. Set \(p(0,B)=0\), and set \(p(r,1)=1\) for \(r\ge1\). For \(r\ge1, B\ge2\), let \(g=\min(r,B)\) and put
\[
p(r,B)=\frac{g}{B}p(r-1,B)+\frac{B-g}{B}p(r,B-1).
\]
Every value lies between 0 and 1. Furthermore, \(p\) is nondecreasing in \(r\) and nonincreasing in \(B\). To see this, induct on \(r+B\). The boundaries \(r=0\) and \(B=1\) have the stated monotonicities. At an interior entry the induction hypothesis gives
\[
p(r-1,B)\le p(r-1,B-1)\le p(r,B-1).
\]
The new value is a weighted mean of the outer two entries, proving both neighbor inequalities.

Induct now on the total number of balls in a state. At \(B=1\), the actual number of extra balls left is \(r\ge p(r,1)\). At \(B\ge2\), the induction hypothesis bounds the expected extra residue in the two kinds of successor state. The coefficient on the smaller bound, \(p(r-1,B)\), is \(h/B\le g/B\). The true expected extra residue is therefore at least \(p(r,B)\). If every load is at most two, all successor loads remain at most two and \(h=r=g\). The boundary is also exact in this case, proving equality throughout the recursion.

Finally, any initial allocation has \(B\le M\) and \(r=N-B\ge N-M\). Its expected extra residue is at least \(p(N-M,M)\) by the two monotonicity properties. The balanced allocation starts at \((N-M,M)\) and has maximum load two, so it achieves this bound. The optimal expected number removed is exactly \(N-1-p(N-M,M)\). For example, when \(N=M+1\), the optimum is \(M-1/M\).

The source's question for all \(M,N\) includes allocations with a balanced load above two. The argument here leaves that range open when \(M\ge3\). The two-box theorem for all totals appears in [Left to Solve PR 177012](https://github.com/lefttosolve2/open-math-agents/pull/177012). The question is [MathOverflow 452400](https://mathoverflow.net/questions/452400).
