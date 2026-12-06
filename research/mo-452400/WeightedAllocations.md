# Optimal allocations for ball removal with unequal selection probabilities

**Research draft.** This is an informal proof for fixed selection probabilities. It has received an independent mathematical check. A Lean verification of the full weighted theorem is still outstanding.

Fix \(k\ge2\) and fixed probabilities \(p_i>0\) with \(\sum_i p_i=1\). Whenever the occupied set is \(S\), choose bin \(i\in S\) with probability \(p_i/\sum_{j\in S}p_j\), and remove one ball. Stop once only one occupied bin remains. Write \(L_N(x)\) for the expected number of balls left from an integer allocation \(x_i\ge0\), \(\sum x_i=N\).

**Theorem.** Every minimizer satisfies \(\max_i |x_i-Np_i|=O_{k,p}(\sqrt N)\), uniformly over all minimizers. For two bins with respective probabilities \(p,q\), every minimizer satisfies the sharper formula
\[
x_1=Np+\sqrt{Npq}\,\Phi^{-1}(q)+O_p(1).
\]
Here \(\Phi\) is the standard normal distribution function. In particular the square-root order is attained for every \(p\ne q\).

Section 3 of Correa, Kiwi, Livanos, E. Solan and R. Solan opens by asking about allocation in proportion to the selection probabilities. After a two-bin counterexample to exact proportionality, the paper calls the benchmark in its final conjecture “the balanced allocation.” The theorem here establishes the bound for the proportional benchmark with fixed selection probabilities. If “balanced” meant equal numbers in the bins even for unequal rates, the two-bin formula gives a linear deviation from that benchmark. The authors' Theorem 1 already gives the exact answer for equal probabilities. [About a Ball Removal Process on Bins, §3](https://arxiv.org/pdf/2602.12523)

Zhou, Wang and Zhang independently prove the finite-total uniform-selection theorem for customers who choose uniformly from the types still in stock. Their published model provides a second source for the uniform case. Priority for the fixed-weight results in this draft has not been established. [Optimal Inventory Allocation for Indifferent Goods Under Dynamic Substitution](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=6039274)

## Emptying times and the Gaussian objective

Give each bin an independent Poisson clock of rate \(p_i\). When its clock rings, remove a ball if the bin is occupied. Among occupied bins the next clock has exactly the required relative rates. The emptying times \(T_i\) are independent sums of \(x_i\) exponential variables of rate \(p_i\), taking \(T_i=0\) if \(x_i=0\). Let \(I\) be the index of the last bin to empty, and \(U,V\) the largest and second-largest emptying times. At \(V\), both \(I\) and the remaining load \(R\) are known. By the strong Markov property the mean remaining time given this information is \(R/p_I\). Consequently
\[
L_N(x)=\mathbb E[p_I(U-V)]. \tag{1}
\]
This remains true for a single initially occupied bin, with \(V=0\).

For any set \(J\) of at least two bins and offsets \(b_i\in\mathbb R\), use independent standard normals \(Z_i\) and form \(Y_i=b_i+Z_i/\sqrt{p_i}\), \(i\in J\). Let \(U_J,V_J\) be their two largest values and \(I_J\) the maximizing index. Define
\[
F_J(b)=\mathbb E[p_{I_J}(U_J-V_J)].
\]
This finite positive quantity is invariant under adding a common scalar to the offsets. In the following, \(F\) without a subscript denotes the all-bin objective.

## Inserting an omitted bin

**Lemma.** Given \(J\), \(b\), and \(e\notin J\), some finite offset \(b_e\) satisfies \(F_{J\cup\{e\}}(b,b_e)<F_J(b)\).

**Proof.** Write \(U,V,I\) for the incumbent top, runner-up, and winner, and add an independent \(Y_m=m+Z/\sqrt{p_e}\). Considering the three positions \(Y_m\le V\), \(V<Y_m\le U\), and \(U<Y_m\), the change in weighted gap is exactly
\[
(p_I+p_e)(Y_m-U)_+-p_I(Y_m-V)_+.
\]
It suffices to show
\[
\mathbb E(Y_m-U)_+/\mathbb E(Y_m-V)_+\ \longrightarrow\ 0 \qquad(m\to-\infty).
\]
Each expectation equals \(\int_{\mathbb R}\Pr(Y_m>t)\Pr(W<t)\,dt\), for its respective \(W=U,V\). Fix any incumbent \(h\) with distribution function \(G_h\). Independence and the event that every incumbent except \(h\) lies below \(t\) give \(\Pr(U<t)\le G_h(t)\Pr(V<t)\). For \(t\le B\) the numerator integrand is thus at most \(G_h(B)\) times the denominator integrand.

Above \(B\), the numerator contributes at most \(\mathbb E(Y_m-B)_+\). The entire denominator is at least \(\Pr(V<B-2)\Pr(Y_m>B-1)\) by integrating over \([B-2,B-1]\). For fixed \(B\), their ratio tends to zero. Indeed, putting \(\sigma=1/\sqrt{p_e}\), \(u=(B-m)/\sigma\), the numerator is at most \(\sigma\phi(u)\) for \(u>0\). The probability in the denominator is at least \(\phi(u-1/(2\sigma))/(2\sigma)\) for sufficiently large \(u\), by restricting \(Y_m\) to \([B-1,B-1/2]\). Here \(\phi\) is the standard normal density and \(\Pr(V<B-2)>0\). The limsup of the desired ratio is at most \(G_h(B)\). Sending \(B\to-\infty\) proves the claim. As the finitely many weights are bounded away from zero, the mean change in the weighted gap is strictly negative for sufficiently negative \(m\). \(\square\)

## Compactness of optimal allocations

For any finite vector \(b\), translate it to satisfy \(\sum_i p_i b_i=0\). Select integer allocations by rounding \(p_i(N+\sqrt N\,b_i)\) and distributing the bounded rounding error so the total is \(N\). Then \((T_i-N)/\sqrt N\) converge jointly to \(Y_i=b_i+Z_i/\sqrt{p_i}\) by the central limit theorem. The weighted gap is continuous at vectors with distinct coordinates. Its second moment is uniformly bounded because it is bounded by \(2\max_i|(T_i-N)/\sqrt N|\) after normalization, and the sum of the coordinate second moments stays bounded. Thus
\[
L_N(x)/\sqrt N\longrightarrow F(b). \tag{2}
\]
The same conclusion holds for any allocation sequence with \((x_i/p_i-N)/\sqrt N\to b_i\).

Suppose some sequence of minimizers violates the claimed bound, choosing a subsequence along which \(\max_i|x_i-Np_i|/\sqrt N\to\infty\). Put \(a=\max_i x_i/p_i\). Since \(N=\sum_i p_i(x_i/p_i)\), we have \(N\le a\le N/\min_i p_i\). Pass to a further subsequence where \(a/N\to r\ge1\) and \((x_i/p_i-a)/\sqrt a\) converge in \([-\infty,0]\) for all \(i\). At least one limit equals zero. Write \(J\) for the indices with finite limits \(b_i\). At least one index lies outside \(J\). Otherwise averaging \(x_i/p_i=a+O(\sqrt a)\) would give \(a=N+O(\sqrt N)\), contradicting the chosen violation.

In \(J\), \((T_i-a)/\sqrt a\) converge jointly to \(b_i+Z_i/\sqrt{p_i}\), because \(x_i/(p_i a)\to1\). In its complement these quantities converge in probability to \(-\infty\), because the centered noise has variance \(x_i/(p_i^2 a)\le1/p_i\). If \(|J|=1\), the gap divided by \(\sqrt a\) tends to infinity in probability, contradicting (2) and optimality. Otherwise the weighted gap divided by \(\sqrt a\) converges in law to the weighted Gaussian gap on \(J\). Truncation of these nonnegative random variables gives
\[
\liminf L_N(x)/\sqrt N\ \ge\ \sqrt r\,F_J(b)\ \ge\ F_J(b).
\]
Repeated application of the insertion lemma gives finite offsets for all bins whose objective is strictly less than \(F_J(b)\). Formula (2) constructs feasible allocations with this smaller limiting value, again contradicting optimality. This proves the claimed uniform bound.

## Limiting value and the two-bin correction

The bound makes \((x_i/p_i-N)/\sqrt N\) precompact for minimizers. Formula (2), applied to every subsequence of optimizers whose offsets converge and to every fixed-offset candidate, yields
\[
\lim_{N\to\infty}\frac{\min_xL_N(x)}{\sqrt N}
  =\min_{\sum p_i b_i=0} F(b).
\]
Every subsequential limit of optimal offsets attains the displayed minimum.

For two bins set \(\delta=b_1-b_2\) and \(\sigma=1/\sqrt{pq}\). The difference of their Gaussian times has law \(D=\delta+\sigma Z\). The objective is \(p\,\mathbb ED_++q\,\mathbb E(-D)_+\), whose derivative in \(\delta\) is \(\Phi(\delta/\sigma)-q\). Its unique minimizer is \(\delta=\sigma\Phi^{-1}(q)\). Since \(p b_1+q b_2=0\), we have \(b_1=q\delta\). Consequently every sequence of optimal first-bin loads satisfies \((x_1-Np)/\sqrt{Npq}\to\Phi^{-1}(q)\). The two-bin limiting expected residue divided by \(\sqrt N\) is \(\phi(\Phi^{-1}(q))/\sqrt{pq}\).

## Exact finite-total rule for two bins

Let \(B_N\sim\operatorname{Binomial}(N,p)\) with distribution function \(H_N\). An allocation \((x,N-x)\) is optimal exactly when
\[
H_N(x-1)\ \le\ q\ \le\ H_N(x).
\]
This includes both adjoining integer allocations when the probability equals the quantile level.

Continue the Bernoulli draws all the way to (N), so the total number of first-bin outcomes is (B_N). When one bin empties there are (R) balls left and exactly (R) draws still to come. If the first bin empties, exactly (x) first-bin draws have occurred, so (B_N-x) equals the number of first-bin successes in those last (R) draws. Its conditional mean is (pR). If the second bin empties, exactly (x-R) first-bin draws have occurred, and (x-B_N) counts the second-bin outcomes in the last (R) draws, with conditional mean (qR). These identities also hold when an initially empty bin ends the game immediately. Thus the exact expected residue is the asymmetric absolute loss
[
L_N(x,N-x)=rac{mathbb E(B_N-x)_+}{p}+rac{mathbb E(x-B_N)_+}{q}.
]
Replacing (x) by (x+1) changes this mean by
[
-rac{1-H_N(x)}p+rac{H_N(x)}q=rac{H_N(x)-q}{pq}.
]
Its sign change gives precisely the stated minimizers, including the endpoints by taking (H_N(-1)=0, H_N(N)=1).

For any optimal \(x\), put \(s_N=\sqrt{Npq}\) and \(u=(x-Np)/s_N\). The Berry–Esseen bound for a sum of fixed-parameter Bernoulli variables gives \(\sup_j|H_N(j)-\Phi((j-Np)/s_N)|=O_p(N^{-1/2})\). The two quantile inequalities imply \(\Phi(u)\ge q-O_p(N^{-1/2})\) and \(\Phi(u-1/s_N)\le q+O_p(N^{-1/2})\). The normal density is bounded, so \(\Phi(u)=q+O_p(N^{-1/2})\). Its inverse is Lipschitz on a neighborhood of the fixed \(q\in(0,1)\). Hence \(u=\Phi^{-1}(q)+O_p(N^{-1/2})\), proving the bounded rounding-scale remainder. Throughout, the subscript \(p\) on a big-O constant denotes dependence on the fixed probability.
