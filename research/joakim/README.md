# Tail moments at small level in the proposed rational BSD reduction

This note concerns [the half-plane correction in PR 121256](https://github.com/lefttosolve2/open-math-agents/pull/121256) and complements [minimumnz's order bound](https://github.com/lefttosolve2/open-math-agents/pull/121256#issuecomment-7277199128). Prepared with Codex for JoakimMunkhammar. No priority claim. The statements below are mathematical arguments. The Lean files in this directory verify specific ingredients only.

## Result and scope

Under the corrected H4 premises, its conclusion holds whenever the positive completion level C is at most 153. This uses no lower bound on the algebraic rank r. The positive-rank extension below covers levels through 400. The level means the integer appearing in the completion, without assuming it is a minimal conductor. The argument supplies neither the functional-equation pair nor the arithmetic parity. It does not prove BSD.

Set b = 2π/√C and write the elliptic-curve Dirichlet series as Σ a_m m^(−s), m ≥ 1. Then the real kernel on the positive axis is, almost everywhere,

$$F(t)=\sum_{m\ge 1} a_m e^{-bmt}.$$

Indeed, at Re(s) = 3 the series may be Mellin transformed termwise since |a_m| ≤ m. Its transform is Γ(s)b^(−s)L(s). This equals the transform of the strong pair kernel by the corrected matching identity on the right half-plane and the strong-pair Mellin formula. Strong pairs have integrable weighted kernel on this vertical line by rapid decay and inversion at zero. With t = exp(u), the two weighted kernels exp(3u)f(exp(u)) and exp(3u)F(exp(u)) are in L¹ and have identical Fourier transforms. Uniqueness gives equality almost everywhere, sufficient for every tail integral. No value at a gamma pole enters.

## Coefficients

At a good prime p, the trace has absolute value at most p because each x gives at most two affine solutions, with one point at infinity. At a bad prime the local series is 1 or 1/(1±T). At a good prime put c=|a_p|/p and choose σ=1 if a_p≥0, −1 otherwise. The coefficients u_j=σ^j a_(p^j)/p^j satisfy u₀=1, u₁=c and u_(j+2)=c u_(j+1)−u_j/p. Their absolute values are at most one. In the induction, if consecutive terms have opposite signs, the later term has magnitude at most 1/p by the preceding recurrence, so the next has magnitude at most 2/p. For like signs the difference is bounded by the larger magnitude. Multiplicativity proves |a_m|≤m.

## Integrate before estimating

The primitive G(t)=∫ₜ^∞ F(v)dv equals x Q(x)/b, with x=exp(−bt) and Q(x)=Σ (a_m/m) x^(m−1). For t≥1 all tails and their integrals converge absolutely and G decays exponentially. Put A=a₂/2, B=a₃/3 and δ=1 at good reduction at two, zero otherwise. The Euler factor at two fixes a₄/4=A²−δ/2 and a₈/8=A³−δA. Also a₆/6=AB. Hence

$$Q(x)\ge 1+Ax+Bx^2+(A^2-\delta/2)x^3-x^4+ABx^5-x^6+(A^3-\delta A)x^7-\frac{x^8}{1-x}.$$

For 0≤x≤301/500, the derivative of this lower bound in A is at least x(1−2x²−x⁴−x⁶), the derivative in B at least x²(1−x³), and the derivative in δ at most x³(−1/2+x⁴). Thus the minimum over [-1,1]² × [0,1] occurs at (−1,−1,1). There the bound is

$$1-x-x^2+x^3/2-x^4+x^5-x^6-x^8/(1-x).$$

It decreases on this interval (group the degrees 2 and 3 together and 4 and 5 together) and is strictly positive at 301/500. For C≤153 we have exp(−b)≤301/500, using π>3.1415, √153<12.37 and the degree-four exponential Taylor lower bound. Therefore G(t)>0 for every t≥1. The zeroth tail moment equals G(1). Integration by parts gives for d≥1

$$\int_1^\infty (\log t)^d F(t)\,dt=d\int_1^\infty G(t)(\log t)^{d-1}\,dt/t>0.$$

Taking one term with coefficient 1 and degree r mod 2 proves the required H4 witness. The primitive may be positive without F itself being positive.

## Sparse series and congruent-number curves

The separate `Mellin.lean` proof handles a general weighted absolute tail. Put J_m=∫₁^∞ (log t)^d exp(−bmt) dt. The substitution t=1+u/m gives

$$0<J_m\le e^{-b(m-1)}J_1/m.$$

Consequently Σ_{m>1}|a_m| exp(−b(m−1))/m < 1 implies every tail moment is positive. Lean verifies the exact H4 conclusion for any r when C≤82, assuming the expansion almost everywhere and the coefficient bound. On frequencies m=1+4j with |a₅|≤2, it verifies the conclusion through C=2041 with the analogous assumptions. These are sufficient conditions.

For positive squarefree n and the curve y²=x³−n²x, minimumnz gives the completion level C=32n² for odd n and 16n² for even n. No second level is possible for a strong pair: the two entire completions differ by a factor (C'/C)^(s/2) by the identity theorem. Reflection s↦2−s makes (C'/C)^(s−1) constant wherever the completion is nonzero, forcing C'=C.

At odd primes dividing n the discriminant has valuation 6 and reduction is additive. At 2 reduction is also additive. For odd n the discriminant valuation is 6. For even n it is 12, so failure of minimality would require a change x=4X+r, y=8Y+4sX+t up to units. Integrality forces s integral, 4|t, 4|(3r−s²), and 16|(3r²−n²−2st) in the 2-adic integers. Thus r is integral and even, s even and r divisible by 4. The last relation is impossible modulo 8. Integral j=1728 excludes multiplicative reduction. Good primes p≡3 mod 4 have zero trace by pairing x and −x in the quadratic character sum. Therefore only m≡1 mod 4 contribute. At 5, counting points gives trace ±2 or the local factor is trivial. The sparse theorem now covers n=1,2,3,5,6,7,10.

### Refinement by hand through n=15

Put q=exp(−4b). At m=9 the coefficient is −3 or 0. At 21 and 33 it vanishes by multiplicativity. At 25 it is −1 or 0. Hasse's bound and evenness of the good-prime traces (there is rational 2-torsion) bound the absolute coefficients at 13,17,29 by 6,8,10. Hence the normalized absolute tail is at most

$$2q/5+q^2/3+6q^3/13+8q^4/17+q^6/25+10q^7/29+q^9/(1-q).$$

For positive squarefree n≤14, C≤32·13² and q≤18/25. The displayed bound at 18/25 is less than 99/100. At n=15 take q≤3/4 and omit the terms at 5,9,25 since both 3 and 5 divide n. The resulting bound is less than 7/10. The exponential estimates follow from π>3.14, √2>1.41 and exp(v)≥1+v+v²/2+v³/6 for v≥0. Thus this written argument also covers 11,13,14,15. It invokes the standard good-prime Hasse bound only for the last refinement.

## Positive rank through level 400

For **every $r\ge1$ and $1\le C\le400$**, the degree $d=r$ works. This extension is a mathematical argument. At these levels the pointwise lower bound on $G$ can change sign. We prove positivity after integration by giving the positive and negative ranges separate bounds.

Write $s=e^{-b}$. Then $s\le731/1000$. Indeed $b\ge\pi/10>0.314$ and the degree-five exponential Taylor sum at $0.314$ exceeds $1000/731$. If $s\le301/500$, use the preceding pointwise argument. Otherwise $s>0.602$. All terminating decimals below denote exact rationals.

Write $f(x)=1-x-x^2+x^3/2-x^4+x^5-x^6-x^8/(1-x)$. The difference between the preceding lower bound for $Q$ and $f$ is

$$
(A+1)x\big[(1-2x^2)(1-x^4)+(A+1)x^2(1+(A-2)x^4)\big]
 +(B+1)x^2(1+Ax^3)+(1-\delta)x^3(1/2+Ax^4).
$$

On $[0,0.731]$, the last two summands and the term containing $(A+1)^2$ are nonnegative since $3(0.731)^4<1$. The remaining term is nonnegative for $x\le0.70$ and is at least $-0.11$ throughout, since $2(0.731)(2(0.731)^2-1)<0.11$. Thus $Q(x)\ge f(x)-0.11\,\mathbf1_{x>0.70}$. The function $f$ decreases on the whole interval. Indeed $-x^2+x^3/2$ and $-x^4+x^5$ both decrease there, as do $-x,-x^6$ and $-x^8/(1-x)$.

Substitute $x=e^{-bt}$ into the integration-by-parts formula for the degree-$d$ moment. It becomes

$$\frac d b\int_0^s Q(x)\,\frac{W(x)}{-\log x}\,dx,\qquad
W(x)=\left(\log\frac{-\log x}{b}\right)^{d-1}.$$

Here $W$ is nonnegative and nonincreasing, with $W(0.60)>0$. On $0<x<1$,

$$\frac{2x}{1-x^2}\le\frac1{-\log x}\le\frac{1+x}{2(1-x)}.$$

Indeed the trapezoid and midpoint bounds for the convex integrand $1/t$ on $[x,1]$ give the two reciprocal inequalities.

Use successive endpoints

$$0,0.18,0.25,0.32,0.40,0.45,0.50,0.55,0.60,0.625,0.65,0.675,0.70,0.715,0.731.$$

For a consecutive pair $l,u$, put $c=f(u)-0.11\,\mathbf1_{u>0.70}$. On the first eight intervals $c>0$ and $W(x)\ge W(0.60)$. The integral on each is at least $W(0.60)c(u^2-l^2)/(1-l^2)$. On the last six $c<0$ and $W(x)\le W(0.60)$. The contribution is at least $W(0.60)c(u-l)(1+u)/(2(1-u))$, even when the interval is partially or entirely above $s$.

After removing the common factor $W(0.60)$, the sum of these fourteen rational lower bounds exceeds $1/50$. Consequently the degree-$d$ moment is strictly positive. This argument needs a positive degree and gives no additional conclusion about rank zero above level 153.
