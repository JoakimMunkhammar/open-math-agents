# Wasserman's A113459 conjecture and primes near prime squares

[OEIS A113459](https://oeis.org/A113459) records David Wasserman's conjecture and N. J. A. Sloane's skepticism about eventual agreement. The [first reduction](https://github.com/lefttosolve2/open-math-agents/pull/171952) credits thejaytang's proper-multiple argument. Thejaytang also gave the congruence obstruction used here in Left to Solve note 609220. Prepared with Codex for JoakimMunkhammar.

Call the following statement G. For every two primes p<q there is a prime in [p²−p,pq]. Only the next prime after p need be used for q.

## What the new Lean file proves

If an n-term constant-signature progression with positive step starts at a composite s between n and the first prime ≥n, inclusive at n only, then necessarily s=pq for distinct primes p<q and n≤p²−p. The parent already eliminates prime powers and forces the step to be coprime to s. The new theorem uses these two facts as premises. Thus G implies the composite-start obstruction. Legendre's conjecture restricted to prime arguments suffices for G.

For a prime divisor p and largest exponent E of s, the congruence p^(E+1) | s+id has a solution i≤p^(E+1)−p. Thus n≤p^(E+1)−p. Apply this at the smallest prime divisor. If, after removing u^E at a prime u with maximal exponent E, the remaining factor is composite, it is at least the square of the smallest prime divisor. The inequality contradicts s<2n from Bertrand. This leaves s=u^k v with distinct primes u,v. For k≥2, the indices uv and 2uv would force both primes to occur in each later term, but only two assignments of the exponents 1 and k exist, including the start itself. When these indices do not both fit, the size bound forces k=2 and u≤3. The congruence and small primes handle those cases.

## Converse under Dickson's conjecture (written argument only)

Assume Dickson's conjecture on infinitely many simultaneous positive prime values for finite lists of nonconstant integer affine forms with positive slopes and no fixed prime divisor of their product. Then Wasserman's conjecture is equivalent to G.

First, for each prime p the forms p+id, 1≤i<p, are admissible. For modulus p use d=1, and for any other prime modulus use d=0. Dickson gives the required prime progression beginning at p. Together with G and the Lean reductions this implies Wasserman's conjecture.

Conversely suppose G fails at p<q. Put n=p(p−1) and s=pq. Then s is below the least prime ≥n. We build a progression whose terms are all products of two distinct primes. For 1≤i<n assign a fixed prime divisor f_i of s+id as follows.

* Use p if p divides i, and q if q divides i. These cases are disjoint since i<pq.
* Otherwise choose a different auxiliary prime l_i>pq for each such i and put f_i=l_i.

Impose d≡q (mod p), d≡p (mod q), and d≡0 (mod every other prime ≤n). At each auxiliary prime impose s+id≡l_i (mod l_i²), possible because i is invertible there. Use the Chinese remainder theorem and write d=d₀+Mt, taking M divisible by p², q², the indicated small primes and the auxiliary prime squares, with no other prime divisors.

The integer affine forms (s+id)/f_i have no fixed prime divisor in their product. At p the only numerators divisible by p have i=pj, and after division they are q+jd≡q(1+j)≠0 since 1≤j<p−1. The same proof at q uses n<q(q−1). Other small primes divide no numerator. At l_i the designated quotient is 1 modulo l_i and no other numerator vanishes there, since d is a unit and all indices are distinct modulo l_i. For any remaining prime l>n the slopes are units modulo l, and at most n−1 residues are excluded.

Dickson now provides arbitrarily large t for which every quotient is prime. Take them greater than their fixed prime factors, giving signature {1,1} at all n terms. Thus the least possible start is at most pq, strictly below the next prime. This proves the conditional converse. Neither Dickson nor G is proved here.
