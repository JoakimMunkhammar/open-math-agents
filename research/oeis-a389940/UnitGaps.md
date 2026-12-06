# Consecutive radii occur infinitely often in OEIS A389940

For every bound there is an integer \(k\) above it such that both \(k\) and \(k+1\) occur as radii in primitive configurations of four mutually tangent spheres tangent to a plane. The two radii can belong to different configurations. This gives infinitely many successive gaps equal to one.

## Sphere configurations

For positive integers \(a,c\) with \(\gcd(a,c)=\gcd(a,3)=1\), put \(q=a^2-3ac+3c^2\) and \(R=3a^2c^2\). The radii
\[
(R,R,a^2q,3c^2q)
\]
are collectively coprime. A prime dividing all of them would have to divide \(3ac\). Reduction of \(q\) modulo a prime dividing \(a\) or \(c\), and separately modulo 3, excludes each possibility.

Take horizontal coordinates \((R,0),(-R,0),(0,\sqrt 3 a^2c(2a-3c)),(0,3\sqrt 3 ac^2(a-2c))\). The squared distance of each pair of projections equals four times the product of the corresponding radii. Setting the height of each center equal to its radius gives the required tangencies. In particular every \(3s^2\), for \(s\ge1\), occurs by taking \(a=1,c=s\). It suffices to realize \(3s^2+1=a^2q\) for unbounded \(s\).

## Integer recurrence

Use positive integers \((d,e,x,y)\) with
\[
2de=3x^2+1,\qquad 3xy+1=4d^4,\qquad d\le e,\quad y\le x<e,\quad \gcd(d,e)=1 .
\]
The initial tuple is \((2,331,21,1)\). Define
\[
v=dx\bigl(1+2de+(2de)^2\bigr)-2ye^3,\quad z=x+2ev,\quad f=d+6v(x+ev).
\]
The next tuple is \((e,f,z,x)\). Expanding the first two identities gives \(3xz+1=4e^4\) and \(2ef=3z^2+1\). Since \(x<e\), the first identity gives \(z\ge e\) and the second gives \(f>z\). In particular \(v\ge0\), and the third coordinate increases at every step. Reducing the formula for \(f\) modulo \(e\) gives \(f\equiv d+6dx^2\equiv-d\pmod e\), so the coprimality condition persists.

Every second tuple, starting with the initial tuple, has \(d\equiv2\pmod4\) and \(e,x,y\) odd. Indeed the formula for \(v\) gives \(4\mid v\) under these conditions. Thus \(f\equiv2\pmod4\), and \(z\) is odd. At the next update the new second coordinate is odd because it is \(e\) plus a multiple of 6, and the two final coordinates are again odd.

## Extracting the unit gap

For those tuples let \(w=v/2\), \(a=2e\), \(c=e+w\), and \(s=x+ev\). The number \(w\) is even, so \(c\) is odd. Moreover \(3\nmid e\) by \(2de=3x^2+1\). If a prime divided both \(e\) and \(c\), it would divide \(v\), hence \(dx\) by the formula for \(v\). The identity \(2de=3x^2+1\) gives \(\gcd(e,x)=1\), and \(\gcd(e,d)=1\), a contradiction. Thus \(\gcd(a,c)=\gcd(a,3)=1\).

Here \(q=e^2+3w^2\) and \(xz=s^2-e^2v^2\). Substituting these into \(3xz+1=4e^4\) gives
\[
a^2q=4e^2(e^2+3w^2)=3s^2+1 .
\]
The integers \(s\ge x\) are unbounded. Both desired radii have now been constructed for every tuple in this subsequence.

[OEIS A389940](https://oeis.org/A389940)
