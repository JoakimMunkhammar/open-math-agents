import OMAReductions.R_Erdos456_erdos_456_parts_iii_R1
import Mathlib

-- Credit: @JoakimMunkhammar (the smaller totient witnesses in R1.H2)
/-!
# Uniqueness of the preimages of primes for Erdős problem 456(iii)

The first verified route, @kent234535's reduction R3, establishes both
directions of the description of the preimages. For a prime divisor r of q−1, the minimum witness for (q−1)/r is at most q.
Uniqueness rules out equality, so that witness is strictly below q. All
number-theoretic estimates and their proofs below are due to the authors
of the cited submissions. Their original credits are retained.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402171 (@kent234535)
section
open Nat Erdos456 Finset Filter

namespace OMA.R_Erdos456_erdos_456_parts_iii_R3

def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ E : ℕ → ℝ,
    (∀ q : ℕ, 0 ≤ E q) ∧
    (∀ q ∈ Icc 1 ⌊(N : ℝ)^((49995:ℝ)/100000)⌋₊, ∀ a : ℕ, a.Coprime q →
      |(((range (N+2)).filter fun p => p.Prime ∧ p ≡ a [MOD q]).card:ℝ) -
        (primeCounting (N+1):ℝ) / q.totient| ≤ E q) ∧
    Real.log N ^ k * (∑ q ∈ Icc 1 ⌊(N:ℝ)^((49995:ℝ)/100000)⌋₊, E q) ≤ N

def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, (999999:ℝ)/1000000 * (N / Real.log N) ≤
    (primeCounting (2*N+1):ℝ) - primeCounting (N+1)

def H3 : Prop :=
  ∃ K : ℕ, ∃ᶠ X : ℕ in atTop, ∃ (R : ℕ) (c : ℕ → ℕ → ℝ),
    let D := Icc 1 ⌊(X:ℝ)^((4999:ℝ)/10000)⌋₊
    let U := Ioc X (2*X)
    let w := fun n : ℕ => ∑ d ∈ D, ∑ b ∈ range d, if n ≡ b [MOD d] then c d b else 0
    (∀ n ∈ U, 0 < w n → ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
    ((36:ℝ)^105 * 2 * 105^2 * (∑ n ∈ U, max (w n) 0 ^ 2) < (R:ℝ)*X) ∧
    (∀ i ∈ Icc 1 105, let A : ℕ := 36^i
      (∑ d ∈ D, (∑ b ∈ range d, |c d b|)^2 *
        (1 + (X:ℝ)/d + (A:ℝ)*X / (A*d).totient)) ≤ Real.log X ^ K * X / 210) ∧
    (∀ Y : ℕ → ℝ, (∀ i ∈ Icc 1 105, let A : ℕ := 36^i
        (99999:ℝ)/100000 * (A*(X:ℝ) / Real.log X) ≤ Y i ∧ Y i ≤ (A:ℝ)*X) →
      (∑ n ∈ U, max (w n) 0) + 2*X ≤
        ∑ i ∈ Icc 1 105, ∑ d ∈ D, ∑ b ∈ range d, c d b *
          (if (36^i*b+1).Coprime (36^i*d) then Y i / (36^i*d).totient else 0))

def H4 : Prop :=
  ( ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ E : ℕ → ℝ,
    (∀ q : ℕ, 0 ≤ E q) ∧
    (∀ q ∈ Icc 1 ⌊(N : ℝ)^((49995:ℝ)/100000)⌋₊, ∀ a : ℕ, a.Coprime q →
      |(((range (N+2)).filter fun p => p.Prime ∧ p ≡ a [MOD q]).card:ℝ) -
        (primeCounting (N+1):ℝ) / q.totient| ≤ E q) ∧
    Real.log N ^ k * (∑ q ∈ Icc 1 ⌊(N:ℝ)^((49995:ℝ)/100000)⌋₊, E q) ≤ N ) →
  ( ∀ᶠ N : ℕ in atTop, (999999:ℝ)/1000000 * (N / Real.log N) ≤
    (primeCounting (2*N+1):ℝ) - primeCounting (N+1) ) →
  ( ∃ K : ℕ, ∃ᶠ X : ℕ in atTop, ∃ (R : ℕ) (c : ℕ → ℕ → ℝ),
    let D := Icc 1 ⌊(X:ℝ)^((4999:ℝ)/10000)⌋₊
    let U := Ioc X (2*X)
    let w := fun n : ℕ => ∑ d ∈ D, ∑ b ∈ range d, if n ≡ b [MOD d] then c d b else 0
    (∀ n ∈ U, 0 < w n → ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
    ((36:ℝ)^105 * 2 * 105^2 * (∑ n ∈ U, max (w n) 0 ^ 2) < (R:ℝ)*X) ∧
    (∀ i ∈ Icc 1 105, let A : ℕ := 36^i
      (∑ d ∈ D, (∑ b ∈ range d, |c d b|)^2 *
        (1 + (X:ℝ)/d + (A:ℝ)*X / (A*d).totient)) ≤ Real.log X ^ K * X / 210) ∧
    (∀ Y : ℕ → ℝ, (∀ i ∈ Icc 1 105, let A : ℕ := 36^i
        (99999:ℝ)/100000 * (A*(X:ℝ) / Real.log X) ≤ Y i ∧ Y i ≤ (A:ℝ)*X) →
      (∑ n ∈ U, max (w n) 0) + 2*X ≤
        ∑ i ∈ Icc 1 105, ∑ d ∈ D, ∑ b ∈ range d, c d b *
          (if (36^i*b+1).Coprime (36^i*d) then Y i / (36^i*d).totient else 0)) ) →
  ∀ B : ℕ, ∃ (X R : ℕ) (T : Finset ℕ), B < X ∧ 36 ^ 105 * (2 * X) < T.card * R ∧
    ∀ n ∈ T, X < n ∧ n ≤ 2 * X ∧
      (∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 105 ∧
        Nat.Prime (36 ^ i * n + 1) ∧ Nat.Prime (36 ^ j * n + 1)


lemma spec {d q : ℕ} (h : m d = q) (hq : q.Prime) : d ∣ q - 1 := by
  have hs : {k : ℕ | 0 < k ∧ d ∣ k.totient}.Nonempty := by
    by_contra hem
    have he := Set.not_nonempty_iff_eq_empty.mp hem
    unfold m at h
    rw [he, Nat.sInf_empty] at h
    exact hq.ne_zero h.symm
  have ht : d ∣ (m d).totient := (Nat.sInf_mem hs).2
  rwa [h, Nat.totient_prime hq] at ht

lemma pred_eq {q : ℕ} (hq : q.Prime) (hq' : 2 < q) : m (q - 1) = q := by
  have hm : q ∈ {k : ℕ | 0 < k ∧ q - 1 ∣ k.totient} :=
    ⟨hq.pos, by rw [Nat.totient_prime hq]⟩
  refine le_antisymm (Nat.sInf_le hm) ?_
  have ht : 0 < m (q - 1) ∧ q - 1 ∣ (m (q - 1)).totient := Nat.sInf_mem ⟨q, hm⟩
  have hl := Nat.le_of_dvd (Nat.totient_pos.mpr ht.1) ht.2
  have hu := Nat.totient_le (m (q - 1))
  have := Nat.totient_lt (m (q - 1)) (by omega)
  omega


lemma no_cover {n q k r : ℕ} (h : m n = q) (hk : q - 1 = n * k)
    (hr : r ∣ k) (hrp : r.Prime) (hc : (∃ u : ℕ, 0 < u ∧ u < q ∧ r * u.totient = q - 1)) : False := by
  obtain ⟨u, hu, hlt, he⟩ := hc
  obtain ⟨a, rfl⟩ := hr
  have hd : n ∣ u.totient := by
    refine ⟨a, mul_left_cancel₀ hrp.ne_zero ?_⟩
    rw [he, hk, mul_left_comm]
  have hm : m n ≤ u := Nat.sInf_le ⟨hu, hd⟩
  omega

lemma reduce_to_count
    (sieve : ∀ L : ℕ, ∃ (S : Finset ℕ) (R : ℕ), S.Nonempty ∧
      ∀ q ∈ S, L < q ∧ 2 < q ∧ q.Prime ∧ q - 1 < S.card * R ∧
        (∃ u : ℕ, 0 < u ∧ u < q ∧ 2 * u.totient = q - 1) ∧ (∃ u : ℕ, 0 < u ∧ u < q ∧ 3 * u.totient = q - 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ q - 1 → r = 2 ∨ r = 3 ∨ R ≤ r) :
    type_of% @Erdos456.erdos_456.parts.iii := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨L, hb⟩
  obtain ⟨S, R, hne, hS⟩ := sieve L
  have hsub : S ⊆ (Finset.range S.card).image m := by
    intro q hq
    obtain ⟨hl, h2, hp, hsize, hc2, hc3, rough⟩ := hS q hq
    by_contra he
    have unique : ∀ n, m n = q ↔ n = q - 1 := by
      intro n
      refine ⟨fun h => ?_, fun e => e.symm ▸ pred_eq hp h2⟩
      have hn : S.card ≤ n := le_of_not_gt fun hn =>
        he (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, h⟩)
      obtain ⟨k, hk⟩ := spec h hp
      by_cases hk1 : k = 1
      · simpa [hk1] using hk.symm
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hk1
      have hdq : r ∣ q - 1 := hk.symm ▸ dvd_mul_of_dvd_right hd n
      rcases rough r hr hdq with rfl | rfl | hbig
      · exact (no_cover h hk hd hr hc2).elim
      · exact (no_cover h hk hd hr hc3).elim
      · have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ (by omega : 0 < q - 1))
        have hh := Nat.mul_le_mul hn (hbig.trans (Nat.le_of_dvd hk0 hd))
        omega
    exact (not_le.mpr hl) (hb (show q ∈ {q : ℕ | q.Prime ∧ ∀ n, m n = q ↔ n = q - 1} from
      ⟨hp, unique⟩))
  have hzero : m 0 = 0 := by
    have hz : {k : ℕ | 0 < k ∧ 0 ∣ k.totient} = ∅ := by
      ext k
      simp [Nat.totient_eq_zero]
      omega
    unfold m
    rw [hz, Nat.sInf_empty]
  have hmem : 0 ∈ (Finset.range S.card).image m :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Finset.card_pos.mpr hne), hzero⟩
  have hss : S ⊂ (Finset.range S.card).image m :=
    ⟨hsub, fun h => (hS 0 (h hmem)).2.2.1.ne_zero rfl⟩
  have hh := lt_of_lt_of_le (Finset.card_lt_card hss) Finset.card_image_le
  simp at hh



lemma scale_cover {q t h r : ℕ} (ht : t.Prime) (hb : 36 ^ h < t)
    (hqt : q - 1 = 36 ^ h * (t - 1)) (hs : (∃ c : ℕ, 0 < c ∧ c < 36 ^ h ∧ r * c.totient = 36 ^ h)) : (∃ u : ℕ, 0 < u ∧ u < q ∧ r * u.totient = q - 1) := by
  obtain ⟨c, hc, hsmall, he⟩ := hs
  refine ⟨t * c, Nat.mul_pos ht.pos hc, ?_, ?_⟩
  · have h1 := Nat.mul_le_mul_left t hsmall
    rw [Nat.mul_succ] at h1
    have h2 : 36 ^ h * (t - 1) = t * 36 ^ h - 36 ^ h := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
    omega
  · rw [Nat.totient_mul_of_prime_of_not_dvd ht (Nat.not_dvd_of_pos_of_lt hc
      (hsmall.trans hb)), hqt, ← he, mul_assoc, mul_comm (t - 1)]

-- 采用 Turturean 的 36 次幂构造。对指数差 1 到 104 分别选择
-- p − 1 = 2^a * 3^b 的素数，再用 3 的幂补齐剩余的三进赋值。
set_option maxHeartbeats 4000000 in
private lemma prime7 : Nat.Prime 7 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime37 : Nat.Prime 37 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime73 : Nat.Prime 73 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime577 : Nat.Prime 577 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime769 : Nat.Prime 769 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime1297 : Nat.Prime 1297 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime2593 : Nat.Prime 2593 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime10369 : Nat.Prime 10369 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime12289 : Nat.Prime 12289 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime18433 : Nat.Prime 18433 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime65537 : Nat.Prime 65537 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime147457 : Nat.Prime 147457 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime331777 : Nat.Prime 331777 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime746497 : Nat.Prime 746497 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime786433 : Nat.Prime 786433 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime995329 : Nat.Prime 995329 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime1179649 : Nat.Prime 1179649 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime1492993 : Nat.Prime 1492993 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime1769473 : Nat.Prime 1769473 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime1990657 : Nat.Prime 1990657 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime2654209 : Nat.Prime 2654209 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime5308417 : Nat.Prime 5308417 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime14155777 : Nat.Prime 14155777 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime28311553 : Nat.Prime 28311553 := by norm_num

set_option maxHeartbeats 15000000 in
lemma scales (h : ℕ) (h0 : 0 < h) (h1 : h ≤ 104) : (∃ c : ℕ, 0 < c ∧ c < 36 ^ h ∧ 2 * c.totient = 36 ^ h) ∧ (∃ c : ℕ, 0 < c ∧ c < 36 ^ h ∧ 3 * c.totient = 36 ^ h) := by
  interval_cases h
  · constructor
    · refine ⟨3 ^ 3, by decide, by decide, ?_⟩
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨7 * (3 ^ 1), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime7 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨37 * (3 ^ 3), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime37 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨73 * (3 ^ 2), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime73 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨1297 * (3 ^ 3), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1297 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨2593 * (3 ^ 2), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2593 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨577 * (3 ^ 7), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime577 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨10369 * (3 ^ 4), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime10369 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨769 * (3 ^ 10), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime769 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨2593 * (1297 * (3 ^ 2)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2593 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1297 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨746497 * (3 ^ 7), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1492993 * (3 ^ 6), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨995329 * (3 ^ 10), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1990657 * (3 ^ 9), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨147457 * (3 ^ 15), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨2654209 * (3 ^ 12), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨5308417 * (3 ^ 15), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1179649 * (3 ^ 16), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨786433 * (3 ^ 20), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (3 ^ 17), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (3 ^ 20), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1492993 * (746497 * (3 ^ 10)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨995329 * (746497 * (3 ^ 14)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨995329 * (1492993 * (3 ^ 13)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨1990657 * (1492993 * (3 ^ 16)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1990657 * (995329 * (3 ^ 16)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨2654209 * (1492993 * (3 ^ 19)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨5308417 * (1492993 * (3 ^ 18)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨2654209 * (1990657 * (3 ^ 22)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨5308417 * (1990657 * (3 ^ 21)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (1492993 * (3 ^ 24)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨5308417 * (2654209 * (3 ^ 24)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (1990657 * (3 ^ 27)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1990657 * (3 ^ 26)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (2654209 * (3 ^ 30)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (3 ^ 29)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (5308417 * (3 ^ 32)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1179649 * (3 ^ 33)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (786433 * (3 ^ 37)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (3 ^ 34)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨5308417 * (1990657 * (1492993 * (3 ^ 28))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1179649 * (1990657 * (1492993 * (3 ^ 29))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨5308417 * (2654209 * (1492993 * (3 ^ 31))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (1990657 * (1492993 * (3 ^ 30))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨5308417 * (2654209 * (1990657 * (3 ^ 34))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨5308417 * (1769473 * (1990657 * (3 ^ 34))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (5308417 * (1492993 * (3 ^ 36))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (2654209 * (1990657 * (3 ^ 36))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (5308417 * (1990657 * (3 ^ 39))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (5308417 * (1990657 * (3 ^ 38))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (5308417 * (2654209 * (3 ^ 42))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (5308417 * (2654209 * (3 ^ 41))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1990657 * (3 ^ 44))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1179649 * (5308417 * (3 ^ 45))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (2654209 * (3 ^ 47))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (3 ^ 46))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (3 ^ 51))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (3 ^ 51))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (2654209 * (1990657 * (1492993 * (3 ^ 43)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (1990657 * (1492993 * (3 ^ 42)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 47)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (2654209 * (1492993 * (3 ^ 45)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (5308417 * (2654209 * (1492993 * (3 ^ 48)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (2654209 * (1990657 * (3 ^ 48)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (5308417 * (2654209 * (1990657 * (3 ^ 51)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (5308417 * (1769473 * (1990657 * (3 ^ 51)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (5308417 * (1769473 * (2654209 * (3 ^ 55)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (2654209 * (1990657 * (3 ^ 53)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (1990657 * (3 ^ 56)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1179649 * (5308417 * (1769473 * (3 ^ 58)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (2654209 * (3 ^ 59)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (3 ^ 59)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (3 ^ 63)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (3 ^ 63)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (3 ^ 68)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (5308417 * (2654209 * (1990657 * (1492993 * (3 ^ 54))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (5308417 * (1769473 * (1990657 * (1492993 * (3 ^ 58))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (1769473 * (2654209 * (1492993 * (3 ^ 58))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (2654209 * (1990657 * (1492993 * (3 ^ 60))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 61))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 64))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (2654209 * (1492993 * (3 ^ 62))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (1492993 * (3 ^ 66))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (2654209 * (1990657 * (3 ^ 65))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (1990657 * (3 ^ 69))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1990657 * (3 ^ 69))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (2654209 * (3 ^ 72))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (2654209 * (3 ^ 72))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (3 ^ 76))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (3 ^ 76))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (3 ^ 80))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 67)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (1179649 * (5308417 * (1769473 * (1990657 * (1492993 * (3 ^ 72)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1179649 * (5308417 * (1769473 * (1990657 * (1492993 * (3 ^ 71)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (2654209 * (1990657 * (1492993 * (3 ^ 72)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (1990657 * (1492993 * (3 ^ 72)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 78)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (2654209 * (1492993 * (3 ^ 75)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (2654209 * (1492993 * (3 ^ 79)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 78)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (2654209 * (1990657 * (3 ^ 82)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (1990657 * (3 ^ 82)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (3 ^ 88)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (3 ^ 85)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (2654209 * (3 ^ 89)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (3 ^ 89)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (3 ^ 93)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 81))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 84))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (3 ^ 84))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 85))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (2654209 * (1990657 * (1492993 * (3 ^ 85))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (1990657 * (1492993 * (3 ^ 89))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (1990657 * (995329 * (3 ^ 89))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1492993 * (3 ^ 92))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (3 ^ 92))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 95))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 95))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (1990657 * (3 ^ 99))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (1990657 * (3 ^ 99))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (147457 * (3 ^ 105))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (3 ^ 102))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (3 ^ 109))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 92)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (1990657 * (995329 * (1492993 * (3 ^ 96)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 98)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (1492993 * (3 ^ 99)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 98)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (3 ^ 102)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (3 ^ 102)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (1990657 * (995329 * (3 ^ 106)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (1990657 * (995329 * (3 ^ 106)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1492993 * (3 ^ 109)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (3 ^ 109)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 112)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (3 ^ 114)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (3 ^ 121)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (3 ^ 118)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 108))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 105))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 109))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 109))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (1990657 * (995329 * (1492993 * (3 ^ 113))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (746497 * (3 ^ 113))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (1492993 * (3 ^ 116))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 115))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (3 ^ 119))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (995329 * (3 ^ 121))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (3 ^ 124))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (3 ^ 127))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (3 ^ 128))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (3 ^ 130))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (1990657 * (995329 * (1492993 * (746497 * (3 ^ 117)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 117)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (1492993 * (746497 * (3 ^ 120)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (746497 * (3 ^ 119)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (746497 * (3 ^ 123)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 122)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (331777 * (3 ^ 127)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (995329 * (331777 * (3 ^ 129)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (3 ^ 131)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (995329 * (3 ^ 134)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (995329 * (3 ^ 135)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (995329 * (3 ^ 137)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (3 ^ 140)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 125))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 128))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (1492993 * (746497 * (3 ^ 126))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (331777 * (746497 * (3 ^ 131))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 130))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (995329 * (331777 * (1492993 * (3 ^ 136))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (1492993 * (3 ^ 134))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (3 ^ 139))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (995329 * (331777 * (3 ^ 142))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (995329 * (331777 * (3 ^ 143))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (995329 * (331777 * (3 ^ 145))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (3 ^ 147))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 133)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 137)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 134)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 140)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (1492993 * (746497 * (3 ^ 138)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (746497 * (3 ^ 143)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 142)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 149)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 146)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (995329 * (331777 * (1492993 * (3 ^ 152)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (1492993 * (3 ^ 150)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (3 ^ 155)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 145))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 148))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 145))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 149))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 146))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 153))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 150))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 156))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (1492993 * (746497 * (3 ^ 154))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (746497 * (3 ^ 159))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 158))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (12289 * (3 ^ 166))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime12289 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 155)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 156)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 156)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 157)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 160)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 161)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 163)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl

lemma of_prime_pairs
    (pairs : ∀ L : ℕ, ∃ (S : Finset ℕ) (R : ℕ), S.Nonempty ∧
      ∀ q ∈ S, L < q ∧ 2 < q ∧ q.Prime ∧ q - 1 < S.card * R ∧
        (∃ t h : ℕ, t.Prime ∧ 0 < h ∧ h ≤ 104 ∧ 36 ^ h < t ∧
          q - 1 = 36 ^ h * (t - 1)) ∧
        ∀ r : ℕ, r.Prime → r ∣ q - 1 → r = 2 ∨ r = 3 ∨ R ≤ r) :
    type_of% @Erdos456.erdos_456.parts.iii := by
  apply reduce_to_count
  intro L
  obtain ⟨S, R, hne, hs⟩ := pairs L
  refine ⟨S, R, hne, ?_⟩
  intro q hq
  obtain ⟨hl, hq2, hp, hsize, ⟨t, h, ht, h0, h1, hb, he⟩, rough⟩ := hs q hq
  obtain ⟨hs2, hs3⟩ := scales h h0 h1
  exact ⟨hl, hq2, hp, hsize, scale_cover ht hb he hs2, scale_cover ht hb he hs3, rough⟩

lemma diff_level {X n v i j : ℕ} (hn : n ≤ 2 * X) (hv : X < v) (h : i < j) :
    36 ^ i * n < 36 ^ j * v := by
  calc
    36 ^ i * n < 36 ^ i * (36 * v) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 36 ^ (i + 1) * v := by rw [pow_succ, mul_assoc]
    _ ≤ 36 ^ j * v :=
      Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) h)

lemma rough_form {n R j r : ℕ} (hr : r.Prime) (hd : r ∣ 36 ^ j * n)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → R ≤ p) : r = 2 ∨ r = 3 ∨ R ≤ r := by
  rcases hr.dvd_mul.mp hd with h | h
  · have hr36 : r ∣ (2 * 3) ^ 2 := hr.dvd_of_dvd_pow h
    rcases hr.dvd_mul.mp (hr.dvd_of_dvd_pow hr36) with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3))
  · exact Or.inr (Or.inr (rough r hr h))

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos456.erdos_456.parts.iii := by
  intro h1 h2 h3 h4
  have hs := h4 h1 h2 h3
  apply of_prime_pairs
  intro L
  obtain ⟨X, R, T, hX, hcard, hT⟩ := hs (L + 36 ^ 104)
  have hlevels : ∀ n ∈ T, ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 105 ∧
      Nat.Prime (36 ^ i * n + 1) ∧ Nat.Prime (36 ^ j * n + 1) :=
    fun n hn => (hT n hn).2.2.2
  choose! i j hij using hlevels
  let Q (n : ℕ) := 36 ^ j n * n + 1
  have hinj : Set.InjOn Q (T : Set ℕ) := by
    intro n hn v hv he
    have h1 := hT n hn
    have h2 := hT v hv
    have heq : 36 ^ j n * n = 36 ^ j v * v := Nat.add_right_cancel he
    rcases lt_trichotomy (j n) (j v) with h | h | h
    · exact ((diff_level h1.2.1 h2.1 h).ne heq).elim
    · rw [h] at heq
      exact Nat.eq_of_mul_eq_mul_left (by positivity) heq
    · exact ((diff_level h2.2.1 h1.1 h).ne heq.symm).elim
  have hne : T.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hcard
    simp at hcard
  refine ⟨T.image Q, R, hne.image Q, ?_⟩
  intro q hq
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hi, hij', hj, hp, hq'⟩ := hij n hn
  obtain ⟨hx, hu, rough, _⟩ := hT n hn
  have hlo (a : ℕ) : n ≤ 36 ^ a * n :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hjn := hlo (j n)
  have hin := hlo (i n)
  have hsize := lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 36) hj) hu) hcard
  dsimp only [Q]
  rw [Finset.card_image_of_injOn hinj, Nat.add_sub_cancel]
  refine ⟨by omega, by omega, hq', hsize, ?_, fun r hr hd => rough_form hr hd rough⟩
  refine ⟨36 ^ i n * n + 1, j n - i n, hp, by omega, by omega, ?_, ?_⟩
  · have hh : 36 ^ (j n - i n) ≤ 36 ^ 104 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hij'.le]

end OMA.R_Erdos456_erdos_456_parts_iii_R3
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404427 (@kent234535)
section
open Finset Filter

namespace OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1

def H1 : Prop :=
  ∀ k N : ℕ, (∑ n ∈ Icc 1 N, (k:ℝ)^n.primeFactors.card / n) ≤ (1 + Real.log N)^k

def H2 : Prop :=
  ∀ (X D : ℕ) (v : ℕ → ℕ → ℝ),
    (∑ n ∈ Ioc X (2*X), ∑ d ∈ Icc 1 D, ∑ b ∈ range d,
      if n ≡ b [MOD d] then v d b else 0) ≤
    (X:ℝ) * (∑ d ∈ Icc 1 D, ∑ b ∈ range d, v d b / d) +
      ∑ d ∈ Icc 1 D, ∑ b ∈ range d, |v d b|

-- 二次型公式参照 AxiomMath/PrimeGapsLib, PrimeGapsTheory/Sieve/Certificate/Explicit.lean。
-- 两个 G 序列满足幂级数 F 的 k 次幂微分所得递推，F 的第 i 项为 (2i)!/i!。
-- 105 维 Maynard 泛函在 (1-P₁)^a P₂^c 基底上的整系数检验。
-- 两个矩同时乘 162!，从而能直接比较整数。
def H3 : Prop :=
  let f := Nat.factorial
  let s := fun n (u : ℕ → ℕ) => ((List.range (n+1)).map u).sum
  let b := fun n r => f n / (f r * f (n-r))
  let ok := fun (k : ℕ) (g : ℕ → ℕ) => g 0 = 1 ∧ ∀ j ∈ List.range 12,
    let n := j+1
    n*g n = s n fun i => ((k+1)*i-n)*b n i*f (2*i)*g (n-i)
  ∃ v w : List ℕ,
  let g := fun i : ℕ => v[i]?.getD 0
  let h := fun i : ℕ => w[i]?.getD 0
  ok 104 g ∧ ok 105 h ∧ (let t : List (ℕ × ℕ × ℤ) → Bool → ℤ := fun p j =>
    (p.map fun ⟨a,c,x⟩ => (p.map fun ⟨u,d,y⟩ =>
      let n := 105+a+u+2*c+2*d
      let z := if j then f a*f u*(s c fun r => s d fun l =>
        let A := 2*(c-r)
        let B := 2*(d-l)
        b c r*b d l*f A*f B*b (a+u+A+B+2) (a+A+1)*g (r+l))
        else f (a+u)*h (c+d)
      x*y*(↑(z*(f 162/f (n+j.toNat))) : ℤ)).sum).sum
  ∃ p : List (ℕ × ℕ × ℤ), (∀ z ∈ p, z.1+2*z.2.1 ≤ 28 ∧ z.2.1 ≤ 6) ∧
    0 < t p false ∧ 4002*t p false < 105000*t p true)

def H4 : Prop :=
  (let f := Nat.factorial
  let s := fun n (u : ℕ → ℕ) => ((List.range (n+1)).map u).sum
  let b := fun n r => f n / (f r * f (n-r))
  let ok := fun (k : ℕ) (g : ℕ → ℕ) => g 0 = 1 ∧ ∀ j ∈ List.range 12,
    let n := j+1
    n*g n = s n fun i => ((k+1)*i-n)*b n i*f (2*i)*g (n-i)
  ∃ v w : List ℕ,
  let g := fun i : ℕ => v[i]?.getD 0
  let h := fun i : ℕ => w[i]?.getD 0
  ok 104 g ∧ ok 105 h ∧ (let t : List (ℕ × ℕ × ℤ) → Bool → ℤ := fun p j =>
    (p.map fun ⟨a,c,x⟩ => (p.map fun ⟨u,d,y⟩ =>
      let n := 105+a+u+2*c+2*d
      let z := if j then f a*f u*(s c fun r => s d fun l =>
        let A := 2*(c-r)
        let B := 2*(d-l)
        b c r*b d l*f A*f B*b (a+u+A+B+2) (a+A+1)*g (r+l))
        else f (a+u)*h (c+d)
      x*y*(↑(z*(f 162/f (n+j.toNat))) : ℤ)).sum).sum
  ∃ p : List (ℕ × ℕ × ℤ), (∀ z ∈ p, z.1+2*z.2.1 ≤ 28 ∧ z.2.1 ≤ 6) ∧
    0 < t p false ∧ 4002*t p false < 105000*t p true)) →
  ∃ k K : ℕ, ∀ B : ℕ, ∃ᶠ X : ℕ in atTop, ∃ (R : ℕ) (c v : ℕ → ℕ → ℝ),
    let D := Icc 1 ⌊(X:ℝ)^((4999:ℝ)/10000)⌋₊
    let w := fun (f : ℕ → ℕ → ℝ) (n : ℕ) =>
      ∑ d ∈ D, ∑ b ∈ range d, if n ≡ b [MOD d] then f d b else 0
    let A : ℕ → ℕ := fun i => 36^i
    let L := fun i : ℕ => ∑ d ∈ D, ∑ b ∈ range d, c d b *
      (if (A i*b+1).Coprime (A i*d) then (A i:ℝ) / (A i*d).totient else 0)
    Real.log X ^ B ≤ (R:ℝ) ∧
    (∀ n ∈ Ioc X (2*X), 0 < w c n → ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
    (∀ n ∈ Ioc X (2*X), max (w c n) 0 ≤ w v n) ∧
    (∀ n ∈ Ioc X (2*X), max (w c n) 0 ^ 2 ≤ Real.log X ^ K *
      ∑ i ∈ range 106, (k:ℝ) ^ (if i = 0 then n else A i*n+1).primeFactors.card) ∧
    (∀ i ∈ Icc 1 105, ∀ d ∈ D,
      (∑ b ∈ range d, |c d b|)^2 * (2 + (A i:ℝ)*d / (A i*d).totient) +
        (∑ b ∈ range d, |v d b|) ≤ Real.log X ^ K * (k:ℝ)^d.primeFactors.card) ∧
    (∀ i ∈ Icc 1 105, 0 ≤ L i) ∧
    (∑ d ∈ D, ∑ b ∈ range d, v d b / d) + 3 ≤
      ((99999:ℝ)/100000 / Real.log X) * ∑ i ∈ Icc 1 105, L i

lemma level_saving (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, (↑⌊(X:ℝ)^((4999:ℝ)/10000)⌋₊ : ℝ) * Real.log X ^ j ≤ X := by
  have hs := (isLittleO_log_rpow_rpow_atTop (j : ℝ)
    (show 0 < (5001:ℝ)/10000 by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs, eventually_gt_atTop (1:ℕ)]
    with X h hx
  have hX : 1 < (X:ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hX
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (pow_pos hl j),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _), one_mul] at h
  refine le_trans (mul_le_mul (Nat.floor_le (by positivity)) h (by positivity)
    (by positivity)) ?_
  rw [← Real.rpow_add (by positivity), show (4999:ℝ)/10000 + 5001/10000 = 1 by norm_num,
    Real.rpow_one]

lemma partial_mass {k N : ℕ} (h : H1) {s : Finset ℕ} {f : ℕ → ℕ}
    (hi : Set.InjOn f (s : Set ℕ)) (hr : ∀ n ∈ s, f n ∈ Icc 1 N) :
    ∑ n ∈ s, (k:ℝ)^(f n).primeFactors.card / f n ≤ (1+Real.log N)^k := by
  refine le_trans ?_ (h k N)
  rw [← sum_image hi (f := fun n : ℕ => (k:ℝ)^n.primeFactors.card / n)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hr) (fun _ _ _ => by positivity)

lemma linear_mass {k X : ℕ} (h : H1) (i : ℕ) (hi : i ∈ range 106) :
    let C : ℕ := 36^105*2+1
    (∑ n ∈ Ioc X (2*X),
      (k:ℝ)^(if i = 0 then n else (36:ℕ)^i*n+1).primeFactors.card) ≤
        ((C*X:ℕ):ℝ) * (1+Real.log (C*X:ℕ))^k := by
  intro C
  let f := fun n : ℕ => if i = 0 then n else 36^i*n+1
  have hin : Set.InjOn f (Ioc X (2*X) : Set ℕ) := by
    intro n _ m _ he
    by_cases i0 : i = 0
    · simpa [f,i0] using he
    · simp only [f, if_neg i0, Nat.add_right_cancel_iff] at he
      exact Nat.eq_of_mul_eq_mul_left (by positivity) he
  have hr : ∀ n ∈ Ioc X (2*X), f n ∈ Icc 1 (C*X) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have hib : i ≤ 105 := Nat.le_of_lt_succ (mem_range.mp hi)
    have hu' := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 36) hib) hu
    rw [← mul_assoc] at hu'
    apply mem_Icc.mpr
    dsimp only [C,f]
    rw [add_mul, one_mul]
    split <;> constructor <;> omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (partial_mass (k := k) h hin hr) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hr n hn)
  change (k:ℝ)^(f n).primeFactors.card ≤ _
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast (show 0 < f n from h1)), mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) (by positivity)

lemma row_mono (X d a : ℕ) (hd : 0 < d) (hdx : d ≤ X) (u v P : ℝ)
    (hv : 0 ≤ v) (h : u^2 * (2 + (a:ℝ)*d / (a*d).totient) + v ≤ P) :
    u^2 * (1 + (X:ℝ)/d + (a:ℝ)*X / (a*d).totient) ≤ X * (P/d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hlo : 1 ≤ (X:ℝ)/d := (one_le_div hd').mpr (by exact_mod_cast hdx)
  calc
    _ ≤ u^2 * ((X:ℝ)/d + X/d + (a:ℝ)*X / (a*d).totient) := by gcongr
    _ = (X:ℝ) * ((u^2 * (2 + (a:ℝ)*d / (a*d).totient))/d) := by
      have he : (a:ℝ)*X / (a*d).totient = (X:ℝ)/d * (a*d / (a*d).totient : ℝ) := by
        rw [← mul_div_assoc, ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hd'.ne', mul_comm]
      rw [he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ((le_add_of_nonneg_right hv).trans h) hd'.le) (by positivity)

lemma linear_gain (D : Finset ℕ) (a : ℕ) (c : ℕ → ℕ → ℝ) (Z Y : ℝ)
    (hl : 0 ≤ ∑ d ∈ D, ∑ b ∈ range d, c d b *
      (if (a*b+1).Coprime (a*d) then (a:ℝ) / (a*d).totient else 0))
    (ha : 0 < a) (hY : Z*a ≤ Y) :
    Z * (∑ d ∈ D, ∑ b ∈ range d, c d b *
      (if (a*b+1).Coprime (a*d) then (a:ℝ) / (a*d).totient else 0)) ≤
    ∑ d ∈ D, ∑ b ∈ range d, c d b *
      (if (a*b+1).Coprime (a*d) then Y / (a*d).totient else 0) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity : 0 < (a:ℝ))).mpr hY) hl) ?_
  simp_rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro b _
  split
  · rw [mul_left_comm, ← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]
  · simp

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos456_erdos_456_parts_iii_R3.H3 := by
  intro hm hap hn hstep
  have hw := hstep hn
  obtain ⟨k,K,hk⟩ := hw
  let C : ℕ := 36^105*2+1
  let J := K + 2*k
  let G : ℝ := (36:ℝ)^105 * 2 * 105^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨J+1, ?_⟩
  refine ((hk (J+1)).and_eventually ((eventually_gt_atTop (1:ℕ)).and
    ((level_saving J).and (hlog.eventually (eventually_gt_atTop
      (max (G * 106 * C) (max 210 (1 + Real.log C)))))))).mono ?_
  rintro X ⟨⟨R,c,v,hl,rough,hmaj,hpoint,hrow,hpos,hmodel⟩,hx,hs,hlarge⟩
  have hX : 1 < (X:ℝ) := by exact_mod_cast hx
  have hp := Real.log_pos hX
  have hX' : 0 < (X:ℝ) := by linarith
  obtain ⟨hGL,hsize,hlc⟩ := (show G * 106 * C < Real.log X ∧ 210 < Real.log X ∧
      1 + Real.log C < Real.log X by simpa only [max_lt_iff] using hlarge)
  let D := ⌊(X:ℝ)^((4999:ℝ)/10000)⌋₊
  let U := Icc 1 D
  let w := fun (f : ℕ → ℕ → ℝ) (n : ℕ) =>
    ∑ d ∈ U, ∑ b ∈ range d, if n ≡ b [MOD d] then f d b else 0
  let P := fun d : ℕ => Real.log X ^ K * (k:ℝ)^d.primeFactors.card
  have hd : D ≤ X :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hX.le (by norm_num))
  have hsub : ∀ d ∈ U, d ∈ Icc 1 (C*X) := fun d hd' =>
    mem_Icc.mpr ⟨(mem_Icc.mp hd').1,(mem_Icc.mp hd').2.trans
       (hd.trans (Nat.le_mul_of_pos_left X hC))⟩
  have hdlog := Real.log_nonneg (show 1 ≤ (↑(C*X:ℕ) : ℝ) from by
    exact_mod_cast (show 1 ≤ C*X from Nat.mul_pos hC (by omega)))
  have hpower : Real.log X ^ K * (1+Real.log (C*X:ℕ))^k ≤ Real.log X ^ J := by
    have hle : 1 + Real.log (C*X:ℕ) ≤ Real.log X ^ 2 := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      nlinarith only [hlc,hsize]
    dsimp [J]
    rw [pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle k) (by positivity)
  have hmP : (∑ d ∈ U, P d / d) ≤ Real.log X ^ J := by
    simp only [P,mul_div_assoc,← mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left
      (partial_mass (k := k) hm (f := id) (Set.injOn_id _) hsub) (by positivity)) hpower
  have hsumP : (∑ d ∈ U, P d) ≤ (X:ℝ) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hmP (Nat.cast_nonneg D)).trans hs)
    rw [mul_sum]
    apply sum_le_sum
    intro d h
    have hdpos : 0 < d := (mem_Icc.mp h).1
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp h).2) (by unfold P; positivity)
  refine ⟨R,c,rough,?_,?_,?_⟩
  · have hs2 : (∑ n ∈ Ioc X (2*X), max (w c n) 0 ^ 2) ≤
         106 * ((C*X:ℕ):ℝ) * Real.log X ^ J := by
      refine le_trans (sum_le_sum hpoint) ?_
      rw [← mul_sum, sum_comm]
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum
        (fun i hi => linear_mass (X:=X) (k:=k) hm i hi)) (by positivity)) ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      rw [Nat.cast_ofNat]
      convert mul_le_mul_of_nonneg_left hpower (by positivity : (0:ℝ) ≤ 106 * ↑(C*X:ℕ)) using 1
      ring
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs2 hG.le) ?_
    calc
      _ = (G*106*C) * (Real.log X ^ J * X) := by push_cast; ring
      _ < Real.log X * (Real.log X ^ J * X) := mul_lt_mul_of_pos_right hGL (by positivity)
      _ = Real.log X ^ (J+1) * X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
  · intro i hi
    refine le_trans (sum_le_sum fun d h => row_mono X d (36^i) (mem_Icc.mp h).1
      ((mem_Icc.mp h).2.trans hd) _ _ _ (by positivity) (hrow i hi d h)) ?_
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left hmP (Nat.cast_nonneg X)) ?_
    rw [le_div_iff₀ (by norm_num), pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hsize.le
      (by positivity : 0 ≤ Real.log X ^ J * (X:ℝ))]
  · intro Y hY
    have herr : (∑ d ∈ U, ∑ b ∈ range d, |v d b|) ≤ (X:ℝ) := by
      refine le_trans (sum_le_sum ?_) hsumP
      intro d h
      exact le_trans (le_add_of_nonneg_left (by positivity)) (hrow 1 (by decide) d h)
    have hleft := (sum_le_sum hmaj).trans (hap X D v)
    refine le_trans (add_le_add_left hleft (2*(X:ℝ))) ?_
    refine le_trans ?_ (sum_le_sum fun i hi => linear_gain U (36^i) c
      (X * ((99999:ℝ)/100000 / Real.log X)) (Y i) (hpos i hi)
      (by positivity) (by convert (hY i hi).1 using 1; push_cast; ring))
    rw [← mul_sum, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmodel (Nat.cast_nonneg X))
    rw [mul_add]
    linarith only [herr]
end OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404434 (@kent234535)
section
-- Adapted from lefttosolve2/open-math-agents,
-- proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.lean (Apache-2.0).
-- Changes: use the concrete inequality in this module and specialize it at N+1.
namespace ProgressionEstimate

noncomputable def E (x q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |(x.primeCountingMod q a : ℝ) - (x.primeCounting : ℝ) / (q.totient : ℝ)|

def Estimate : Prop := ∀ θ : ℝ, θ < 1/2 → ∀ A : ℝ, 0 < A →
  ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A

end ProgressionEstimate
/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Use the maximal globally centered Mangoldt discrepancy, in the form
used in @kimihiro64's Apache-2.0 bombieri-vinogradov formalization
(commit 7a1748306e026825ed6a5555516cc2f28989b2ac).
Finite Abel summation removes the logarithmic weight. The higher prime
powers cost at most ψ(x)−ϑ(x) per modulus, which Chebyshev's bound absorbs
for every exponent strictly below one half. -/
namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1

open Finset Real Filter ArithmeticFunction ProgressionEstimate

/-- The maximal weighted estimate, centered at the global Mangoldt sum. -/
def H1 : Prop := ∀ θ : ℝ, θ < 1/2 → ∀ A : ℝ, 0 < A → ∃ C > (0:ℝ),
  ∀ x : ℕ, 2 < x → ∃ M : ℕ → ℝ,
  (∀ q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
    |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
      - 1 / q.totient) * (Λ n : ℝ)| ≤ M q) ∧
  ∑ q ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, M q ≤ C*x/(Real.log x)^A

/-- Finite partial summation for bounded coefficients: remove higher prime
powers, then remove log p using monotonicity of its reciprocal. -/
def H2 : Prop := ∀ (x : ℕ) (f : ℕ → ℝ) (M : ℝ), 2 ≤ x →
  (∀ n ≤ x, |f n| ≤ 1) →
  (∀ t ≤ x, |∑ n ∈ Icc 1 t, f n * (Λ n : ℝ)| ≤ M) →
  |∑ p ∈ Nat.primesLE x, f p| ≤ (M + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2

lemma power_saving {θ A : ℝ} (ht : θ < 1/2) (ha : 0<A) :
    ∃ D > (0:ℝ), ∀ x : ℕ, 2<x →
      (⌊(x:ℝ)^θ⌋₊:ℝ) * (Chebyshev.psi x - Chebyshev.theta x) ≤ D*x/(Real.log x)^A := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := max c 1
  have hk : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let e := (1/2-θ)/A
  have he : 0<e := div_pos (sub_pos.mpr ht) ha
  refine ⟨K/e^A,by positivity,?_⟩
  intro x hx
  have xp : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have xl : (1:ℝ)<x := by exact_mod_cast (by omega : 1<x)
  have lg := log_pos xl
  have lw := rpow_le_rpow lg.le (log_natCast_le_rpow_div x he) ha.le
  rw [div_rpow (by positivity) he.le, ← rpow_mul xp.le] at lw
  have expid : θ + 1/2 + e*A = 1 := by dsimp [e]; field_simp; ring
  apply (le_div_iff₀ (rpow_pos_of_pos lg A)).2
  calc
    _ ≤ ((x:ℝ)^θ * (K*sqrt x)) * (Real.log x)^A := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg lg.le A)
      refine (mul_le_mul_of_nonneg_left ((hc x).trans (mul_le_mul_of_nonneg_right
        (le_max_left c 1) (sqrt_nonneg _))) (Nat.cast_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (rpow_nonneg xp.le θ)) (mul_nonneg hk.le (sqrt_nonneg _))
    _ ≤ ((x:ℝ)^θ * (K*sqrt x)) * (x^(e*A)/e^A) := by gcongr
    _ = K/e^A*((x:ℝ)^θ*x^(1/2:ℝ)*x^(e*A)) := by rw [sqrt_eq_rpow]; ring
    _ = _ := by rw [← rpow_add xp,← rpow_add xp,expid,rpow_one]

lemma residue_sum (x q : ℕ) (a : (ZMod q)ˣ) :
    (∑ n ∈ Nat.primesLE x, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
      - 1/q.totient)) = (x.primeCountingMod q a:ℝ) - (x.primeCounting:ℝ)/q.totient := by
  have sets : ((Nat.primesLE x).filter fun n : ℕ => (n : ZMod q) = (a : ZMod q)) =
      ((range (x+1)).filter fun n : ℕ => n.Prime ∧ (n : ZMod q) = (a : ZMod q)) := by
    ext n
    simp only [mem_filter,Nat.mem_primesLE,mem_range,Nat.lt_succ_iff,and_assoc]
  rw [sum_sub_distrib, sum_boole,sets,Nat.primeCountingMod,sum_const,nsmul_eq_mul,
    Nat.primesLE_card_eq_primeCounting]
  ring

theorem main : H1 → H2 → ProgressionEstimate.Estimate := by
  classical
  intro weighted abel θ ht A ha
  obtain ⟨C,hc,h⟩ := weighted θ ht A ha
  obtain ⟨D,hd,err⟩ := power_saving ht ha
  have log2 : 0<Real.log 2 := log_pos (by norm_num)
  refine ⟨(C+D)/Real.log 2,by positivity,?_⟩
  intro x hx
  let Q := ⌊(x:ℝ)^θ⌋₊
  obtain ⟨M,major,mean⟩ := h x hx
  let r := Chebyshev.psi x - Chebyshev.theta x
  have each (q : ℕ) (hq : q ∈ Icc 1 Q) : E x q ≤ (M q + r)/Real.log 2 := by
    obtain ⟨qpos,_⟩ := mem_Icc.mp hq
    have φ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr qpos
    unfold E
    apply ciSup_le
    intro a
    rw [← residue_sum]
    apply abel x _ (M q) (by omega) _ (major q hq a)
    intro n _
    have inv : (1:ℝ)/q.totient ≤ 1 := (div_le_one (by linarith)).mpr φ
    have nn : 0 ≤ (1:ℝ)/q.totient := by positivity
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  calc
    ∑ q ∈ Icc 1 Q, E x q ≤ ∑ q ∈ Icc 1 Q, (M q+r)/Real.log 2 := sum_le_sum each
    _ = ((∑ q ∈ Icc 1 Q, M q) + Q*r)/Real.log 2 := by
      rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp
    _ ≤ (C*x/(Real.log x)^A + D*x/(Real.log x)^A)/Real.log 2 :=
      div_le_div_of_nonneg_right (add_le_add mean (err x hx)) log2.le
    _ = _ := by ring

end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1


namespace OMACombCase1


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! The two inputs are the imprimitive character reduction and the primitive
maximal mean. Their common conductor weight uses the normalization of
@kimihiro64's Bombieri–Vinogradov project, commit
7a1748306e026825ed6a5555516cc2f28989b2ac (Apache-2.0). -/
namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1

open Finset Real Filter ArithmeticFunction
open scoped Classical

/-- Orthogonality, induction of characters and the summed Euler correction. -/
def H1 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∀ x Q : ℕ, 2 < x → ∃ M : ℕ → ℝ,
    (∀ q ∈ Icc 1 Q, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
      |∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
        - 1/q.totient) * (Λ n : ℝ)| ≤ M q) ∧
    ∑ q ∈ Icc 1 Q, M q ≤ (1 + Real.log Q)^2 * (∑ d ∈ Icc 1 Q, P x d) +
      Q * Real.log Q * Real.log x / Real.log 2

/-- Arbitrary logarithmic saving in the primitive nonprincipal conductor mean. -/
def H2 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∀ θ : ℝ, θ < 1/2 → ∀ B : ℝ, 0 < B → ∃ C > (0:ℝ), ∀ x : ℕ, 2 < x →
    ∑ d ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, P x d ≤ C*x/(Real.log x)^B

lemma cutoff_log_cost {θ B : ℝ} (ht : θ < 1) (hb : 0 < B) :
    ∃ D > (0:ℝ), ∀ x : ℕ, 2 < x → (⌊(x:ℝ)^θ⌋₊:ℝ) * (Real.log x)^B ≤ D*x := by
  let e := (1-θ)/B
  have he : 0<e := div_pos (sub_pos.mpr ht) hb
  refine ⟨1/e^B, by positivity, ?_⟩
  intro x hx
  have xp : (0:ℝ)<x := by exact_mod_cast (by omega : 0<x)
  have x1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1≤x)
  have lw := rpow_le_rpow (log_nonneg x1) (log_natCast_le_rpow_div x he) hb.le
  rw [div_rpow (by positivity) he.le, ← rpow_mul xp.le] at lw
  have powId : θ+e*B = 1 := by dsimp [e]; field_simp; ring
  calc
    _ ≤ (x:ℝ)^θ * (x^(e*B)/e^B) :=
      mul_le_mul (Nat.floor_le (rpow_nonneg xp.le θ)) lw (rpow_nonneg (log_nonneg x1) _) (rpow_nonneg xp.le _)
    _ = (x:ℝ)^(θ+e*B)/e^B := by rw [rpow_add xp]; ring
    _ = _ := by rw [powId,rpow_one]; ring

theorem main : H1 → H2 → OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1.H1 := by
  intro lift prim θ ht A ha
  obtain ⟨C,hC,hm⟩ := prim θ ht (A+2) (by linarith)
  obtain ⟨D,hD,hd⟩ := cutoff_log_cost (B := A+2) (by linarith : θ<1) (by linarith)
  have l2 : 0 < Real.log 2 := log_pos (by norm_num)
  refine ⟨4*C+D/Real.log 2, by positivity, ?_⟩
  intro x hx
  let Q := ⌊(x:ℝ)^θ⌋₊
  obtain ⟨M,major,total⟩ := lift x Q hx
  refine ⟨M,major,total.trans ?_⟩
  have x3 : (3:ℝ) ≤ x := by exact_mod_cast (by omega : 3 ≤ x)
  have xp : (0:ℝ)<x := by linarith
  have x1 : (1:ℝ) ≤ x := by linarith
  have L : 1 ≤ Real.log x := (le_log_iff_exp_le xp).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
  have lpos : 0 < Real.log x := by linarith
  have qx : (Q:ℝ) ≤ x := (Nat.floor_le (rpow_nonneg xp.le θ)).trans (by
    simpa using (rpow_le_rpow_of_exponent_le x1 (by linarith : θ ≤ 1)))
  have lq : 0 ≤ Real.log Q ∧ Real.log Q ≤ Real.log x := by
    by_cases z : Q=0
    · simp [z, lpos.le]
    have q1 : (1:ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    exact ⟨log_nonneg q1,log_le_log (by linarith) qx⟩
  have logs : (1+Real.log Q)^2 ≤ 4*(Real.log x)^2 := by
    have lo : 0 ≤ 2*Real.log x-(1+Real.log Q) := by linarith [lq.2]
    have hi : 0 ≤ 2*Real.log x+(1+Real.log Q) := by linarith [lq.1]
    nlinarith [mul_nonneg lo hi]
  have prod : (Real.log x)^(A+2) = (Real.log x)^A * (Real.log x)^2 := by rw [rpow_add lpos,rpow_two]
  have liftBound := mul_le_mul_of_nonneg_left (hm x hx) (sq_nonneg (1+Real.log Q))
  refine (add_le_add liftBound (le_refl _)).trans ?_
  have lA := rpow_pos_of_pos lpos A
  have first : (1+Real.log Q)^2 * (C*x/(Real.log x)^(A+2)) ≤ 4*C*x/(Real.log x)^A := by
    calc
      _ ≤ 4*(Real.log x)^2 * (C*x/(Real.log x)^(A+2)) := by gcongr
      _ = _ := by rw [prod]; field_simp
  have second : (Q:ℝ)*Real.log Q*Real.log x/Real.log 2 ≤ (D/Real.log 2)*x/(Real.log x)^A := by
    apply (le_div_iff₀ lA).mpr
    have est : (Q:ℝ) * (Real.log x)^A * (Real.log x)^2 ≤ D*x := by
      simpa only [prod, mul_assoc] using hd x hx
    have hqmul := mul_le_mul_of_nonneg_left lq.2 (show 0 ≤ (Q:ℝ)*Real.log x*(Real.log x)^A by positivity)
    calc
      _ = ((Q:ℝ)*Real.log Q*Real.log x*(Real.log x)^A)/Real.log 2 := by ring
      _ ≤ (D*x)/Real.log 2 := div_le_div_of_nonneg_right (by nlinarith) l2.le
      _ = _ := by ring
  calc
    _ ≤ 4*C*x/(Real.log x)^A + (D/Real.log 2)*x/(Real.log x)^A := add_le_add first second
    _ = _ := by ring
end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1




-- Reused by lts-wiki: OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1.H2 states the same proposition as OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2,
-- solved in proofs/Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.lean (LTS 2833412). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2833412018b05ee918168e6fb62de938663c18a3/proofs/Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

-- Credit: @LordMike
-- Port of reductions/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.

/- Scalar cutoff, reciprocal Abel summation and logarithmic estimates adapted from
Jonas Whidden (@kimihiro64), Bombieri–Vinogradov in Lean, commit
7a1748306e026825ed6a5555516cc2f28989b2ac, used under Apache-2.0. -/
section
namespace BombieriVinogradov.RealAnalysis


theorem floor_half_bounds {T : Real} (hT : 2 <= T) :
    And (1 <= Nat.floor T)
      (And ((Nat.floor T : Real) <= T) (T / 2 <= (Nat.floor T : Real))) := by
  have hOne : (1 : Real) <= T := by linarith
  have hRaw : (((1 : Nat) : Real) <= T) := by simpa only [Nat.cast_one] using hOne
  have hUpper : (Nat.floor T : Real) <= T := Nat.floor_le (show 0 <= T by linarith)
  refine And.intro (Nat.le_floor hRaw) (And.intro hUpper ?_)
  have hFloor := Nat.lt_floor_add_one T
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem polylog_floor_cutoff_bounds {X B : Real}
    (hX : Real.exp (4 : Real) <= X) (hB : 1 <= B) :
    And (1 <= Nat.floor ((Real.log X) ^ B))
      (And ((Nat.floor ((Real.log X) ^ B) : Real) <= (Real.log X) ^ B)
        ((Real.log X) ^ B / 2 <= (Nat.floor ((Real.log X) ^ B) : Real))) := by
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogOne : 1 <= Real.log X := by linarith
  have hPower : Real.log X <= (Real.log X) ^ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hLogOne hB
  have hTwo : 2 <= (Real.log X) ^ B := by linarith
  exact floor_half_bounds hTwo

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem exists_bounded_half_power_gap {theta : Real} (hTheta : theta < 1 / 2) :
    exists delta : Real, And (0 < delta) (And (delta <= 1 / 6) (theta + delta <= 1 / 2)) := by
  have hPos : 0 < min (1 / 6 : Real) (1 / 2 - theta) :=
    lt_min (by linarith) (by linarith)
  have hCap := min_le_left (1 / 6 : Real) (1 / 2 - theta)
  have hGap := min_le_right (1 / 6 : Real) (1 / 2 - theta)
  exact Exists.intro (min (1 / 6 : Real) (1 / 2 - theta))
    (And.intro hPos (And.intro hCap (by linarith)))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem eventually_log_rpow_le_rpow (b : Real) {delta : Real} (hDelta : 0 < delta) :
    Filter.Eventually (fun X : Real => (Real.log X) ^ b <= X ^ delta) Filter.atTop := by
  have hBound := (_root_.isLittleO_log_rpow_rpow_atTop b hDelta).def
    (show (0 : Real) < 1 from zero_lt_one)
  refine (hBound.and (Filter.eventually_ge_atTop (1 : Real))).mono ?_
  intro X h
  have hX : 0 <= X := zero_le_one.trans h.2
  have hLog : 0 <= (Real.log X) ^ b := Real.rpow_nonneg (Real.log_nonneg h.2) b
  have hPower : 0 <= X ^ delta := Real.rpow_nonneg hX delta
  simpa only [Real.norm_of_nonneg hLog, Real.norm_of_nonneg hPower, one_mul] using h.1

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Icc_le_sum_Icc_add_sum_Ioc (F : Nat -> Real) (hF : forall n, 0 <= F n)
    (R Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) F <=
      Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F := by
  have hCover : forall n, (Finset.Icc 1 Q : Set Nat) n ->
      ((Union.union (Finset.Icc 1 R) (Finset.Ioc R Q) : Finset Nat) : Set Nat) n := by
    intro n hn
    have hAlternatives : Or ((Finset.Icc 1 R : Set Nat) n)
        ((Finset.Ioc R Q : Set Nat) n) := by
      by_cases hnR : n <= R
      case pos =>
        exact Or.inl (Finset.mem_Icc.mpr (And.intro (Finset.mem_Icc.mp hn).1 hnR))
      case neg =>
        exact Or.inr (Finset.mem_Ioc.mpr (And.intro (Nat.lt_of_not_ge hnR)
          (Finset.mem_Icc.mp hn).2))
    exact (Finset.mem_union (a := n) (s := Finset.Icc 1 R)
      (t := Finset.Ioc R Q)).mpr hAlternatives
  have hDisjoint : Disjoint (Finset.Icc 1 R) (Finset.Ioc R Q) :=
    Finset.disjoint_left.mpr (fun _ hn hnTail =>
      (Nat.not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hnTail).1)
  calc
    Finset.sum (Finset.Icc 1 Q) F <=
        Finset.sum (Union.union (Finset.Icc 1 R) (Finset.Ioc R Q)) F :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun n _ _ => hF n)
    _ = Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F :=
      Finset.sum_union hDisjoint

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem quadratic_div_boundary_le (a b c q r : Real)
    (ha : 0 <= a) (hr : 0 < r) (hrq : r <= q) :
    (a + b * q + c * q ^ 2) / q <= a / r + b + c * q := by
  have hq : 0 < q := hr.trans_le hrq
  have hqZero : Ne q 0 := by positivity
  have hIdentity : (a + b * q + c * q ^ 2) / q = a / q + b + c * q := by
    field_simp
  have hConstant : a / q <= a / r := div_le_div_of_nonneg_left ha hr hrq
  rw [hIdentity]
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem quadratic_div_reciprocal_kernel_le (a b c k : Real) (hc : 0 <= c) (hk : 0 < k) :
    (a + b * k + c * k ^ 2) / (k * (k + 1)) <=
      a / (k * (k + 1)) + b / (k + 1) + c := by
  have hkZero : Ne k 0 := by positivity
  have hkOne : Ne (k + 1) 0 := by positivity
  have hIdentity : (a + b * k + c * k ^ 2) / (k * (k + 1)) =
      a / (k * (k + 1)) + b / (k + 1) + c - c / (k + 1) := by
    field_simp
    ring
  have hRemainder : 0 <= c / (k + 1) := by positivity
  rw [hIdentity]
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem mul_sub_reciprocal_eq_div_mul (a x : Real)
    (hx : Ne x 0) (hxOne : Ne (x + 1) 0) :
    a * (1 / x - 1 / (x + 1)) = a / (x * (x + 1)) := by
  field_simp
  ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_reciprocal_product_Ico {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) * ((k : Real) + 1))) =
      1 / (R : Real) - 1 / (Q : Real) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    have hQ : 0 < Q := Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans hRQ)
    have hQReal : (0 : Real) < (Q : Real) := Nat.cast_pos.mpr hQ
    have hDiff : 1 / (Q : Real) - 1 / ((Q : Real) + 1) =
        1 / ((Q : Real) * ((Q : Real) + 1)) := by
      simpa only [one_mul] using mul_sub_reciprocal_eq_div_mul 1 (Q : Real)
        (by positivity) (by positivity)
    rw [Finset.sum_Ico_succ_top hRQ, ih, <- hDiff]
    simp only [Nat.cast_add, Nat.cast_one]
    ring


theorem sum_reciprocal_product_Ico_le {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) * ((k : Real) + 1))) <=
      1 / (R : Real) := by
  rw [sum_reciprocal_product_Ico hR hRQ]
  have hInv : (0 : Real) <= 1 / (Q : Real) := by positivity
  linarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_one_div_add_one_Ico_le {R Q : Nat} (hR : 1 <= R) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) <=
      1 + Real.log (Q : Real) := by
  have hSubset : forall k, (Finset.Ico R Q : Set Nat) k ->
      (Finset.Icc 1 Q : Set Nat) k := by
    intro k hk
    exact Finset.mem_Icc.mpr (And.intro (hR.trans (Finset.mem_Ico.mp hk).1)
      (Finset.mem_Ico.mp hk).2.le)
  calc
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) <=
        Finset.sum (Finset.Ico R Q) (fun k => 1 / (k : Real)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      have hkReal : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hkPos
      exact one_div_le_one_div_of_le hkReal (by linarith)
    _ <= Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k : Real)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun k _ _ => by positivity)
    _ <= 1 + Real.log (Q : Real) := sum_one_div_Icc_le_one_add_log Q

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_quadratic_div_reciprocal_kernel_le (a b c : Real)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) {R Q : Nat}
    (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) <=
      a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real) := by
  have hCard : ((Finset.Ico R Q).card : Real) <= (Q : Real) := by
    rw [Nat.card_Ico]
    exact Nat.cast_le.mpr (Nat.sub_le Q R)
  have hConstant := mul_le_mul_of_nonneg_left
    (sum_reciprocal_product_Ico_le hR hRQ) ha
  have hLinear := mul_le_mul_of_nonneg_left
    (sum_one_div_add_one_Ico_le (Q := Q) hR) hb
  have hQuadratic := mul_le_mul_of_nonneg_right hCard hc
  calc
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) <=
        Finset.sum (Finset.Ico R Q)
          (fun k => a / ((k : Real) * ((k : Real) + 1)) +
            b / ((k : Real) + 1) + c) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      exact quadratic_div_reciprocal_kernel_le a b c (k : Real) hc
        (Nat.cast_pos.mpr hkPos)
    _ = a * Finset.sum (Finset.Ico R Q)
          (fun k => 1 / ((k : Real) * ((k : Real) + 1))) +
        b * Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) +
        ((Finset.Ico R Q).card : Real) * c := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.mul_sum, mul_one_div]
    _ <= a * (1 / (R : Real)) + b * (1 + Real.log (Q : Real)) + (Q : Real) * c :=
      add_le_add (add_le_add hConstant hLinear) hQuadratic
    _ = a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real) := by
      rw [mul_one_div]
      ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_mul_eq_abel (F g : Nat -> Real) {R Q : Nat} (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n * g n) =
      Finset.sum (Finset.Icc 1 Q) F * g Q -
        Finset.sum (Finset.Icc 1 R) F * g R +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F * (g k - g (k + 1))) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [Finset.sum_Ioc_succ_top hRQ, Finset.sum_Ico_succ_top hRQ,
      Finset.sum_Icc_succ_top (Nat.succ_pos Q), ih]
    ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_div_eq_abel (F : Nat -> Real) {R Q : Nat}
    (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) =
      Finset.sum (Finset.Icc 1 Q) F / (Q : Real) -
        Finset.sum (Finset.Icc 1 R) F / (R : Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) := by
  have hAbel := sum_Ioc_mul_eq_abel F (fun n => 1 / (n : Real)) hRQ
  simp only [mul_one_div] at hAbel
  rw [hAbel]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (hR.trans (Finset.mem_Ico.mp hk).1)
  have hkReal : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hkPos
  simp only [Nat.cast_add, Nat.cast_one]
  exact mul_sub_reciprocal_eq_div_mul (Finset.sum (Finset.Icc 1 k) F) (k : Real)
    (by positivity) (by positivity)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_Ioc_div_le_of_quadratic_partial_sums (F : Nat -> Real) (a b c : Real)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hF : forall n, 0 <= F n)
    {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q)
    (hBound : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= a + b * (k : Real) + c * (k : Real) ^ 2) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
      2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) + 2 * c * (Q : Real) := by
  have hRReal : (0 : Real) < (R : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)
  have hRQReal : (R : Real) <= (Q : Real) := Nat.cast_le.mpr hRQ
  have hBoundary : Finset.sum (Finset.Icc 1 Q) F / (Q : Real) <=
      a / (R : Real) + b + c * (Q : Real) :=
    (div_le_div_of_nonneg_right (hBound Q (hR.trans hRQ) (Nat.le_refl Q))
      (Nat.cast_nonneg Q)).trans
      (quadratic_div_boundary_le a b c (Q : Real) (R : Real) ha hRReal hRQReal)
  have hKernel :
      Finset.sum (Finset.Ico R Q)
        (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) <=
      Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) := by
    apply Finset.sum_le_sum
    intro k hk
    exact div_le_div_of_nonneg_right
      (hBound k (hR.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le)
      (by positivity)
  have hKernelBound := hKernel.trans
    (sum_quadratic_div_reciprocal_kernel_le a b c ha hb hc hR hRQ)
  have hDiscard : 0 <= Finset.sum (Finset.Icc 1 R) F / (R : Real) :=
    div_nonneg (Finset.sum_nonneg (fun n _ => hF n)) (Nat.cast_nonneg R)
  rw [sum_Ioc_div_eq_abel F hR hRQ]
  calc
    Finset.sum (Finset.Icc 1 Q) F / (Q : Real) -
        Finset.sum (Finset.Icc 1 R) F / (R : Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) <=
        (a / (R : Real) + b + c * (Q : Real)) +
          (a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real)) := by
      linarith
    _ = 2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real) := by ring


theorem sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    (F : Nat -> Real) (L a b c : Real) (hL : 0 <= L)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hF : forall n, 0 <= F n)
    {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q)
    (hBound : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= L * (a + b * (k : Real) + c * (k : Real) ^ 2)) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
      L * (2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real)) := by
  have hScaled : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <=
        L * a + (L * b) * (k : Real) + (L * c) * (k : Real) ^ 2 := by
    intro k hk hkQ
    calc
      Finset.sum (Finset.Icc 1 k) F <=
          L * (a + b * (k : Real) + c * (k : Real) ^ 2) := hBound k hk hkQ
      _ = L * a + (L * b) * (k : Real) + (L * c) * (k : Real) ^ 2 := by ring
  calc
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
        2 * (L * a) / (R : Real) + (L * b) * (2 + Real.log (Q : Real)) +
          2 * (L * c) * (Q : Real) :=
      sum_Ioc_div_le_of_quadratic_partial_sums F (L * a) (L * b) (L * c)
        (by positivity) (by positivity) (by positivity) hF hR hRQ hScaled
    _ = L * (2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real)) := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem log_mul_nat_nonneg {X : Real} {m : Nat} (hX : 1 <= X) (hm : 1 <= m) :
    0 <= Real.log (X * (m : Real)) := by
  apply Real.log_nonneg
  have hRaw : (((1 : Nat) : Real) <= (m : Real)) := Nat.cast_le.mpr hm
  have hM : (1 : Real) <= (m : Real) := by simpa only [Nat.cast_one] using hRaw
  calc
    (1 : Real) = 1 * 1 := by ring
    _ <= X * (m : Real) := by gcongr


theorem log_mul_nat_pow_le {X : Real} {m n : Nat}
    (hX : 1 <= X) (hm : 1 <= m) (hmn : m <= n) (p : Nat) :
    Real.log (X * (m : Real)) ^ p <= Real.log (X * (n : Real)) ^ p := by
  have hXPos : 0 < X := by linarith
  have hMPos : (0 : Real) < (m : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hProductPos : 0 < X * (m : Real) := by positivity
  have hProduct : X * (m : Real) <= X * (n : Real) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hXPos.le
  have hLog := Real.log_le_log hProductPos hProduct
  have hNonneg := log_mul_nat_nonneg hX hm
  gcongr

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem conductor_log_range {X : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hQ : 1 <= Q) (hQX : (Q : Real) <= X) :
    And (4 <= Real.log X)
      (And (0 <= Real.log (Q : Real))
        (And (Real.log (Q : Real) <= Real.log X)
          (And (0 <= Real.log (X * (Q : Real)))
            (Real.log (X * (Q : Real)) <= 2 * Real.log X)))) := by
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hQPos : (0 : Real) < (Q : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ)
  have hQNonneg : 0 <= Real.log (Q : Real) := Real.log_natCast_nonneg Q
  have hQLe : Real.log (Q : Real) <= Real.log X := Real.log_le_log hQPos hQX
  have hProduct : Real.log (X * (Q : Real)) = Real.log X + Real.log (Q : Real) :=
    Real.log_mul (ne_of_gt hXPos) (ne_of_gt hQPos)
  have hProductNonneg : 0 <= Real.log (X * (Q : Real)) := by rw [hProduct]; linarith
  have hProductLe : Real.log (X * (Q : Real)) <= 2 * Real.log X := by rw [hProduct]; linarith
  exact And.intro hLogFour (And.intro hQNonneg
    (And.intro hQLe (And.intro hProductNonneg hProductLe)))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem conductor_log_envelopes {X : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hQ : 1 <= Q) (hQX : (Q : Real) <= X) :
    And (Real.log (X * (Q : Real)) ^ 3 <= 8 * (Real.log X) ^ 3)
      (And ((1 + Real.log (Q : Real)) ^ 2 <= 4 * (Real.log X) ^ 2)
        (2 + Real.log (Q : Real) <= 3 * Real.log X)) := by
  have hRange := conductor_log_range hX hQ hQX
  have hLogFour := hRange.1
  have hQNonneg := hRange.2.1
  have hQLe := hRange.2.2.1
  have hProductNonneg := hRange.2.2.2.1
  have hProductLe := hRange.2.2.2.2
  have hCube : Real.log (X * (Q : Real)) ^ 3 <= 8 * (Real.log X) ^ 3 := by
    calc
      Real.log (X * (Q : Real)) ^ 3 <= (2 * Real.log X) ^ 3 := by gcongr
      _ = 8 * (Real.log X) ^ 3 := by ring
  have hSquareRange : 1 + Real.log (Q : Real) <= 2 * Real.log X := by linarith
  have hSquareNonneg : 0 <= 1 + Real.log (Q : Real) := by linarith
  have hSquare : (1 + Real.log (Q : Real)) ^ 2 <= 4 * (Real.log X) ^ 2 := by
    calc
      (1 + Real.log (Q : Real)) ^ 2 <= (2 * Real.log X) ^ 2 := by gcongr
      _ = 4 * (Real.log X) ^ 2 := by ring
  exact And.intro hCube (And.intro hSquare (by linarith))

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem two_mul_div_le_of_half_le {T r X : Real}
    (hT : 0 < T) (hCut : T / 2 <= r) (hX : 0 <= X) :
    2 * X / r <= 4 * X / T := by
  calc
    2 * X / r <= 2 * X / (T / 2) :=
      div_le_div_of_nonneg_left (a := 2 * X) (b := r) (c := T / 2)
        (by positivity) (by positivity) hCut
    _ = 4 * X / T := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.RealAnalysis


theorem rpow_mul_div_le_div {L X u v w : Real}
    (hL : 1 <= L) (hX : 0 <= X) (hDegree : u + w <= v) :
    L ^ u * (X / L ^ v) <= X / L ^ w := by
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hVPos : 0 < L ^ v := Real.rpow_pos_of_pos hLPos v
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hVNe : Ne (L ^ v) 0 := ne_of_gt hVPos
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hProduct : (L ^ u * (X / L ^ v)) * L ^ w <= X := by
    calc
      (L ^ u * (X / L ^ v)) * L ^ w = X * L ^ (u + w) / L ^ v := by
        rw [Real.rpow_add hLPos u w]
        ring
      _ <= X * L ^ v / L ^ v :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hDegree) hX)
          hVPos.le
      _ = X := by field_simp
  calc
    L ^ u * (X / L ^ v) = (L ^ u * (X / L ^ v)) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le


theorem pow_mul_div_le_div {L X v w : Real} (n : Nat)
    (hL : 1 <= L) (hX : 0 <= X) (hDegree : (n : Real) + w <= v) :
    L ^ n * (X / L ^ v) <= X / L ^ w := by
  simpa only [Real.rpow_natCast] using
    (rpow_mul_div_le_div (L := L) (X := X) (u := (n : Real)) (v := v) (w := w)
      hL hX hDegree)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_inverse_term {X A C : Real} {R Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X)
    (hR : (Real.log X) ^ (A + 8) / 2 <= (R : Real)) :
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X / (R : Real)) <=
      32 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hLogPos : 0 < Real.log X := by linarith
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hInverse := RealAnalysis.two_mul_div_le_of_half_le
    (T := (Real.log X) ^ (A + 8)) (r := (R : Real)) (X := X)
    (Real.rpow_pos_of_pos hLogPos (A + 8)) hR hXPos.le
  have hDenominator := RealAnalysis.pow_mul_div_le_div
    (L := Real.log X) (X := X) (v := A + 8) (w := A + 2) 3
    hLogOne hXPos.le (show (3 : Real) + (A + 2) <= A + 8 by linarith)
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X / (R : Real)) <=
        (C * (8 * (Real.log X) ^ 3)) * (4 * X / (Real.log X) ^ (A + 8)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hInverse
        (by positivity) (by positivity)
    _ = 32 * C * ((Real.log X) ^ 3 * (X / (Real.log X) ^ (A + 8))) := by ring
    _ <= 32 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hDenominator (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis


theorem rpow_mul_rpow_le_div_of_saving {X L b t delta w p : Real}
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + p <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  have hXPos : 0 < X := zero_lt_one.trans_le hX
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hLogDegree : L ^ (w + p) <= X ^ delta :=
    (Real.rpow_le_rpow_of_exponent_le hL hDegree).trans hLog
  have hProduct : (X ^ t * L ^ p) * L ^ w <= X := by
    calc
      (X ^ t * L ^ p) * L ^ w = X ^ t * L ^ (w + p) := by
        rw [Real.rpow_add hLPos w p]
        ring
      _ <= X ^ t * X ^ delta :=
        mul_le_mul_of_nonneg_left hLogDegree (Real.rpow_nonneg hXPos.le t)
      _ = X ^ (t + delta) := (Real.rpow_add hXPos t delta).symm
      _ <= X ^ (1 : Real) := Real.rpow_le_rpow_of_exponent_le hX hGap
      _ = X := Real.rpow_one X
  calc
    X ^ t * L ^ p = (X ^ t * L ^ p) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le


theorem rpow_mul_pow_le_div_of_saving {X L b t delta w : Real} (p : Nat)
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + (p : Real) <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  simpa only [Real.rpow_natCast] using
    (rpow_mul_rpow_le_div_of_saving (X := X) (L := L) (b := b) (t := t)
      (delta := delta) (w := w) (p := (p : Real)) hX hL hLog hDegree hGap)

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_mixed_term {X A C delta : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X)
    (hSaving : (Real.log X) ^ (A + 8) <= X ^ delta) (hDelta : delta <= 1 / 6) :
    (C * Real.log (X * (Q : Real)) ^ 3) *
        (X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real))) <=
      24 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hQLogNonneg : 0 <= Real.log (Q : Real) := hRange.2.1
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hPower := RealAnalysis.rpow_mul_pow_le_div_of_saving
    (X := X) (L := Real.log X) (b := A + 8) (t := (5 / 6 : Real))
    (delta := delta) (w := A + 2) 4 hXOne hLogOne hSaving
    (show (A + 2) + (4 : Real) <= A + 8 by linarith) (by linarith)
  have hLinear : X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real)) <=
      X ^ (5 / 6 : Real) * (3 * Real.log X) :=
    mul_le_mul_of_nonneg_left hEnvelope.2.2 (Real.rpow_nonneg hXPos.le (5 / 6))
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) *
        (X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real))) <=
      (C * (8 * (Real.log X) ^ 3)) * (X ^ (5 / 6 : Real) * (3 * Real.log X)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hLinear
        (by positivity) (by positivity)
    _ = 24 * C * (X ^ (5 / 6 : Real) * (Real.log X) ^ 4) := by ring
    _ <= 24 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hPower (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem normalized_root_term {X A C theta delta : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X) (hPowerQ : (Q : Real) <= X ^ theta)
    (hSaving : (Real.log X) ^ (A + 8) <= X ^ delta)
    (hGap : theta + delta <= 1 / 2) :
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X ^ (1 / 2 : Real) * (Q : Real)) <=
      16 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hPower := RealAnalysis.rpow_mul_pow_le_div_of_saving
    (X := X) (L := Real.log X) (b := A + 8) (t := (1 / 2 : Real) + theta)
    (delta := delta) (w := A + 2) 3 hXOne hLogOne hSaving
    (show (A + 2) + (3 : Real) <= A + 8 by linarith) (by linarith)
  have hRoot : 2 * X ^ (1 / 2 : Real) * (Q : Real) <=
      2 * X ^ (1 / 2 : Real) * X ^ theta :=
    mul_le_mul_of_nonneg_left hPowerQ (by positivity)
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X ^ (1 / 2 : Real) * (Q : Real)) <=
        (C * (8 * (Real.log X) ^ 3)) * (2 * X ^ (1 / 2 : Real) * X ^ theta) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hRoot
        (by positivity) (by positivity)
    _ = 16 * C * (X ^ ((1 / 2 : Real) + theta) * (Real.log X) ^ 3) := by
      rw [Real.rpow_add hXPos (1 / 2) theta]
      ring
    _ <= 16 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hPower (by positivity)

end BombieriVinogradov.WeightedBombieriVinogradov
end

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
open Finset Real Filter ArithmeticFunction
open scoped Classical

/-- Maximal Siegel-Walfisz estimate for individual nonprincipal primitive characters. -/
def H1 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0:ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (Real.log x)^B →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
      ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖ ≤ C*x/(Real.log x)^A

/-- Vaughan's cumulative mean-value estimate, before reciprocal Abel summation. -/
def H2 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0:ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Icc 1 k, (d:ℝ) * P x d ≤ (C * Real.log ((x:ℝ)*k)^3) *
      (x + (x:ℝ)^(5/6:ℝ)*k + (x:ℝ)^(1/2:ℝ)*(k:ℝ)^2)

lemma finite_initial_bound (F : ℕ → ℝ) (B C : ℝ) (hC : 0 < C)
    (h : ∀ᶠ x : ℕ in atTop, F x ≤ C*x/(Real.log x)^B) :
    ∃ D > (0:ℝ), ∀ x : ℕ, 2 < x → F x ≤ D*x/(Real.log x)^B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let T := ∑ i ∈ range N, |F i * (Real.log i)^B / i|
  have t0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C+T,by linarith,?_⟩
  intro x hx
  have xp : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
  have L : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1<x))
  have lb := Real.rpow_pos_of_pos L B
  by_cases hnx : N ≤ x
  · exact (hN x hnx).trans (by gcongr; linarith)
  have hk : F x * (Real.log x)^B / x ≤ T := (le_abs_self _).trans
    (single_le_sum (fun (i : ℕ) _ => abs_nonneg (F i * (Real.log i)^B / i))
      (mem_range.mpr (by omega : x < N)))
  apply (le_div_iff₀ lb).mpr
  exact (div_le_iff₀ xp).mp (by linarith : F x * (Real.log x)^B / x ≤ C+T)

theorem main : H1 → H2 → OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1.H2 := by
  intro small large θ ht B hB
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  obtain ⟨V,hV,vaughan⟩ := large
  obtain ⟨δ,hδ,hcap,hgap⟩ := BombieriVinogradov.RealAnalysis.exists_bounded_half_power_gap ht
  let A := B-2
  let E := A+8
  have epos : 0<E := by dsimp [E,A]; linarith
  have aB : A+2=B := by dsimp [A]; ring
  obtain ⟨S,hS,hs⟩ := small (B+E) E (by linarith) epos
  apply finite_initial_bound (fun x => ∑ d ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, P x d) B (S+72*V) (by positivity)
  have natlim := (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hs, natlim.eventually (eventually_ge_atTop (Real.exp 4)),
    natlim.eventually (BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow E hδ)] with x hs hx hsav
  let X := (x:ℝ)
  have hx4 : Real.exp 4 ≤ X := hx
  have xp : 0<X := (Real.exp_pos _).trans_le hx4
  have L4 : 4 ≤ Real.log X := (Real.le_log_iff_exp_le xp).2 hx4
  have lp : 0 < Real.log X := by linarith
  have x2 : 2 ≤ x := by
    have hh := Real.add_one_le_exp (4:ℝ)
    have : (2:ℝ) ≤ X := by linarith
    change (2:ℝ) ≤ (x:ℝ) at this
    exact_mod_cast this
  have x1 : 1 ≤ X := by change (1:ℝ) ≤ (x:ℝ); exact_mod_cast (by omega : 1≤x)
  let R := ⌊(Real.log X)^E⌋₊
  let Q := ⌊X^θ⌋₊
  have cut := BombieriVinogradov.RealAnalysis.polylog_floor_cutoff_bounds (B := E) hx4
    (by dsimp [E,A]; linarith)
  have hR : 1 ≤ R := cut.1
  have hP (d : ℕ) : 0 ≤ P x d := by
    dsimp [P]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro χ _
    exact (norm_nonneg _).trans (Finset.le_sup' (fun y => ‖∑ n ∈ Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖) (by simp : 0 ∈ range (x+1)))
  have sBound : ∑ d ∈ Icc 1 R, P x d ≤ S*X/(Real.log X)^B := by
    let K := S*X/(Real.log X)^(B+E)
    have kn : 0 ≤ K := by dsimp [K]; positivity
    have each (d : ℕ) (hd : d ∈ Icc 1 R) : P x d ≤ K := by
      have h1 := (mem_Icc.mp hd).1
      have dr : (d:ℝ) ≤ (Real.log X)^E := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans cut.2.1
      have tot : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<d)
      dsimp only [P]
      apply (div_le_iff₀ tot).2
      let T := (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1
      have cc : T.card ≤ d.totient := by
        have bound := card_le_univ T
        haveI : NeZero d := ⟨by omega⟩
        simpa only [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using bound
      calc
        _ ≤ ∑ χ ∈ T, K := by
          dsimp only [T]
          apply sum_le_sum
          intro χ hc
          apply Finset.sup'_le
          intro y hy
          exact hs d h1 dr χ (mem_filter.mp (mem_erase.mp hc).2).2 (mem_erase.mp hc).1 y
            (by have := mem_range.mp hy; omega)
        _ = (T.card:ℝ)*K := by simp
        _ ≤ _ := by rw [mul_comm K]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast cc) kn
    calc
      _ ≤ ∑ _d ∈ Icc 1 R, K := sum_le_sum each
      _ = (R:ℝ)*K := by simp
      _ ≤ (Real.log X)^E*K := mul_le_mul_of_nonneg_right cut.2.1 kn
      _ = _ := by dsimp [K]; rw [Real.rpow_add lp B E]; field_simp <;> ring
  by_cases hrq : R ≤ Q
  · have hQ : 1 ≤ Q := hR.trans hrq
    have powQ : (Q:ℝ) ≤ X^θ := Nat.floor_le (Real.rpow_nonneg xp.le _)
    have qx : (Q:ℝ) ≤ X := powQ.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le x1 (by linarith : θ ≤ 1))
    have scale := BombieriVinogradov.RealAnalysis.log_mul_nat_nonneg x1 hQ
    have tail := BombieriVinogradov.RealAnalysis.sum_Ioc_div_le_of_scaled_quadratic_partial_sums
      (fun d => (d:ℝ)*P x d) (V*Real.log (X*Q)^3) X (X^(5/6:ℝ)) (X^(1/2:ℝ))
      (by positivity) xp.le (by positivity) (by positivity) (fun d => mul_nonneg (Nat.cast_nonneg _) (hP d)) hR hrq
      (fun k hk hq => (vaughan x k x2 hk).trans (by
        have logle := BombieriVinogradov.RealAnalysis.log_mul_nat_pow_le x1 hk hq 3
        change (V*Real.log (X*k)^3)*_ ≤ (V*Real.log (X*Q)^3)*_
        gcongr))
    have cutid : ∑ d ∈ Ioc R Q, P x d = ∑ d ∈ Ioc R Q, (d:ℝ)*P x d/d := by
      apply sum_congr rfl
      intro d hd
      have pos : (0:ℝ)<d := by exact_mod_cast (by have := (mem_Ioc.mp hd).1; omega : 0<d)
      field_simp
    have iB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_inverse_term (A:=A) hx4 hV.le hQ qx cut.2.2
    have mB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_mixed_term (A:=A) hx4 hV.le hQ qx hsav hcap
    have rB := BombieriVinogradov.WeightedBombieriVinogradov.normalized_root_term (A:=A) hx4 hV.le hQ qx powQ hsav hgap
    rw [aB] at iB mB rB
    have split := BombieriVinogradov.RealAnalysis.sum_Icc_le_sum_Icc_add_sum_Ioc (P x) hP R Q
    rw [cutid] at split
    change ∑ d ∈ Icc 1 Q, P x d ≤ (S+72*V)*X/(Real.log X)^B
    refine (split.trans (add_le_add sBound tail)).trans ?_
    change V*Real.log (X*Q)^3*(2*X/(R:ℝ)) ≤ _ at iB
    ring_nf at iB mB rB ⊢
    linarith only [iB,mB,rB]
  · have sub : Icc 1 Q ⊆ Icc 1 R := Icc_subset_Icc_right (by omega)
    refine (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => hP d)).trans (sBound.trans ?_)
    gcongr; linarith

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1


/- Siegel-Walfisz theorem; adapted from Whidden, PrimeNumberTheoremAnd, Robin1984, and openai/math (Apache-2.0). -/

noncomputable section
abbrev Ā := DirichletCharacter ℂ
abbrev ā := ArithmeticFunction.vonMangoldt
abbrev Ă := Real.log
abbrev ă := @mul_le_mul_of_nonneg_left
abbrev Ą := @mul_le_mul_of_nonneg_right
abbrev ą {N M : ℕ} := @DirichletCharacter.mul ℂ _ N M
abbrev Ć (n : ℕ) := NeZero n
abbrev ć := @toArithmeticFunction ℂ _
abbrev Ĉ (n : ℕ) := ArithmeticFunction.vonMangoldt_nonneg (n := n)
abbrev ĉ {N : ℕ} [NeZero N] {χ : Ā N} (h : χ ≠ 1) := DirichletCharacter.differentiable_LFunction h
abbrev Ċ {N : ℕ} [NeZero N] (χ : Ā N) {s : ℂ} (h : 1 < s.re) := DirichletCharacter.LFunction_eq_LSeries χ h
abbrev ċ {x : ℝ} (h : 0 < x) (y : ℝ) := Real.rpow_pos_of_pos h y
abbrev Č {x y z : ℝ} (h1 : 1 ≤ x) (h2 : y ≤ z) := Real.rpow_le_rpow_of_exponent_le h1 h2
abbrev č {x y z : ℝ} (h1 : 0 < x) (h2 : x ≤ y) (h3 : z ≤ 0) := Real.rpow_le_rpow_of_nonpos h1 h2 h3
abbrev Ď {x : ℝ} (h : 0 ≤ x) (y : ℝ) := Real.rpow_nonneg h y
abbrev ď {x : ℝ} (h : 0 < x) (y z : ℝ) := Real.rpow_add h y z
abbrev Đ {x : ℝ} (h : 1 ≤ x) := Real.log_nonneg h
abbrev đ {x y : ℝ} (h1 : 0 < x) (h2 : x ≤ y) := Real.log_le_log h1 h2
abbrev Ē (x : ℝ) := Real.norm_eq_abs x
abbrev ē {E : Type*} [SeminormedRing E] [NormMulClass E] (a b : E) := norm_mul a b
abbrev Ĕ {E : Type*} [SeminormedAddCommGroup E] (a : E) := norm_nonneg a
abbrev ĕ {α : Type*} [MulZeroClass α] [PartialOrder α] [PosMulMono α] {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) := mul_nonneg ha hb
abbrev Ė (n : ℕ) [NeZero n] := NeZero.pos n
abbrev ė {G : Type*} [DivisionMonoid G] (a b : G) := div_eq_mul_inv a b
abbrev Ę {a : ℝ} (h : 0 ≤ a) := abs_of_nonneg h
abbrev ę := Finset.range
abbrev Ě := @Finset.Icc ℕ _
abbrev ě {x : ℝ} (hx : 0 < x) (y : ℂ) := Complex.norm_cpow_eq_rpow_re_of_pos hx y
abbrev Ĝ {α : Type*} {f : Filter α} {p : α → Prop} (h : ∀ x, p x) := Filter.Eventually.of_forall (f := f) h
abbrev Ğ (n : ℕ) := Complex.ofReal_natCast n
abbrev ğ : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
abbrev Ġ {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) := mul_le_mul h1 h2 hc hb
abbrev Ĥ {a : ℝ} (h : a ≠ 0) : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
abbrev ĥ {f g : ArithmeticFunction ℂ} {s : ℂ} (hf : LSeriesSummable (f ·) s) (hg : LSeriesSummable (g ·) s) := ArithmeticFunction.LSeriesSummable_mul hf hg
abbrev Ħ {N M : ℕ} (h : N ∣ M) := DirichletCharacter.changeLevel (R := ℂ) h
abbrev Ĩ := ArithmeticFunction
abbrev ĩ {E : Type*} [SeminormedAddCommGroup E] (a b : E) := norm_add_le a b
abbrev Ī {E : Type*} [SeminormedAddCommGroup E] (a b : E) := norm_sub_le a b
abbrev ī {E : Type*} [NormedDivisionRing E] (a b : E) := norm_div a b
abbrev Ĭ (r : ℝ) := Complex.norm_real r
abbrev ĭ {a : ℝ} (h : 1 ≤ a) : 0 < a := zero_lt_one.trans_le h
abbrev Į {a : ℝ} (h : 1 ≤ a) : 0 ≤ a := zero_le_one.trans h
abbrev į {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_left h1 h2
abbrev İ {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_right h1 h2
abbrev ı {a b : ℝ} (h1 : 0 < a) (h2 : a ≤ b) := one_div_le_one_div_of_le h1 h2
abbrev Ĳ {a b c : ℝ} (h1 : a < b) (h2 : b ≤ c) := lt_of_lt_of_le h1 h2
abbrev ĳ (a : ℝ) := Filter.eventually_ge_atTop a
abbrev ĵ {N : ℕ} (χ : Ā N) (a : ℤ) := DirichletCharacter.apply_eq_zero_iff χ a
abbrev Ķ {a b c : ℝ} (h1 : a ≤ b) (h2 : 0 ≤ c) := div_le_div_of_nonneg_right h1 h2
abbrev ķ {a b c : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : 0 ≤ c) := Real.rpow_le_rpow h1 h2 h3
abbrev ĸ {a : ℝ} (h : 0 < a) := abs_of_pos h
abbrev Ĺ {a : ℝ} (h : 1 < a) := Real.log_pos h
abbrev ĺ {a b : ℝ} (h1 : a ≠ 0) (h2 : b ≠ 0) := Real.log_mul h1 h2
abbrev Ļ := @Finset.sum_le_sum


section
open Complex Filter LSeries Metric Set Topology
namespace H
variable (t : ℝ)
lemma ń0 {s : ℂ} (ϊ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : 1/4 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at ϊ
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma ł9 {s : ℂ} (ϊ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at ϊ
  have h := norm_sub_norm_le s (2+I*t)
  have h' := ĩ (2:ℂ) (I*t)
  simp at h'
  linarith
def ņ {N : ℕ} [Ć N]
    (χ : Ā N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)

lemma ï {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    ņ χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [ņ]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one ϊ, zero_mul, sub_zero]
lemma þ {N : ℕ} [Ć N]
    (χ : Ā N) (ϋ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (ņ χ k) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  have ώ : N ≠ 1 := by
    intro h
    subst N
    exact ϋ (Subsingleton.elim _ _)
  rw [show ņ χ k = λ s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact ï χ ϋ k s]
  intro s ϐ
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j ϑ
  by_cases ϊ : j = 0
  · subst j
    rw [χ.map_zero' ώ]
    simp
  · have ύ : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have Ϗ : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr ϊ
        omega)
    have ό : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl ύ)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl ό))).const_mul (χ j)
lemma ļ3 {s : ℂ} {x y : ℝ} (ϑ : 1 ≤ x) (Ϗ : x ≤ y)
    (ń0 : (1 / 4 : ℝ) ≤ s.re) (ϓ : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have ϒ : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at ń0
  have ύ (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (λ u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (Ĳ zero_lt_one (ϑ.trans ht.1)))
      ϒ).hasDerivWithinAt
  have ώ (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-5 / 4 : ℝ) := by
    have ό : 0 < u := Ĳ zero_lt_one (ϑ.trans ht.1)
    have ϋ : u ^ (-s.re - 1) ≤ u ^ (-5 / 4 : ℝ) := by
      apply Č
      · exact ϑ.trans ht.1
      · linarith
    have ϊ : u ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact č (Ĳ zero_lt_one ϑ) ht.1 (by norm_num)
    rw [ē, norm_neg, ě ό]
    exact Ġ ϓ (ϋ.trans ϊ) (Ď ό.le _) (by positivity)
  have ϐ := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    ύ ώ (left_mem_Icc.mpr Ϗ) (right_mem_Icc.mpr Ϗ)
  rw [norm_sub_rev, Ē, Ę (sub_nonneg.mpr Ϗ)] at ϐ
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-5 / 4 : ℝ)) * (y - x) := ϐ
    _ = (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring
def ś (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

lemma ż {N : ℕ} [Ć N]
    (χ : Ā N) (ϗ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (Ϙ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) :
    ‖ņ χ k s‖ ≤ ś t N k := by
  have ϙ : N ≠ 1 := by
    intro h
    subst N
    exact ϗ (Subsingleton.elim _ _)
  rw [ï χ ϗ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Ļ
      intro j Ϝ
      by_cases ϕ : j = 0
      · subst j
        rw [χ.map_zero' ϙ]
        simp only [zero_mul, norm_zero]
        positivity
      · have Ϛ : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr ϕ
        have ϋ : 1 ≤ k * N + j.val := by omega
        have ϊ : k * N + j.val ≤ (k + 1) * N := by
          have ϒ := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have ό : (k + 1) * N - (k * N + j.val) ≤ N := by
          have ϒ := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have ύ : k + 1 ≤ k * N + j.val := by
          have ϖ := Ė N
          have ϛ : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k ϖ
          omega
        have ώ : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast ϋ
        have ϓ : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast ϊ
        have ϑ : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub ϊ]
          exact_mod_cast ό
        have ϔ : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast ύ
        have ϐ : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact č (by positivity) ϔ (by norm_num)
        have Ϗ := ļ3 t ώ ϓ
          (le_of_lt (ń0 t Ϙ))
          (ł9 t Ϙ)
        rw [ē]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            ă Ϗ (Ĕ _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact Ą
              (ă ϑ (by positivity)) (Ď (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact ă ϐ (by positivity)
    _ = ś t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [ś]
      ring
def ō {N : ℕ} [Ć N]
    (χ : Ā N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, ņ χ k s

lemma Ŭ (N : ℕ) :
    Summable (ś t N) := by
  have ϋ : Summable (λ n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have ϊ := (summable_nat_add_iff 1).mpr ϋ
  change Summable (λ k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact ϊ.mul_left ((4+|t|) * (N : ℝ) ^ 2)
lemma ä {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) :
    DifferentiableOn ℂ (ō χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  change DifferentiableOn ℂ (λ s ↦ ∑' k : ℕ, ņ χ k s)
    (ball (2+I*t : ℂ) (7/4 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (Ŭ t N)
    (λ k ↦ þ t χ ϊ k)
    (by exact Metric.isOpen_ball)
    (λ k s hs ↦ ż t χ ϊ k hs)
lemma Ť {N : ℕ} [Ć N]
    (χ : Ā N) (ϕ : N ≠ 1) {s : ℂ} (ϓ : 1 < s.re) :
    χ.LFunction s = ō χ s ∧ Summable (λ k ↦ ņ χ k s) := by
  have ϊ : (λ n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' ϕ
  have ό : Summable (λ n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ ϊ s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ ϓ
  have ϋ (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have Ϗ : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [Ϗ]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have ύ (j : ZMod N) :
      Summable (λ k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have ϐ : Function.Injective (λ k : ℕ ↦ j.val + N * k) := by
      intro a b ϑ
      exact Nat.mul_left_cancel (Ė N) (Nat.add_left_cancel ϑ)
    have h := ό.comp_injective ϐ
    exact h.congr (ϋ j)
  have ώ := Summable.tsum_finsetSum (s := Finset.univ)
    (λ j _hj ↦ ύ j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := Ċ χ ϓ
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ ϊ]
      congr 1
      funext n
      rw [Complex.cpow_neg, ė]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses ό N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j ϔ
      exact tsum_congr (ϋ j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using ώ.symm
    _ = ō χ s := rfl

  · classical
    have ϒ (S : Finset (ZMod N)) : Summable (λ k : ℕ ↦ ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S ϔ ih => simpa [Finset.sum_insert ϔ] using (ύ j).add ih
    exact ϒ _
lemma Ç {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) {s : ℂ}
    (ό : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : χ.LFunction s = ō χ s := by
  have ώ : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (ĉ ϊ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have Ϗ : AnalyticOnNhd ℂ (ō χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (ä t χ ϊ).analyticOnNhd Metric.isOpen_ball
  have ϐ : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] ō χ := by
    have ύ : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [ύ] with z ϋ
    exact (Ť χ (by rintro rfl; exact ϊ (Subsingleton.elim _ _)) ϋ).1
  exact ώ.eqOn_of_preconnected_of_eventuallyEq Ϗ
    (convex_ball (2+I*t : ℂ) (7 / 4 : ℝ)).isPreconnected ϐ heq ό
lemma ô (N : ℕ) [Ć N] :
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) ≤ 2 * (harmonic N : ℝ) := by
  calc
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) = ∑ i : Fin N, ((i.val : ℝ)⁻¹) := by
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
      intro i
      change ((i.val : ℝ)⁻¹) = ((((ZMod.finEquiv N) i).val : ℝ)⁻¹)
      congr 2
      obtain _ | n := N
      · exact (NeZero.ne 0 rfl).elim
      · rfl
    _ ≤ ∑ i : Fin N, 2 * ((((i.val + 1 : ℕ) : ℝ))⁻¹) := by
      apply Ļ
      intro i Ϗ
      by_cases ύ : i.val = 0
      · simp [ύ]
      · have ϋ : (0 : ℝ) < i.val := by exact_mod_cast Nat.pos_of_ne_zero ύ
        have ϊ : (0 : ℝ) < i.val + 1 := by positivity
        rw [← one_div, ← ė]
        norm_num only [Nat.cast_add, Nat.cast_one]
        rw [div_le_div_iff₀ ϋ ϊ]
        norm_num
        have ό : i.val + 1 ≤ 2 * i.val := by omega
        exact_mod_cast ό
    _ = 2 * (harmonic N : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_fin_eq_sum_range, harmonic, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro x ώ
      simp [Finset.mem_range.mp ώ]
lemma ł3 {s : ℂ} {x U : ℝ} (ύ : 1 ≤ x) (ϋ : x ≤ U)
    (h : (1-s.re)*Ă U ≤ 1) : ‖(x:ℂ)^(-s)‖ ≤ Real.exp 1 / x := by
  have ϊ : 0 < x := by linarith
  rw [ě ϊ, neg_re, le_div_iff₀ ϊ]
  nth_rw 2 [← Real.rpow_one x]
  rw [← ď ϊ]
  rw [Real.rpow_def_of_pos ϊ, Real.exp_le_exp]
  by_cases ό : 0 ≤ 1-s.re
  · nlinarith [ă (đ ϊ ϋ) ό]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ό) (Đ ύ)]
lemma first {N : ℕ} [Ć N] (χ : Ā N) (ϊ : N ≠ 1)
    {s : ℂ} {U : ℝ} (ύ : (N:ℝ) ≤ U) (h : (1-s.re)*Ă U ≤ 1) :
    ‖ņ χ 0 s‖ ≤ Real.exp 1 * (2*(1+Ă N)) := by
  simp only [ņ, zero_mul, zero_add]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j : ZMod N, Real.exp 1 * (j.val : ℝ)⁻¹ := by
      apply Ļ; intro j _
      by_cases ό : j = 0
      · subst j; simp [χ.map_zero' ϊ]
      have ϋ : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero j).mpr ό)
      rw [ē]
      apply (į (Ĕ _) (χ.norm_le_one j)).trans
      simpa only [ofReal_natCast, ė] using ł3 (s:=s) (x:=(j.val:ℝ)) (by exact_mod_cast ϋ)
        ((show (j.val:ℝ) ≤ N by exact_mod_cast j.val_lt.le).trans ύ) h
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact (ô N).trans (by gcongr; exact harmonic_le_one_add_log N)
lemma ł4 {N : ℕ} [Ć N] (χ : Ā N)
    (k : ℕ) {s : ℂ} {U : ℝ} (ύ : ((k+2:ℕ):ℝ)*N ≤ U) (h : (1-s.re)*Ă U ≤ 1) :
    ‖ņ χ (k+1) s‖ ≤ Real.exp 1 / (k+1) := by
  have ϋ : 0 < ((k+1)*N) := Nat.mul_pos (by omega) (Ė N)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : ZMod N, Real.exp 1 / (((k+1)*N:ℕ):ℝ) := by
      apply Ļ; intro j _
      let n := (k+1)*N+j.val
      have ό : 1 ≤ n := by dsimp [n]; omega
      have ϊ : n ≤ (k+2)*N := by
        dsimp [n]
        have ώ := j.val_lt
        nlinarith
      rw [ē]; apply (į (Ĕ _) (χ.norm_le_one j)).trans
      change ‖(n:ℂ)^(-s)‖ ≤ _
      rw [← Ğ n]
      apply (ł3 (s:=s) (x:=(n:ℝ)) (by exact_mod_cast ό) ((show (n:ℝ) ≤ ((k+2:ℕ):ℝ)*N by exact_mod_cast ϊ).trans ύ) h).trans
      gcongr; first | exact_mod_cast ϋ | exact_mod_cast Nat.le_add_right ((k+1)*N) j.val
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [NeZero.ne N]
def Ľ9 : ℝ := ∑' i : ℕ, ((i+1:ℕ):ℝ)^(-9/8:ℝ)
lemma Ł3 : Summable (λ i : ℕ ↦ ((i+1:ℕ):ℝ)^(-9/8:ℝ)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))

lemma Ł4 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    {s : ℂ} (ό : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (K : ℕ) {U : ℝ} (Ϗ : ((K+2:ℕ):ℝ)*N ≤ U)
    (h : (1-s.re)*Ă U ≤ 1) (ϕ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K) :
    ‖χ.LFunction s‖ ≤ Real.exp 1 * (2*(1+Ă N) + (1+Ă K)) + Ľ9 := by
  let f := λ i ↦ ‖ņ χ i s‖
  have ύ : Summable f := (Ŭ t N).of_nonneg_of_le
    (λ _ ↦ Ĕ _) (λ i ↦ ż t χ ϋ i ό)
  rw [Ç t χ ϋ ό, ō]
  apply (norm_tsum_le_tsum_norm ύ).trans
  change ∑' i, f i ≤ _
  rw [← ύ.sum_add_tsum_nat_add (K+1), Finset.sum_range_succ' f K]
  have ϊ := first χ (by rintro rfl; exact ϋ (Subsingleton.elim _ _)) (show (N:ℝ) ≤ U by apply le_trans _ Ϗ; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N, ĕ (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) N)]) h
  have ϐ : ∑ i ∈ ę K, f (i+1) ≤ Real.exp 1 * (1+Ă K) := by
    calc
      _ ≤ ∑ i ∈ ę K, Real.exp 1 * (((i+1:ℕ):ℝ)⁻¹) := by
        apply Ļ; intro i ϓ
        simpa only [ė, Nat.cast_add, Nat.cast_one] using ł4 χ i (s:=s) (U:=U) (by apply le_trans _ Ϗ; gcongr; exact (Finset.mem_range.mp ϓ).le) h
      _ = Real.exp 1 * (harmonic K : ℝ) := by simp [harmonic, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log K
  have ώ : (∑' i : ℕ, f (i+(K+1))) ≤ Ľ9 := by
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff _).mpr ύ) Ł3
    intro i
    let y : ℝ := ((i+(K+1)+1:ℕ):ℝ)
    have ϑ : 0 < y := by dsimp [y]; positivity
    have ϒ : (K:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : K ≤ i+(K+1)+1)
    have ϖ : (4+|t|)*(N:ℝ)^2 ≤ y^(1/8:ℝ) := by
      have ϔ := ķ (show 0 ≤ ((4+|t|)*(N:ℝ)^2)^8 by positivity) (ϕ.trans ϒ) (by norm_num : 0 ≤ (1/8:ℝ))
      rwa [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity), show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num, Real.rpow_one] at ϔ
    apply (ż t χ ϋ _ ό).trans
    change (4+|t|)*(N:ℝ)^2*y^(-5/4:ℝ) ≤ _
    calc
      _ ≤ y^(1/8:ℝ)*y^(-5/4:ℝ) := by gcongr
      _ = y^(-9/8:ℝ) := by rw [← ď ϑ]; norm_num
      _ ≤ _ := č (by positivity) (by dsimp [y]; exact_mod_cast (by omega : i+1 ≤ i+(K+1)+1)) (by norm_num)
  change f 0 ≤ _ at ϊ
  linarith
def Q (N : ℕ) (t : ℝ) := 2+(N:ℝ)*(2+|t|)
def C := 30*Real.exp 1 + |Ľ9|
lemma Ł2 {N : ℕ} [Ć N] : 4+|t| ≤ Q N t := by
  have ϊ : (1:ℝ) ≤ N := by exact_mod_cast Ė N
  unfold Q; nlinarith [Ą ϊ (show 0 ≤ 2+|t| by positivity)]
lemma ŀ0 {N : ℕ} [Ć N] : 1 ≤ Ă (Q N t) := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith [Ł2 (N:=N) t, abs_nonneg t])]
  linarith [Real.exp_one_lt_d9, Ł2 (N:=N) t, abs_nonneg t]

lemma ŀ1 {N : ℕ} [Ć N] (χ : Ā N) (ϓ : χ ≠ 1)
    {s : ℂ} (ϐ : dist s (1+I*t) ≤ 1/(26*Ă (Q N t))) :
    ‖χ.LFunction s‖ ≤ C*Ă (Q N t) := by
  let A := Q N t
  have Ϙ : 4 ≤ A := by linarith [Ł2 (N:=N) t, abs_nonneg t]
  have ό : 1 ≤ Ă A := ŀ0 t
  have ϕ : (N:ℝ) ≤ A := by dsimp [A,Q]; nlinarith [ĕ (Nat.cast_nonneg (α:=ℝ) N) (abs_nonneg t)]
  let K := ⌈A^24⌉₊
  have ϑ : A^24 ≤ (K:ℝ) := Nat.le_ceil _
  have hk' : (K:ℝ) < A^24 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ϗ : (K:ℝ)+2 ≤ A^25 := by
    rw [pow_succ]; nlinarith [show (1:ℝ) ≤ A^24 by exact one_le_pow₀ (by linarith) ]
  have ώ : (0:ℝ) < K := Ĳ (by positivity) ϑ
  have ϊ := đ ώ (show (K:ℝ) ≤ A^25 by linarith)
  rw [Real.log_pow] at ϊ
  have ύ := đ (show (0:ℝ) < N by exact_mod_cast Ė N) ϕ
  change dist s _ ≤ 1/(26*Ă A) at ϐ
  have Ϗ := (le_div_iff₀ (by positivity : 0 < 26*Ă A)).mp ϐ
  have ϔ : dist s (1+I*t) ≤ 1/26 := by nlinarith [ă ό (dist_nonneg (x:=s) (y:=1+I*t))]
  have ϖ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    have H := dist_triangle s (1+I*t) (2+I*t)
    rw [dist_add_right] at H; norm_num [dist_eq_norm] at H ϔ ⊢; linarith
  apply (Ł4 t χ ϓ ϖ K (U:=A^26) (by
    push_cast; rw [pow_succ A 25]; gcongr) (by
    dsimp [Ă]; rw [Real.log_pow]; have ϒ := abs_re_le_norm (s-(1+I*t))
    norm_num [sub_re, add_re, mul_re] at ϒ
    rw [dist_eq_norm] at Ϗ
    norm_num only [Nat.cast_ofNat]
    apply le_trans _ Ϗ
    apply Ą _ (by positivity)
    linarith [neg_le_abs (s.re-1)]) (by
    apply le_trans _ ϑ
    calc
      _ ≤ (A*A^2)^8 := by gcongr; exact Ł2 t
      _ = _ := by ring)).trans
  change _ ≤ C*Ă A
  norm_num only [Nat.cast_ofNat] at ϊ
  unfold C; have ϋ := Real.exp_pos 1
  nlinarith [ă ύ ϋ.le, ă ϊ ϋ.le,
    ă ό (abs_nonneg Ľ9), le_abs_self Ľ9,
    ă ό ϋ.le]
lemma Ł6 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    {s : ℂ} (ώ : dist s (1+I*t) ≤ 1/(52*Ă (Q N t))) :
    ‖deriv χ.LFunction s‖ ≤ 52*C*(Ă (Q N t))^2 := by
  have h := ŀ0 (N:=N) t
  let R := 1/(52*Ă (Q N t))
  have ό : 0 < R := by dsimp [R]; positivity
  have H := norm_deriv_le_of_forall_mem_sphere_norm_le (f:=χ.LFunction) (c:=s) ό
    (ĉ ϋ).diffContOnCl (C:=C*Ă (Q N t)) (by
      intro z ϊ; apply ŀ1 t χ ϋ
      apply (dist_triangle z s _).trans
      rw [mem_sphere_iff_norm] at ϊ
      rw [dist_eq_norm z s, ϊ]; change R+_ ≤ _
      have ύ : R+R = 1/(26*Ă (Q N t)) := by dsimp [R]; ring
      rw [← ύ]; gcongr)
  apply H.trans_eq; dsimp [R]; rw [div_div_eq_mul_div, div_one]; ring
def ŀ3 {N : ℕ} (χ : Ā N) [Ć N] : ℂ :=
  (∑ j : ZMod N, χ j) / N
lemma Ł9 {N : ℕ} [Ć N] (χ : Ā N) : ‖ŀ3 χ‖ ≤ 1 := by
  have ϊ : (0:ℝ) < N := by exact_mod_cast Ė N
  rw [ŀ3, ī, Complex.norm_natCast, div_le_iff₀ ϊ, one_mul]
  apply (norm_sum_le _ _).trans
  simpa using Ļ (s:=Finset.univ) (λ (j : ZMod N) _ ↦ χ.norm_le_one j)
def Ŀ6 (N k : ℕ) (s : ℂ) : ℂ :=
  (((k*N:ℕ):ℂ)^(-s+1))/(-s+1)
lemma Ń3 {N k : ℕ} (ϊ : 0 < k*N) {s : ℂ} (ϋ : 1 < s.re) :
    ‖Ŀ6 N k s‖ ≤ 1/‖-s+1‖ := by
  rw [Ŀ6,ī]; gcongr
  rw [← ofReal_natCast, ě (by exact_mod_cast ϊ)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ϊ); simp; linarith
lemma ł6 {N : ℕ} [Ć N] (χ : Ā N)
    {s : ℂ} (Ϗ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϔ : 1 < s.re) {k : ℕ} (ϒ : 1 ≤ k) :
    ‖ņ χ k s - ŀ3 χ * (Ŀ6 N (k+1) s - Ŀ6 N k s)‖ ≤
    2*(4+|t|)*(N:ℝ)^2*(k:ℝ)^(-5/4:ℝ) := by
  let a : ℝ := (k*N:ℕ)
  let b : ℝ := ((k+1)*N:ℕ)
  let F := λ x : ℝ ↦ (x:ℂ)^(-s)
  have ϋ : (k:ℝ) ≤ a := by dsimp [a]; exact_mod_cast (Nat.le_mul_of_pos_right k (Ė N))
  have ύ : (1:ℝ) ≤ k := by exact_mod_cast ϒ
  have ώ : b-a=N := by dsimp [a,b]; push_cast; ring
  have ϐ : (0:ℝ) < N := by exact_mod_cast Ė N
  have hab' : a ≤ b := by linarith
  have var (x : ℝ) (ϊ : x ∈ Icc a b) : ‖F x - F b‖ ≤ (4+|t|)*N*(k:ℝ)^(-5/4:ℝ) := by
    apply (ļ3 t (ύ.trans (ϋ.trans ϊ.1)) ϊ.2 (ń0 t Ϗ).le (ł9 t Ϗ)).trans
    apply Ġ (ă (by linarith [ϊ.1]) (by positivity))
      (č (by positivity) (ϋ.trans ϊ.1) (by norm_num)) (Ď (by linarith [ϊ.1]) _) (by positivity)
  let S := ∑ j : ZMod N, χ j
  have H1 : ‖ņ χ k s-S*F b‖ ≤ N*((4+|t|)*N*(k:ℝ)^(-5/4:ℝ)) := by
    unfold ņ; dsimp only [S]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : ZMod N, (4+|t|)*N*(k:ℝ)^(-5/4:ℝ) := by
        apply Ļ; intro j _; rw [← mul_sub,ē]
        apply (į (Ĕ _) (χ.norm_le_one j)).trans
        simpa only [F,ofReal_natCast] using var ((k*N+j.val:ℕ):ℝ) (by
          change _ ≤ _ ∧ _ ≤ _; dsimp [a,b]; exact_mod_cast (show k*N ≤ k*N+j.val ∧ k*N+j.val ≤ (k+1)*N by have := j.val_lt; constructor <;> nlinarith))
      _ = _ := by simp
  have intF : IntervalIntegrable F MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x ϊ; apply (hasDerivAt_ofReal_cpow_const (x:=x) _ _).continuousAt.continuousWithinAt
    · rw [uIcc_of_le hab'] at ϊ; linarith [ϊ.1]
    · intro H; have H' := congrArg Complex.re H; simp at H'; linarith
  have H2 := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=λ x ↦ F b - F x) (C:=(4+|t|)*N*(k:ℝ)^(-5/4:ℝ)) (by
    intro x ϊ; rw [uIoc_of_le hab'] at ϊ; rw [norm_sub_rev]; exact var _ ⟨ϊ.1.le,ϊ.2⟩)
  rw [intervalIntegral.integral_sub intervalIntegrable_const intF, intervalIntegral.integral_const, ώ,ĸ ϐ] at H2
  have ϓ : (∫ x in a..b, F x) = Ŀ6 N (k+1) s - Ŀ6 N k s := by
    dsimp only [F]; rw [integral_cpow (Or.inr ⟨by intro H; have ό := congrArg Complex.re H; simp at ό; linarith, by rw [uIcc_of_le hab']; intro ό; linarith [ό.1]⟩),sub_div]; simp [Ŀ6,a,b]
  rw [ϓ, Complex.real_smul] at H2
  have he' : ŀ3 χ*(N:ℂ)=S := by dsimp [ŀ3,S]; field_simp [NeZero.ne N]
  calc
    _ = ‖(ņ χ k s-S*F b)+ŀ3 χ*((N:ℂ)*F b-(Ŀ6 N (k+1) s-Ŀ6 N k s))‖ := by congr 1; rw [← he']; ring
    _ ≤ _ := by apply (ĩ _ _).trans; rw [ē]; have ϑ := Ł9 χ; push_cast at H2; nlinarith [į (Ĕ ((N:ℂ)*F b-(Ŀ6 N (k+1) s-Ŀ6 N k s))) ϑ]
lemma Ł1 {N : ℕ} [Ć N] (χ : Ā N)
    {s : ℂ} (ώ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϊ : 1 < s.re) (K m : ℕ) (ϑ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K) :
    ‖∑ i ∈ ę m, ņ χ (K+1+i) s‖ ≤ 2*Ľ9+2/‖-s+1‖ := by
  let p := λ i ↦ Ŀ6 N (K+1+i) s
  let f := λ i ↦ ņ χ (K+1+i) s
  let e := λ i ↦ f i-ŀ3 χ*(p (i+1)-p i)
  have err (i : ℕ) : ‖e i‖ ≤ 2*((i+1:ℕ):ℝ)^(-9/8:ℝ) := by
    let y : ℝ := ((K+1+i:ℕ):ℝ)
    have ό : 0 < y := by dsimp [y]; positivity
    have ύ : (K:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : K ≤ K+1+i)
    have ϒ : (4+|t|)*(N:ℝ)^2 ≤ y^(1/8:ℝ) := by
      have Ϗ := ķ (show 0 ≤ ((4+|t|)*(N:ℝ)^2)^8 by positivity) (ϑ.trans ύ) (by norm_num : 0 ≤ (1/8:ℝ))
      rwa [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity), show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num, Real.rpow_one] at Ϗ
    apply (ł6 t χ ώ ϊ (k:=K+1+i) (by omega)).trans
    change 2*(4+|t|)*(N:ℝ)^2*y^(-5/4:ℝ) ≤ _
    calc
      _ = 2*(((4+|t|)*(N:ℝ)^2)*y^(-5/4:ℝ)) := by ring
      _ ≤ 2*(y^(1/8:ℝ)*y^(-5/4:ℝ)) := by gcongr
      _ = 2*y^(-9/8:ℝ) := by rw [← ď ό]; norm_num
      _ ≤ _ := ă (č (by positivity) (by dsimp [y]; exact_mod_cast (by omega : i+1 ≤ K+1+i)) (by norm_num)) (by norm_num)
  have ϐ : ‖∑ i ∈ ę m, e i‖ ≤ 2*Ľ9 := by
    apply (norm_sum_le _ _).trans; apply (Ļ (λ i _ ↦ err i)).trans
    rw [← Finset.mul_sum]; gcongr; exact Ł3.sum_le_tsum _ (by intros; positivity)
  have ϋ (i : ℕ) : ‖p i‖ ≤ 1/‖-s+1‖ := Ń3 (Nat.mul_pos (by omega) (Ė N)) ϊ
  have H : ‖ŀ3 χ*(p m-p 0)‖ ≤ 2/‖-s+1‖ := by
    rw [ē]; apply (į (Ĕ _) (Ł9 χ)).trans
    apply (Ī _ _).trans
    apply (add_le_add (ϋ m) (ϋ 0)).trans_eq; ring
  have eqn : ∑ i ∈ ę m, e i = ∑ i ∈ ę m, f i-ŀ3 χ*(p m-p 0) := by
    dsimp only [e]; rw [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_range_sub]
  change ‖∑ i ∈ ę m, f i‖ ≤ _
  rw [← sub_add_cancel (∑ i ∈ ę m, f i) (ŀ3 χ*(p m-p 0)), ← eqn]
  exact (ĩ _ _).trans (add_le_add ϐ H)
lemma Ł5 {N : ℕ} [Ć N] (χ : Ā N) (ώ : N ≠ 1)
    {s : ℂ} (ϗ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϑ : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 2*C*Ă (Q N t) + 2/‖-s+1‖ := by
  let A := Q N t
  have ϝ : 4 ≤ A := by linarith [Ł2 (N:=N) t, abs_nonneg t]
  have ϔ : 1 ≤ Ă A := ŀ0 t
  have ϙ : (N:ℝ) ≤ A := by dsimp [A,Q]; nlinarith [ĕ (Nat.cast_nonneg (α:=ℝ) N) (abs_nonneg t)]
  let K := ⌈A^24⌉₊
  have ϒ : A^24 ≤ (K:ℝ) := Nat.le_ceil _
  have hk' : (K:ℝ) < A^24 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ϛ : (K:ℝ)+2 ≤ A^25 := by
    rw [pow_succ]; nlinarith [show (1:ℝ) ≤ A^24 by exact one_le_pow₀ (by linarith) ]
  have ϐ : (0:ℝ) < K := Ĳ (by positivity) ϒ
  have ό := đ ϐ (show (K:ℝ) ≤ A^25 by linarith)
  rw [Real.log_pow] at ό
  have Ϗ := đ (show (0:ℝ) < N by exact_mod_cast Ė N) ϙ
  let U := A^26
  have ϕ : ((K+2:ℕ):ℝ)*N ≤ U := by dsimp [U]; push_cast; rw [pow_succ A 25]; gcongr
  have h : (1-s.re)*Ă U ≤ 1 := by
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Đ (one_le_pow₀ (by linarith)))) (by norm_num)
  let f := λ k ↦ ‖ņ χ k s‖
  have ϊ := first χ ώ (show (N:ℝ) ≤ U by apply le_trans _ ϕ; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N, ĕ (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) N)]) h
  have ϖ : ∑ i ∈ ę K, f (i+1) ≤ Real.exp 1 * (1+Ă K) := by
    calc
      _ ≤ ∑ i ∈ ę K, Real.exp 1 * (((i+1:ℕ):ℝ)⁻¹) := by
        apply Ļ; intro i Ϙ
        simpa only [ė, Nat.cast_add, Nat.cast_one] using ł4 χ i (s:=s) (U:=U) (by apply le_trans _ ϕ; gcongr; exact (Finset.mem_range.mp Ϙ).le) h
      _ = Real.exp 1 * (harmonic K : ℝ) := by simp [harmonic, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log K
  have Ϛ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K := by
    apply le_trans _ ϒ
    calc
      _ ≤ (A*A^2)^8 := by gcongr; exact Ł2 t
      _ = _ := by ring
  obtain ⟨ύ,ϓ⟩ := Ť χ ώ ϑ
  rw [ύ,ō,← ϓ.sum_add_tsum_nat_add (K+1)]
  apply (ĩ _ _).trans
  have ϋ := norm_sum_le (ę (K+1)) (λ i ↦ ņ χ i s)
  change _ ≤ ∑ i ∈ ę (K+1), f i at ϋ
  rw [Finset.sum_range_succ' f K] at ϋ; change f 0 ≤ _ at ϊ
  have H := ((summable_nat_add_iff (K+1)).mpr ϓ).tendsto_sum_tsum_nat.norm
  have Ϝ := le_of_tendsto H (Ĝ (λ m ↦ by simpa only [Nat.add_comm _ (K+1)] using Ł1 t χ ϗ ϑ K m Ϛ))
  change _ ≤ 2*C*Ă A + _
  have HC : Real.exp 1 * (2*(1+Ă N)+(1+Ă K)) + 2*Ľ9 ≤ 2*C*Ă A := by
    norm_num only [Nat.cast_ofNat] at ό
    unfold C; have ύ := Real.exp_pos 1
    nlinarith [ă Ϗ ύ.le, ă ό ύ.le,
      ă ϔ (abs_nonneg Ľ9), le_abs_self Ľ9,
      ă ϔ ύ.le]
  linarith
lemma Ń4 {N : ℕ} [Ć N] (χ : Ā N) (ώ : χ ≠ 1)
    {x : ℝ} (ϓ : 0 < x) (ϒ : x ≤ 1) (ϋ : t ≠ 0) :
    ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ 2*C*Ă (Q N (2*t)) + 1/|t| := by
  let s : ℂ := 1+x+2*I*t
  have ϑ : N ≠ 1 := by rintro rfl; exact ώ (Subsingleton.elim _ _)
  have ύ : 1 < s.re := by dsimp [s]; norm_num [add_re,mul_re,mul_im]; linarith
  have ό : s ∈ ball (2+I*(2*t:ℝ):ℂ) (7/4:ℝ) := by
    rw [mem_ball,dist_eq_norm]; have eqn : s-(2+I*(2*t:ℝ)) = ((x-1:ℝ):ℂ) := by dsimp [s]; push_cast; ring
    rw [eqn,norm_real,Ē,abs_of_nonpos (by linarith)]; linarith
  apply (Ł5 (2*t) (χ^2) ϑ ό ύ).trans; apply add_le_add le_rfl
  have ϐ := abs_im_le_norm (-s+1)
  have Ϗ : (-s+1).im = -(2*t) := by dsimp [s]; norm_num [add_im,mul_im,mul_re]
  rw [Ϗ, abs_neg,abs_mul,ĸ (by norm_num : (0:ℝ)<2)] at ϐ
  have ϊ := abs_pos.mpr ϋ
  exact (div_le_div_iff₀ (by linarith : 0 < ‖-s+1‖) ϊ).mpr (by linarith)
lemma Ń6 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    (s : ℂ) (ϊ : |s.re-1| ≤ 1/(52*Ă (Q N s.im))) :
    ‖χ.LFunction s‖ ≤ C*Ă (Q N s.im) ∧
    ‖deriv χ.LFunction s‖ ≤ 52*C*(Ă (Q N s.im))^2 := by
  have e : dist s (1+I*s.im) = |s.re-1| := by
    rw [dist_eq_norm]; have ό : s-(1+I*s.im) = ((s.re-1:ℝ):ℂ) := by apply Complex.ext <;> simp [mul_re,mul_im]
    rw [ό,norm_real,Ē]
  rw [← e] at ϊ
  refine ⟨ŀ1 s.im χ ϋ (ϊ.trans ?_),Ł6 s.im χ ϋ ϊ⟩
  have := ŀ0 (N:=N) s.im
  apply ı (by positivity); linarith

end H
end

section
open Filter LSeries Metric Set Topology ArithmeticFunction
open scoped ComplexOrder
namespace S


def ľ : Ā 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma Š : ľ ^ 2 = 1 :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one

lemma ŗ : ľ ≠ 1 := by
  rw [ľ, MulChar.ringHomComp_ne_one_iff Int.cast_injective]
  intro ώ
  have ϊ := congrArg (λ chi : MulChar (ZMod 4) ℤ ↦ chi (3 : ℕ)) ώ
  have ό : ZMod.χ₄ (3 : ℕ) = -1 :=
    ZMod.χ₄_nat_three_mod_four (by norm_num)
  rw [ό] at ϊ
  have ύ : IsUnit (3 : ZMod 4) := by decide
  have ϋ : (1 : MulChar (ZMod 4) ℤ) ((3 : ℕ) : ZMod 4) = 1 :=
    MulChar.one_apply ύ
  rw [ϋ] at ϊ
  norm_num at ϊ
lemma î {N : ℕ} [Ć N]
    (ϋ : Ā N) (ϊ : ϋ ≠ 1) : 3 ≤ N := by
  by_contra hN
  have ό : N ≤ 2 := by omega
  interval_cases N
  · exact (NeZero.ne 0) rfl
  · exact ϊ (Subsingleton.elim _ _)
  · apply ϊ
    ext x
    have ύ : x = 1 := Subsingleton.elim _ _
    subst x
    simp
lemma Ű {N : ℕ} [Ć N]
    (ϋ : Ā N) (ό : ϋ ≠ 1) :
    ϋ.primitiveCharacter ≠ 1 := by
  intro ϊ
  apply ό
  rw [← ϋ.changeLevel_primitiveCharacter, ϊ]
  simp
lemma Ž {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϋ : ϊ ^ 2 = 1) :
    ϊ.primitiveCharacter ^ 2 = 1 := by
  apply DirichletCharacter.changeLevel_injective ϊ.conductor_dvd_level
  rw [map_pow, ϊ.changeLevel_primitiveCharacter, ϋ, map_one]
lemma ļ8 {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϋ : ϊ ≠ 1) :
    3 ≤ ϊ.conductor := by
  let _ : Ć ϊ.conductor := ⟨ϊ.conductor_ne_zero⟩
  exact î ϊ.primitiveCharacter
    (Ű ϊ ϋ)
lemma ŧ :
    DirichletCharacter.IsPrimitive ľ := by
  rw [DirichletCharacter.IsPrimitive]
  have ό := ļ8 ľ
    ŗ
  have ϊ := ľ.conductor_dvd_level
  have ϋ : ľ.conductor ≤ 4 :=
    Nat.le_of_dvd (by norm_num) ϊ
  interval_cases ľ.conductor
  · norm_num at ϊ
  · rfl
lemma ó {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1) :
    ą ύ ό ^ 2 = 1 := by
  change (Ħ (Nat.dvd_lcm_left N M) ύ *
      Ħ (Nat.dvd_lcm_right N M) ό) ^ 2 = 1
  rw [mul_pow, ← map_pow, ϋ, map_one, ← map_pow, ϊ, map_one, one_mul]
lemma ŵ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϋ : Ā M)
    (ϐ : DirichletCharacter.IsPrimitive ό)
    (ώ : DirichletCharacter.IsPrimitive ϋ) (ϑ : N ≠ M) :
    ą ό ϋ ≠ 1 := by
  intro ύ
  change Ħ (Nat.dvd_lcm_left N M) ό *
      Ħ (Nat.dvd_lcm_right N M) ϋ = 1 at ύ
  have Ϗ : Ħ (Nat.dvd_lcm_left N M) ό =
      (Ħ (Nat.dvd_lcm_right N M) ϋ)⁻¹ :=
    eq_inv_of_mul_eq_one_left ύ
  have ϊ := congrArg DirichletCharacter.conductor Ϗ
  rw [DirichletCharacter.conductor_changeLevel,
    DirichletCharacter.conductor_inv,
    DirichletCharacter.conductor_changeLevel,
    ϐ, ώ] at ϊ
  exact ϑ ϊ
lemma ŝ {N : ℕ} (χ : Ā N)
    (ϊ : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 :=
  MulChar.isQuadratic_iff_sq_eq_one.mpr ϊ n
def Ì {N : ℕ} [Ć N]
    (ϊ : Ā N) (s : ℝ) : ℂ :=
  ∏ p ∈ N.primeFactors,
    (1 - ϊ.primitiveCharacter p * (p : ℂ) ^ (-(s : ℂ)))
lemma Ľ3 {N : ℕ} [Ć N]
    (ώ : Ā N) (ϋ : ώ ^ 2 = 1)
    {s : ℝ} (ϑ : 0 < s) : 0 < Ì ώ s := by
  rw [Ì]
  apply Finset.prod_pos
  intro p ϒ
  have ύ : p.Prime := Nat.prime_of_mem_primeFactors ϒ
  have ϐ : (1 : ℝ) < p := by exact_mod_cast ύ.one_lt
  have ϊ : (0 : ℝ) ≤ p := by positivity
  have Ϗ : 0 < (p : ℝ) ^ (-s) := ċ (by positivity) _
  have ό : (p : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg ϐ (neg_neg_of_pos ϑ)
  rcases ŝ ώ.primitiveCharacter
      (Ž ώ ϋ) p with hzero | hone | hneg
  · simp [hzero]
  · rw [hone, one_mul, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ p, ← Complex.ofReal_cpow ϊ (-s),
      ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.zero_lt_real.mpr (sub_pos.mpr ό)
  · rw [hneg, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ p, ← Complex.ofReal_cpow ϊ (-s)]
    convert Complex.zero_lt_real.mpr (show 0 < 1 + (p : ℝ) ^ (-s) by positivity) using 1
    norm_num [Complex.ofReal_add]
lemma ë {N : ℕ} [Ć N]
    (ϊ : Ā N) [Ć ϊ.conductor]
    (ύ : ϊ ≠ 1) {s : ℝ} :
    ϊ.LFunction s =
      ϊ.primitiveCharacter.LFunction s * Ì ϊ s := by
  have ό := Ű ϊ ύ
  have ϋ := DirichletCharacter.LFunction_changeLevel ϊ.conductor_dvd_level
    ϊ.primitiveCharacter (s := (s : ℂ)) (.inl ό)
  rw [ϊ.changeLevel_primitiveCharacter] at ϋ
  exact ϋ
lemma Ũ {N : ℕ} [Ć N]
    (ϊ : Ā N) (ώ : ϊ ^ 2 = 1)
    {x : ℝ} (Ϗ : 1 < x) : (ϊ.LFunction x).im = 0 := by
  rw [Ċ ϊ (by simpa using Ϗ)]
  rw [LSeries, Complex.im_tsum (ϊ.LSeriesSummable_of_one_lt_re (by simpa using Ϗ))]
  convert tsum_zero with n
  rcases eq_or_ne n 0 with rfl | ϐ
  · simp
  · rw [LSeries.term_of_ne_zero ϐ]
    rcases ŝ ϊ ώ n with ϋ | ό | ύ
    · simp [ϋ]
    · rw [ό, ← Ğ, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
    · rw [ύ, ← Ğ, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
lemma Ů {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϑ : ϊ ^ 2 = 1) (ϋ : ϊ ≠ 1) :
    (ϊ.LFunction 1).im = 0 := by
  let f : ℝ → ℝ := λ x ↦ (ϊ.LFunction x).im
  have Ϗ : ContinuousAt ϊ.LFunction (1 : ℂ) :=
    (ϊ.differentiableAt_LFunction 1 (.inr ϋ)).continuousAt
  have ώ : ContinuousAt (λ x : ℝ ↦ ϊ.LFunction x) 1 :=
    Ϗ.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  have ύ : ContinuousAt f 1 :=
    Complex.continuous_im.continuousAt.comp' ώ
  have ό : Tendsto f (nhdsWithin 1 (Ioi 1)) (nhds (f 1)) :=
    ύ.mono_left inf_le_left
  have ϐ : Tendsto f (nhdsWithin 1 (Ioi 1)) (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x ϒ
    exact (Ũ ϊ ϑ ϒ).symm
  exact tendsto_nhds_unique ό ϐ
lemma Ţ {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϖ : ϊ ^ 2 = 1) (ϋ : ϊ ≠ 1) :
    0 < (ϊ.LFunction 1).re := by
  have ϛ : LSeries.abscissaOfAbsConv (ϊ ·) < ⊤ := by
    rw [DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne N) ϊ]
    exact EReal.coe_lt_top 1
  have ϑ : Tendsto (λ x : ℝ ↦ LSeries (ϊ ·) x) atTop (nhds 1) := by
    simpa using LSeries.tendsto_atTop ϛ
  have ϡ : Tendsto (λ x : ℝ ↦ ϊ.LFunction x) atTop (nhds 1) := by
    apply ϑ.congr'
    filter_upwards [eventually_gt_atTop 1] with x Ϡ
    exact (Ċ ϊ (by simpa using Ϡ)).symm
  have Ϝ : Tendsto (λ x : ℝ ↦ (ϊ.LFunction x).re) atTop (nhds 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp ϡ using 1 <;>
      simp [Function.comp_def]
  have ό : ∀ᶠ x : ℝ in atTop, 0 < (ϊ.LFunction x).re :=
    Ϝ (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨X, ϗ, Ϙ⟩ :=
    (ό.and (eventually_gt_atTop (a := (1 : ℝ)))).exists
  by_contra hnot
  have Ϗ := Ů ϊ ϖ ϋ
  have ώ : (ϊ.LFunction 1).re ≠ 0 := by
    intro ϒ
    apply ϊ.LFunction_apply_one_ne_zero ϋ
    apply Complex.ext
    · simpa using ϒ
    · simpa using Ϗ
  have ύ : (ϊ.LFunction 1).re < 0 :=
    lt_of_le_of_ne (le_of_not_gt hnot) ώ
  let f : ℝ → ℝ := λ x ↦ (ϊ.LFunction x).re
  have ϓ : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ϕ : ContinuousAt ϊ.LFunction (x : ℂ) :=
      (ϊ.differentiable_LFunction ϋ).continuous.continuousAt
    have ϔ : ContinuousAt (λ y : ℝ ↦ ϊ.LFunction y) x :=
      ϕ.comp_of_eq Complex.continuous_ofReal.continuousAt rfl
    exact Complex.continuous_re.continuousAt.comp' ϔ
  have ϐ : 0 ∈ Icc (f 1) (f X) := ⟨ύ.le, ϗ.le⟩
  obtain ⟨y, ϟ, ϝ⟩ := intermediate_value_Icc Ϙ.le ϓ.continuousOn ϐ
  have Ϛ : (ϊ.LFunction y).im = 0 := by
    rcases ϟ.1.eq_or_lt with rfl | ϙ
    · exact Ϗ
    · exact Ũ ϊ ϖ ϙ
  have Ϟ : ϊ.LFunction y = 0 := by
    apply Complex.ext
    · simpa [f] using ϝ
    · simpa using Ϛ
  exact ϊ.LFunction_ne_zero_of_one_le_re (.inl ϋ) (by simpa using ϟ.1) Ϟ
lemma ù {N : ℕ} [Ć N]
    (ϋ : Ā N) (ό : ϋ ^ 2 = 1) (ϊ : ϋ ≠ 1) :
    ‖ϋ.LFunction 1‖ = (ϋ.LFunction 1).re := by
  have ώ := Ů ϋ ό ϊ
  have ύ := Ţ ϋ ό ϊ
  rw [Complex.norm_def, Complex.normSq_apply, ώ]
  norm_num [← pow_two, Real.sqrt_sq_eq_abs, ĸ ύ]
abbrev ű (N : ℕ) :=
  Σ M : Fin (N + 1), Ā M.val

def ů (ϊ : ℝ) {N : ℕ}
    (entry : ű N) : ℝ := by
  classical
  exact if hlevel : 0 < entry.1.val then
      let _ : Ć entry.1.val := ⟨hlevel.ne'⟩
      if hquadratic : entry.2 ^ 2 = 1 ∧ Ne entry.2 1 then
        (entry.2.LFunction 1).re * (entry.1.val : ℝ) ^ ϊ
      else
        1
    else
      1
lemma Ŀ8 (ϊ : ℝ) {N : ℕ}
    (entry : ű N) :
    0 < ů ϊ entry := by
  classical
  rw [ů]
  split
  · next hlevel =>
      let _ : Ć entry.1.val := ⟨hlevel.ne'⟩
      split
      · next hquadratic =>
          have ϋ : (0 : ℝ) < (entry.1.val : ℕ) := by
            exact_mod_cast hlevel
          exact mul_pos
            (Ţ entry.2 hquadratic.1 hquadratic.2)
            (ċ ϋ ϊ)
      · norm_num
  · norm_num
def Ş (ϊ : ℝ) (N : ℕ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (ű N)).image
    (ů ϊ)
lemma ß (ϊ : ℝ) (N : ℕ) :
    (Ş ϊ N).Nonempty := by
  classical
  unfold Ş
  exact Finset.image_nonempty.mpr Finset.univ_nonempty
def ş (ϊ : ℝ) (N : ℕ) : ℝ :=
  (Ş ϊ N).min' (ß ϊ N)
lemma ľ6 (ϊ : ℝ) (N : ℕ) :
    0 < ş ϊ N := by
  classical
  have ό := Finset.min'_mem (Ş ϊ N)
    (ß ϊ N)
  unfold Ş at ό
  obtain ⟨entry, _, ϋ⟩ := Finset.mem_image.mp ό
  unfold ş
  unfold Ş
  rw [← ϋ]
  exact Ŀ8 ϊ entry
lemma Ľ1 {ϊ : ℝ} {N M : ℕ}
    [Ć M] (ϖ : M ≤ N) (ϗ : 3 ≤ M)
    (Ϗ : Ā M) (ώ : Ϗ ^ 2 = 1)
    (ϕ : Ne Ϗ 1) :
    ş ϊ N * (M : ℝ) ^ (-ϊ) ≤
      (Ϗ.LFunction 1).re := by
  classical
  let ό : Fin (N + 1) := ⟨M, Nat.lt_succ_of_le ϖ⟩
  let entry : ű N := ⟨ό, Ϗ⟩
  have ϓ : 0 < ό.val := by
    dsimp [ό]
    omega
  have ύ : ů ϊ entry =
      (Ϗ.LFunction 1).re * (M : ℝ) ^ ϊ := by
    rw [ů]
    simp [entry, ό, ϓ, ώ, ϕ]
  have ϐ : ů ϊ entry ∈ Ş ϊ N := by
    rw [Ş]
    exact Finset.mem_image.mpr ⟨entry, Finset.mem_univ _, rfl⟩
  have ϋ : ş ϊ N ≤ ů ϊ entry := by
    exact Finset.min'_le _ _ ϐ
  rw [ύ] at ϋ
  have ϑ : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ϔ : (0 : ℝ) < M := by exact_mod_cast Ė M
  have ϒ := Ą ϋ
    (Ď ϑ (-ϊ))
  calc
    ş ϊ N * (M : ℝ) ^ (-ϊ) ≤
        ((Ϗ.LFunction 1).re * (M : ℝ) ^ ϊ) *
          (M : ℝ) ^ (-ϊ) := ϒ
    _ = (Ϗ.LFunction 1).re := by
      rw [mul_assoc, ← ď ϔ]
      norm_num
def Í (ϊ : ℝ) (D : ℕ) : ℝ :=
  max (7 / 8) (1 - ϊ / (2 * ((D : ℝ) + 1)))
lemma í (ϊ : ℝ) (D : ℕ) :
    7 / 8 ≤ Í ϊ D :=
  le_max_left _ _
lemma Ľ8 {ϊ : ℝ} (ό : 0 < ϊ)
    (D : ℕ) : Í ϊ D < 1 := by
  apply max_lt
  · norm_num
  · have ϋ : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have : 0 < ϊ / (2 * ((D : ℝ) + 1)) := div_pos ό ϋ
    linarith
lemma ľ3 {ϊ s : ℝ} (ϋ : 0 < ϊ)
    (D : ℕ) (ϓ : Í ϊ D ≤ s) :
    (D : ℝ) * (1 - s) + ϊ / 2 ≤ ϊ := by
  have ό : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have ώ : 0 < (D : ℝ) + 1 := by positivity
  have ϒ : 1 - ϊ / (2 * ((D : ℝ) + 1)) ≤ s :=
    (le_max_right (7 / 8) (1 - ϊ / (2 * ((D : ℝ) + 1)))).trans ϓ
  have Ϗ : 1 - s ≤ ϊ / (2 * ((D : ℝ) + 1)) := by linarith
  have ϐ : (D : ℝ) * (1 - s) ≤
      (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) :=
    ă Ϗ ό
  have ύ : (D : ℝ) / ((D : ℝ) + 1) ≤ 1 :=
    (div_le_one ώ).2 (by linarith)
  have ϑ : (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) ≤ ϊ / 2 := by
    calc
      (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) =
          (ϊ / 2) * ((D : ℝ) / ((D : ℝ) + 1)) := by
        field_simp
      _ ≤ ϊ / 2 :=
        İ (div_nonneg ϋ.le zero_le_two) ύ
  linarith
def Ŝ : Set ℂ := sphere 2 (3 / 2 : ℝ)

lemma š {s : ℂ}
    (ύ : s ∈ Ŝ) : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
  have ϋ : dist s (2 : ℂ) = (3 / 2 : ℝ) := by
    simpa only [Ŝ, mem_sphere] using ύ
  have ϊ : dist s (2 : ℂ) ≤ dist s (1 : ℂ) + dist (1 : ℂ) (2 : ℂ) :=
    dist_triangle _ _ _
  rw [ϋ] at ϊ
  simp only [Complex.dist_eq] at ϊ
  norm_num at ϊ
  have ό : ‖(1 : ℂ)‖ = 1 := by
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  try rw [ό] at ϊ
  linarith
lemma å {s : ℂ} (ϋ : s ∈ Ŝ) : s ≠ 1 := by
  intro h
  subst s
  have ϊ := š ϋ
  norm_num at ϊ
def Ō : Set ℂ := ball 2 (7 / 4 : ℝ)

lemma Ü :
    ∀ {s : ℂ}, s ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ) → s ∈ Ō := by
  intro s ϊ
  rw [Metric.mem_sphere] at ϊ
  rw [Ō, mem_ball, ϊ]
  norm_num
abbrev Ö {N : ℕ} [Ć N] := @H.ņ N _
abbrev ÿ {N : ℕ} [Ć N] := @H.ō N _
abbrev Ż (N k : ℕ) : ℝ := H.ś 0 N k

lemma Ë (N : ℕ) :
    Summable (Ż N) := H.Ŭ 0 N

lemma Ñ {N : ℕ} [Ć N] (χ : Ā N) (ϊ : χ ≠ 1)
    (k : ℕ) {s : ℂ} (ϋ : s ∈ Ō) :
    ‖Ö χ k s‖ ≤ Ż N k :=
  H.ż 0 χ ϊ k (by simpa [Ō] using ϋ)
lemma Æ {N : ℕ} [Ć N] (χ : Ā N)
    (ϊ : χ ≠ 1) {s : ℂ} (ϋ : s ∈ Ō) :
    χ.LFunction s = ÿ χ s :=
  H.Ç 0 χ ϊ (by simpa [Ō] using ϋ)
def ł : ℝ := 3 * H.C

lemma ų : 0 < ł := by
  unfold ł H.C
  have := Real.exp_pos 1
  have := abs_nonneg H.Ľ9
  linarith

lemma æ {N : ℕ} [Ć N]
    (χ : Ā N) (ό : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ ł * (1 + Ă N) := by
  have ϐ := H.ŀ1 0 χ ό (s := 1) (by
    simp only [Complex.ofReal_zero, mul_zero, add_zero, dist_self]
    have := H.ŀ0 (N := N) 0
    positivity)
  have ώ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have ύ : H.Q N 0 ≤ 4 * N := by unfold H.Q; simp; linarith
  have ϊ : Ă (H.Q N 0) ≤ 3 * (1 + Ă N) := by
    have ϋ := đ (by unfold H.Q; positivity) ύ
    rw [ĺ (by norm_num) (by positivity)] at ϋ
    have ϑ : Ă 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans (by norm_num)
    linarith [Đ ώ]
  have Ϗ : 0 ≤ H.C := by unfold H.C; positivity
  calc ‖χ.LFunction 1‖ ≤ H.C * Ă (H.Q N 0) := ϐ
    _ ≤ H.C * (3 * (1 + Ă N)) := ă ϊ Ϗ
    _ = ł * (1 + Ă N) := by unfold ł; ring
def Ľ : ℝ :=
  1 + ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

lemma Â : 0 < Ľ := by
  have ϊ : 0 ≤ ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) :=
    tsum_nonneg λ k ↦ by positivity
  unfold Ľ; linarith
lemma Ŏ {N : ℕ} [Ć N]
    (χ : Ā N) (ό : χ ≠ 1) {s : ℂ} (ύ : s ∈ Ō) :
    ‖χ.LFunction s‖ ≤ Ľ * (N : ℝ) ^ 2 := by
  rw [Æ χ ό ύ]
  have ϊ := Ë N
  have ϋ : Summable (λ k : ℕ ↦ ‖Ö χ k s‖) :=
    ϊ.of_nonneg_of_le (λ _ ↦ Ĕ _) (λ k ↦ Ñ χ ό k ύ)
  refine (norm_tsum_le_tsum_norm ϋ).trans ((ϋ.tsum_le_tsum (λ k ↦ Ñ χ ό k ύ) ϊ).trans ?_)
  have heq : (∑' k : ℕ, Ż N k) =
      (N : ℝ) ^ 2 * ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr λ k ↦ ?_
    unfold Ż H.ś
    simp only [abs_zero, add_zero]; ring
  rw [heq]
  have ώ : (∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) ≤ Ľ := by
    unfold Ľ; linarith
  calc _ ≤ (N : ℝ) ^ 2 * Ľ := ă ώ (by positivity)
    _ = Ľ * (N : ℝ) ^ 2 := mul_comm _ _
lemma ž {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ Ľ * (N : ℝ) ^ 2 :=
  Ŏ χ ϊ (by rw [Ō, mem_ball]; norm_num [Complex.dist_eq])
lemma ŕ (f g : Ĩ ℂ)
    {p r : ℕ} (ϊ : p.Prime) :
    (f * g) (p ^ r) = ∑ i ∈ ę (r + 1), f (p ^ i) * g (p ^ (r - i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (λ x y ↦ f x * g y),
    Nat.sum_divisors_prime_pow ϊ]
  apply Finset.sum_congr rfl
  intro i ϋ
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp ϋ)) ϊ.pos]
def ń {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) : Ĩ ℂ :=
  ć λ n ↦ χ n * ψ n

lemma è (f : ℕ → ℂ) {n : ℕ} (ϊ : n ≠ 0) :
    ć f n = f n := by
  simp [toArithmeticFunction, ϊ]
lemma Ý {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    (ń χ ψ).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, λ {m n} hm hn _ ↦ ?_⟩
  · simp [ń, toArithmeticFunction]
  · simp [ń, toArithmeticFunction, hm, hn, map_mul]
    ring

lemma ľ1 {p i : ℕ} (ϊ : p.Prime) :
    (ArithmeticFunction.zeta : Ĩ ℂ) (p ^ i) = 1 := by
  simp [ϊ.ne_zero]
lemma Ŵ {N : ℕ} (χ : Ā N)
    {p i : ℕ} (ϊ : p.Prime) :
    ć (χ ·) (p ^ i) = (χ p) ^ i := by
  rw [← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero i ϊ.ne_zero), Nat.cast_pow,
    map_pow]
lemma Å {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p i : ℕ} (ϋ : p.Prime) :
    ń χ ψ (p ^ i) = (χ p * ψ p) ^ i := by
  have ϊ : p ^ i ≠ 0 := pow_ne_zero i ϋ.ne_zero
  rw [ń, è _ ϊ]
  simp only [Nat.cast_pow, map_pow, mul_pow]
def Ŀ {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) : Ĩ ℂ :=
  ArithmeticFunction.zeta * ć (χ ·) * ć (ψ ·) *
    ń χ ψ

lemma ŭ {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    (Ŀ χ ψ).IsMultiplicative := by
  exact (((isMultiplicative_zeta.natCast.mul χ.isMultiplicative_toArithmeticFunction).mul
    ψ.isMultiplicative_toArithmeticFunction).mul (Ý χ ψ))

lemma ö {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ =
      ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (χ ·)) *
        (ć (ψ ·) * ń χ ψ) := by
  rw [Ŀ, mul_assoc]

lemma Ź {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ =
      ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (ψ ·)) *
        (ć (χ ·) * ń χ ψ) := by
  rw [Ŀ]
  ring

def Ń (a b : ℂ) (r : ℕ) : ℂ :=
  ∑ i ∈ ę (r + 1), a ^ i * b ^ (r - i)

lemma Ő
    (f g : Ĩ ℂ) (a b : ℂ) {p r : ℕ} (ϊ : p.Prime)
    (ό : ∀ i : ℕ, f (p ^ i) = a ^ i) (ϋ : ∀ i : ℕ, g (p ^ i) = b ^ i) :
    (f * g) (p ^ r) = Ń a b r := by
  rw [ŕ f g ϊ, Ń]
  apply Finset.sum_congr rfl
  intro i _
  rw [ό, ϋ]
lemma ç (a b : ℂ) (r : ℕ) :
    Ń a b r = Ń b a r := by
  simpa [Ń] using (Commute.all a b).geom_sum₂_comm (r + 1)

lemma ê (b : ℂ) (r : ℕ) :
    Ń 1 b r = ∑ i ∈ ę (r + 1), b ^ i := by
  calc
    Ń 1 b r = Ń b 1 r :=
      ç 1 b r
    _ = ∑ i ∈ ę (r + 1), b ^ i := by
      simp [Ń]

lemma Ŋ (b : ℂ)
    (ϊ : b = 0 ∨ b = 1 ∨ b = -1) (r : ℕ) :
    0 ≤ Ń 1 b r := by
  rw [ê]
  rcases ϊ with rfl | rfl | rfl
  · simp [zero_geom_sum]
  · simp only [one_geom_sum]
    exact_mod_cast Nat.zero_le (r + 1)
  · rw [neg_one_geom_sum]
    split_ifs <;> simp
lemma é (a : ℂ)
    (ϊ : a = 0 ∨ a = 1 ∨ a = -1) (r : ℕ) :
    0 ≤ Ń a 1 r := by
  rw [ç]
  exact Ŋ a ϊ r
lemma ſ (r : ℕ) :
    0 ≤ Ń 0 0 r := by
  cases r with
  | zero => simp [Ń]
  | succ r =>
      rw [Ń]
      apply Finset.sum_nonneg
      intro i ϋ
      rcases eq_or_ne i 0 with rfl | ϊ
      · simp
      · simp [zero_pow ϊ]
lemma ŷ {N : ℕ} (χ : Ā N)
    {p r : ℕ} (ϊ : p.Prime) :
    ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (χ ·))
        (p ^ r) = Ń 1 (χ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ by simpa using ľ1 ϊ)
    (λ _ ↦ Ŵ χ ϊ)
lemma Ù {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p r : ℕ} (ϊ : p.Prime) :
    (ć (χ ·) * ń χ ψ) (p ^ r) =
      Ń (χ p) (χ p * ψ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ Ŵ χ ϊ)
    (λ _ ↦ Å χ ψ ϊ)
lemma ò {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p r : ℕ} (ϊ : p.Prime) :
    (ć (ψ ·) * ń χ ψ) (p ^ r) =
      Ń (ψ p) (χ p * ψ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ Ŵ ψ ϊ)
    (λ _ ↦ Å χ ψ ϊ)
lemma Ú {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    (Ϗ : χ ^ 2 = 1) (ύ : ψ ^ 2 = 1) {p r : ℕ} (ό : p.Prime) :
    0 ≤ Ŀ χ ψ (p ^ r) := by
  rcases ŝ χ Ϗ p with ϊ | ϊ | ϊ
  · rw [Ź,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ ψ ό]
      exact Ŋ _ (ŝ ψ ύ p) i
    · rw [Ù χ ψ ό, ϊ, zero_mul]
      exact ſ (r - i)
  · rw [Ź,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ ψ ό]
      exact Ŋ _ (ŝ ψ ύ p) i
    · rw [Ù χ ψ ό, ϊ, one_mul]
      exact Ŋ _ (ŝ ψ ύ p) (r - i)
  · rw [ö,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ χ ό, ϊ]
      exact Ŋ (-1) (Or.inr (Or.inr rfl)) i
    · rw [ò χ ψ ό, ϊ]
      rcases ŝ ψ ύ p with ϋ | ϋ | ϋ
      · rw [ϋ]
        norm_num
        exact ſ (r - i)
      · rw [ϋ]
        norm_num
        exact Ŋ (-1) (Or.inr (Or.inr rfl)) (r - i)
      · rw [ϋ]
        norm_num
        exact é (-1) (Or.inr (Or.inr rfl)) (r - i)
lemma Ê {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    (ϋ : χ ^ 2 = 1) (ϊ : ψ ^ 2 = 1) (n : ℕ) :
    0 ≤ Ŀ χ ψ n := by
  rcases eq_or_ne n 0 with rfl | ό
  · simp only [ArithmeticFunction.map_zero, le_refl]
  · simpa only [(ŭ χ ψ).multiplicative_factorization
      _ ό] using!
      Finset.prod_nonneg λ p hp ↦
        Ú χ ψ ϋ ϊ
          (Nat.prime_of_mem_primeFactors hp)
lemma ļ4 {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ 1 = 1 :=
  (ŭ χ ψ).map_one

lemma ľ7 {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) (n : ℕ) :
    ą χ ψ n = χ n * ψ n := by
  unfold ą DirichletCharacter.mul; rw [MulChar.mul_apply]
  by_cases ϒ : n.Coprime N
  · by_cases ϓ : n.Coprime M
    · have ό : n.Coprime (N.lcm M) :=
        Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul N M) (ϒ.mul_right ϓ)
      have ϊ : IsCoprime (n : ℤ) (N.lcm M) :=
        Nat.isCoprime_iff_coprime.mpr ό
      have Ϗ :
          Ħ (Nat.dvd_lcm_left N M) χ n = χ n := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ _ ϊ
      have ώ :
          Ħ (Nat.dvd_lcm_right N M) ψ n = ψ n := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ _ ϊ
      rw [Ϗ, ώ]
    · have ό : ¬n.Coprime (N.lcm M) := λ h ↦
        ϓ (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_right N M) h)
      have ϊ : ¬IsCoprime (n : ℤ) (N.lcm M) := λ h ↦
        ό (Nat.isCoprime_iff_coprime.mp h)
      have ϑ : ¬IsCoprime (n : ℤ) M := λ h ↦
        ϓ (Nat.isCoprime_iff_coprime.mp h)
      have ϋ :
          Ħ (Nat.dvd_lcm_right N M) ψ n = 0 := by
        simpa using (ĵ _ _).mpr ϊ
      have ύ : ψ n = 0 := by
        simpa using (ĵ _ _).mpr ϑ
      rw [ϋ, ύ, mul_zero, mul_zero]
  · have ό : ¬n.Coprime (N.lcm M) := λ h ↦
      ϒ (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_left N M) h)
    have ϊ : ¬IsCoprime (n : ℤ) (N.lcm M) := λ h ↦
      ό (Nat.isCoprime_iff_coprime.mp h)
    have ϐ : ¬IsCoprime (n : ℤ) N := λ h ↦
      ϒ (Nat.isCoprime_iff_coprime.mp h)
    have ϋ :
        Ħ (Nat.dvd_lcm_left N M) χ n = 0 := by
      simpa using (ĵ _ _).mpr ϊ
    have ύ : χ n = 0 := by
      simpa using (ĵ _ _).mpr ϐ
    rw [ϋ, ύ, zero_mul, zero_mul]
lemma À {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    ń χ ψ =
      ć (ą χ ψ ·) := by
  rw [ń]
  apply toArithmeticFunction_congr
  intro n _
  exact (ľ7 χ ψ n).symm

lemma ŏ {N : ℕ}
    (χ : Ā N) {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (ć (χ ·)) s := by
  exact (LSeriesSummable_congr s λ hn ↦
    (χ.apply_eq_toArithmeticFunction_apply hn).symm).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ ϊ)
lemma Ŷ {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (ń χ ψ) s := by
  rw [À]
  exact ŏ (ą χ ψ) ϊ
lemma Ų {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (Ŀ χ ψ) s := by
  rw [Ŀ]
  exact ĥ
    (ĥ
      (ĥ
        (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ϊ)
        (ŏ χ ϊ))
      (ŏ ψ ϊ))
    (Ŷ χ ψ ϊ)
lemma ř {N : ℕ} [Ć N]
    (χ : Ā N) {s : ℂ} (ϊ : 1 < s.re) :
    LSeries (ć (χ ·)) s = χ.LFunction s := by
  rw [LSeries_congr (λ hn ↦ (χ.apply_eq_toArithmeticFunction_apply hn).symm) s]
  exact (Ċ χ ϊ).symm
lemma Õ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeries (ń χ ψ) s =
      (ą χ ψ).LFunction s := by
  rw [À]
  exact ř (ą χ ψ) ϊ
lemma ľ2 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϋ : 1 < s.re) :
    LSeries (Ŀ χ ψ) s =
      riemannZeta s * χ.LFunction s * ψ.LFunction s *
        (ą χ ψ).LFunction s := by
  have ϊ : LSeriesSummable (ArithmeticFunction.zeta : Ĩ ℂ) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ϋ
  have ύ := ŏ χ ϋ
  have ώ := ŏ ψ ϋ
  have ό := Ŷ χ ψ ϋ
  rw [Ŀ,
    ArithmeticFunction.LSeries_mul'
      (ĥ
        (ĥ ϊ ύ) ώ) ό,
    ArithmeticFunction.LSeries_mul'
      (ĥ ϊ ύ) ώ,
    ArithmeticFunction.LSeries_mul' ϊ ύ,
    ř χ ϋ,
    ř ψ ϋ,
    Õ χ ψ ϋ]
  simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta ϋ,
    ← ArithmeticFunction.natCoe_apply]
def Ŕ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M) (s : ℂ) : ℂ :=
  χ.LFunction s * ψ.LFunction s * (ą χ ψ).LFunction s

def ļ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M) : ℂ :=
  χ.LFunction 1 * ψ.LFunction 1 * (ą χ ψ).LFunction 1

lemma Ø {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ό : χ ≠ 1) (ϋ : ψ ≠ 1) (ϊ : ą χ ψ ≠ 1) :
    Differentiable ℂ (Ŕ χ ψ) := by
  exact ((ĉ ό).mul
    (ĉ ϋ)).mul
      (ĉ ϊ)
lemma ŀ2 {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M) :
    Ŕ χ ψ 1 = ļ χ ψ :=
  rfl

def Ņ : ℝ := Ľ ^ 3

lemma Ô : 0 < Ņ := by
  rw [Ņ]
  exact pow_pos Â 3

lemma Ľ0 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ϕ : χ ≠ 1) (ϔ : ψ ≠ 1) (ώ : ą χ ψ ≠ 1) :
    ‖ļ χ ψ‖ ≤
      Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
  have ϒ := ž χ ϕ
  have ϐ := ž ψ ϔ
  have ύ := ž (ą χ ψ) ώ
  have Ϗ : 0 ≤ Ľ := Â.le
  have ό : 0 < N * M := Nat.mul_pos (Ė N) (Ė M)
  have ϊ : N.lcm M ≤ N * M := Nat.le_of_dvd ό (Nat.lcm_dvd_mul N M)
  have ϓ : ((N.lcm M : ℕ) : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    exact_mod_cast ϊ
  have ϋ : ((N.lcm M : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) * (M : ℝ)) ^ 2 := by
    gcongr
  rw [ļ, ē, ē]
  calc
    ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ * ‖(ą χ ψ).LFunction 1‖
        ≤ (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) *
              (Ľ * ((N.lcm M : ℕ) : ℝ) ^ 2) := by
      have ϑ : ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ ≤
          (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) := by
        exact Ġ ϒ ϐ (Ĕ _) (ĕ Ϗ (sq_nonneg _))
      exact Ġ ϑ ύ (Ĕ _) (ĕ
        (ĕ Ϗ (sq_nonneg _)) (ĕ Ϗ (sq_nonneg _)))
    _ = Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N.lcm M : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N : ℝ) * (M : ℝ)) ^ 2 := by
      exact ă ϋ
        (ĕ (pow_nonneg Ϗ _) (sq_nonneg _))
    _ = Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      rw [Ņ]
      ring
lemma Ŀ1 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ϖ : χ ≠ 1) (ϕ : ψ ≠ 1) (Ϗ : ą χ ψ ≠ 1)
    {s : ℂ} (ϗ : s ∈ Ŝ) :
    ‖Ŕ χ ψ s‖ ≤
      Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
  have ϊ := Ü ϗ
  have ϓ := Ŏ χ ϖ ϊ
  have ϑ := Ŏ ψ ϕ ϊ
  have ώ := Ŏ
    (ą χ ψ) Ϗ ϊ
  have ϐ : 0 ≤ Ľ := Â.le
  have ύ : 0 < N * M := Nat.mul_pos (Ė N) (Ė M)
  have ϋ : N.lcm M ≤ N * M := Nat.le_of_dvd ύ (Nat.lcm_dvd_mul N M)
  have ϔ : ((N.lcm M : ℕ) : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    exact_mod_cast ϋ
  have ό : ((N.lcm M : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) * (M : ℝ)) ^ 2 := by
    gcongr
  rw [Ŕ, ē, ē]
  calc
    ‖χ.LFunction s‖ * ‖ψ.LFunction s‖ * ‖(ą χ ψ).LFunction s‖
        ≤ (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) *
              (Ľ * ((N.lcm M : ℕ) : ℝ) ^ 2) := by
      have ϒ : ‖χ.LFunction s‖ * ‖ψ.LFunction s‖ ≤
          (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) := by
        exact Ġ ϓ ϑ (Ĕ _) (ĕ ϐ (sq_nonneg _))
      exact Ġ ϒ ώ (Ĕ _) (ĕ
        (ĕ ϐ (sq_nonneg _)) (ĕ ϐ (sq_nonneg _)))
    _ = Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N.lcm M : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N : ℝ) * (M : ℝ)) ^ 2 := by
      exact ă ό
        (ĕ (pow_nonneg ϐ _) (sq_nonneg _))
    _ = Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      rw [Ņ]
      ring
lemma Ò : Differentiable ℂ riemannZeta₀ :=
  differentiable_riemannZeta₀

lemma Ã {s : ℂ} (ϊ : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ + riemannZeta₀ s :=
  riemannZeta_eq_inv_sub_add ϊ
lemma ñ :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ŝ, ‖riemannZeta₀ s‖ ≤ C := by
  obtain ⟨M, ϋ⟩ := (isCompact_sphere (2 : ℂ) (3 / 2 : ℝ)).bddAbove_image
    Ò.continuous.norm.continuousOn
  refine ⟨max 1 M, Ĳ zero_lt_one (le_max_left _ _), ?_⟩
  intro s ϊ
  exact (ϋ (mem_image_of_mem _ ϊ)).trans (le_max_right _ _)
lemma ļ1 :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ŝ, ‖riemannZeta s‖ ≤ C := by
  obtain ⟨C, Ϗ, ϊ⟩ := ñ
  refine ⟨2 + C, by linarith, ?_⟩
  intro s ώ
  have ό := š ώ
  have ϋ : 0 < ‖s - 1‖ := Ĳ (by norm_num) ό
  have ύ : ‖(s - 1)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have : 1 * ‖s - 1‖⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ ϋ]
      linarith
    simpa using this
  rw [Ã (å ώ)]
  exact (ĩ _ _).trans ((add_le_add ύ (ϊ s ώ)).trans_eq (by ring))
def Ś (f : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  Function.update (λ z ↦ (f z - f c) / (z - c)) c (deriv f c)

lemma Ä (f : ℂ → ℂ) {c z : ℂ} (ϊ : z ≠ c) :
    Ś f c z = (f z - f c) / (z - c) := by
  rw [Ś, Function.update_of_ne ϊ]
lemma Ŧ (f : ℂ → ℂ) {c z : ℂ}
    (ώ : Differentiable ℂ f) (ό : z ≠ c) :
    DifferentiableAt ℂ (Ś f c) z := by
  apply DifferentiableAt.congr_of_eventuallyEq
  · have ϊ : DifferentiableAt ℂ (λ _ : ℂ ↦ f c) z := by fun_prop
    have ϋ : DifferentiableAt ℂ (λ w : ℂ ↦ w - c) z := by fun_prop
    exact ((ώ z).sub ϊ).div ϋ (sub_ne_zero.mpr ό)
  · filter_upwards [eventually_ne_nhds ό] with w ύ
    exact Ä f ύ
lemma ã (f : ℂ → ℂ) (c : ℂ)
    (ϊ : Differentiable ℂ f) :
    Differentiable ℂ (Ś f c) := by
  intro z
  rcases eq_or_ne z c with rfl | ϋ
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with w ό
      exact Ŧ f ϊ (by simpa using ό)
    · simpa [Ś] using (ϊ z).hasDerivAt.continuousAt_div
  · exact Ŧ f ϊ ϋ
def Ł {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M) :
    ℂ → ℂ := λ s ↦
  riemannZeta₀ s * Ŕ χ ψ s +
    Ś (Ŕ χ ψ) 1 s

lemma Ÿ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ό : χ ≠ 1) (ϋ : ψ ≠ 1) (ϊ : ą χ ψ ≠ 1) :
    Differentiable ℂ (Ł χ ψ) := by
  exact Ò.mul (Ø χ ψ ό ϋ ϊ) |>.add
    (ã _ _
      (Ø χ ψ ό ϋ ϊ))
lemma ū {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : s ≠ 1) :
    Ł χ ψ s =
      riemannZeta s * Ŕ χ ψ s - ļ χ ψ / (s - 1) := by
  rw [Ł, Ä _ ϊ,
    ŀ2, Ã ϊ]
  field_simp [sub_ne_zero.mpr ϊ]
  ring
lemma ø :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (χ : Ā N) (ψ : Ā M),
        χ ≠ 1 → ψ ≠ 1 → ą χ ψ ≠ 1 →
          ∀ {s : ℂ}, s ∈ Ŝ →
            ‖Ł χ ψ s‖ ≤ C * ((N : ℝ) * (M : ℝ)) ^ K := by
  obtain ⟨ϊ, ϋ, ώ⟩ := ļ1
  refine ⟨(ϊ + 2) * Ņ,
    mul_pos (by linarith) Ô, 4, ?_⟩
  intro N M ϔ ϕ ϒ χ ψ ϗ ϖ ύ s ϓ
  have Ϙ := Ŀ1 χ ψ ϗ ϖ ύ ϓ
  have ϐ := Ľ0 χ ψ ϗ ϖ ύ
  have Ϗ := š ϓ
  have ό : 0 < ‖s - 1‖ := Ĳ (by norm_num) Ϗ
  have ϑ : ‖s - 1‖⁻¹ ≤ 2 := by
    have : 1 * ‖s - 1‖⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ ό]
      linarith
    simpa using this
  rw [ū χ ψ (å ϓ)]
  calc
    ‖riemannZeta s * Ŕ χ ψ s - ļ χ ψ / (s - 1)‖
        ≤ ‖riemannZeta s * Ŕ χ ψ s‖ +
          ‖ļ χ ψ / (s - 1)‖ := Ī _ _
    _ = ‖riemannZeta s‖ * ‖Ŕ χ ψ s‖ +
          ‖ļ χ ψ‖ * ‖s - 1‖⁻¹ := by
      rw [ē, ī, ė]
    _ ≤ ϊ * (Ņ * ((N : ℝ) * (M : ℝ)) ^ 4) +
          (Ņ * ((N : ℝ) * (M : ℝ)) ^ 4) * 2 := by
      apply add_le_add
      · exact Ġ (ώ s ϓ) Ϙ (Ĕ _) ϋ.le
      · exact Ġ ϐ ϑ (inv_nonneg.mpr (Ĕ _))
          (ĕ Ô.le (pow_nonneg (by positivity) _))
    _ = ((ϊ + 2) * Ņ) * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      ring
def ŋ (f : ℂ → ℂ) (c : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f c / (n.factorial : ℂ)

lemma ľ0 {f : ℂ → ℂ} {c : ℂ} {R C : ℝ}
    (n : ℕ) (ύ : 0 < R) (ό : Differentiable ℂ f)
    (ώ : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ C) :
    ‖ŋ f c n‖ ≤ C / R ^ n := by
  have ϊ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n ύ ό.diffContOnCl ώ
  have ϋ : 0 < (n.factorial : ℝ) := by positivity
  rw [ŋ, ī]
  simp only [norm_natCast]
  calc
    ‖iteratedDeriv n f c‖ / n.factorial ≤
        (n.factorial * C / R ^ n) / n.factorial :=
      (div_le_div_iff_of_pos_right ϋ).2 ϊ
    _ = C / R ^ n := by
      field_simp [Nat.factorial_ne_zero]
def ŀ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * ŋ
    (Ł χ ψ) 2 m

lemma ļ6 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (m : ℕ) :
    ‖ŀ χ ψ m‖ =
      ‖ŋ
        (Ł χ ψ) 2 m‖ := by
  rw [ŀ, ē, norm_pow, norm_neg]
  have ϊ : ‖(1 : ℂ)‖ = 1 := by
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  rw [ϊ, one_pow, one_mul]
lemma É
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    (ώ : χ ≠ 1) (ύ : ψ ≠ 1) (ό : ą χ ψ ≠ 1)
    {C : ℝ} {K : ℕ}
    (ϊ : ∀ {s : ℂ}, s ∈ Ŝ →
      ‖Ł χ ψ s‖ ≤ C * ((N : ℝ) * (M : ℝ)) ^ K)
    (m : ℕ) :
    ‖ŀ χ ψ m‖ ≤
      C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
  rw [ļ6]
  have ϋ := ľ0
    m (by norm_num : (0 : ℝ) < 3 / 2)
    (Ÿ χ ψ ώ ύ ό)
    (λ z hz ↦ ϊ hz)
  calc
    ‖ŋ
        (Ł χ ψ) 2 m‖
        ≤ (C * ((N : ℝ) * (M : ℝ)) ^ K) / (3 / 2 : ℝ) ^ m := ϋ
    _ = C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
      rw [ė, ← inv_pow]
      norm_num
lemma Î :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (χ : Ā N) (ψ : Ā M),
        χ ≠ 1 → ψ ≠ 1 → ą χ ψ ≠ 1 →
          ∀ m : ℕ, ‖ŀ χ ψ m‖ ≤
            C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
  obtain ⟨C, ϑ, K, ϊ⟩ := ø
  refine ⟨C, ϑ, K, ?_⟩
  intro N M ύ ώ ό χ ψ ϐ Ϗ ϋ m
  exact É χ ψ ϐ Ϗ ϋ
    (ϊ χ ψ ϐ Ϗ ϋ) m
lemma ļ0 {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (Ϗ : ϋ ≠ 1) (ό : ϊ ≠ 1)
    (ώ : ą ϋ ϊ ≠ 1) (s : ℂ) :
    HasSum (λ m : ℕ ↦ ŀ ϋ ϊ m * (2 - s) ^ m)
      (Ł ϋ ϊ s) := by
  have h := Complex.hasSum_taylorSeries_of_entire
    (Ÿ ϋ ϊ Ϗ ό ώ) 2 s
  refine HasSum.congr_fun h (λ m ↦ ?_)
  unfold ŀ ŋ
  simp only [smul_eq_mul]
  have ύ : (s - 2) ^ m = (-1 : ℂ) ^ m * (2 - s) ^ m := by
    rw [show s - 2 = -(2 - s) by ring, neg_pow]
  rw [ύ]
  field_simp [Nat.factorial_ne_zero]
def ň {N M : ℕ}
    (ϋ : Ā N) (ϊ : Ā M) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * ŋ
    (LSeries (Ŀ ϋ ϊ)) 2 m
lemma Ó {N M : ℕ}
    (ό : Ā N) (ϋ : Ā M)
    (ϐ : ό ^ 2 = 1) (Ϗ : ϋ ^ 2 = 1) (m : ℕ) :
    0 ≤ ň ό ϋ m := by
  have ώ : LSeriesSummable (Ŀ ό ϋ) (3 / 2 : ℂ) :=
    Ų ό ϋ (by norm_num)
  have ϑ : LSeries.abscissaOfAbsConv (Ŀ ό ϋ) < (2 : ℝ) :=
    ώ.abscissaOfAbsConv_le.trans_lt (by norm_num)
  have ύ := LSeries.iteratedDeriv_alternating
    (Ê ό ϋ ϐ Ϗ) ϑ m
  have ϊ : (0 : ℂ) ≤ m.factorial := by positivity
  simpa [ň,
    ŋ, mul_div_assoc] using
      div_nonneg ύ ϊ
lemma ð {N M : ℕ}
    (ϋ : Ā N) (ϊ : Ā M)
    (ώ : ϋ ^ 2 = 1) (ύ : ϊ ^ 2 = 1) :
    (1 : ℂ) ≤ ň ϋ ϊ 0 := by
  rw [ň,
    ŋ]
  simp only [pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [LSeries]
  have ό : Summable (LSeries.term (Ŀ ϋ ϊ) 2) :=
    Ų ϋ ϊ (by norm_num)
  calc
    (1 : ℂ) = ∑ n ∈ {1}, LSeries.term (Ŀ ϋ ϊ) 2 n := by
      simp [LSeries.term_def, ļ4]
    _ ≤ ∑' n, LSeries.term (Ŀ ϋ ϊ) 2 n :=
      ό.sum_le_tsum {1} λ n _ ↦
        LSeries.term_nonneg (Ê ϋ ϊ ώ ύ n) 2
lemma ľ4 (ϊ : ℂ) (m : ℕ) :
    (-1 : ℂ) ^ m * ŋ
      (λ s : ℂ ↦ ϊ / (s - 1)) 2 m = ϊ := by
  rw [ŋ,
    show (λ s : ℂ ↦ ϊ / (s - 1)) = λ s : ℂ ↦ ϊ * (s - 1)⁻¹ by
      funext s
      rw [ė],
    iteratedDeriv_const_mul_field]
  simp only [iteratedDeriv_eq_iterate]
  have ό : deriv^[m] (λ s : ℂ ↦ (s - 1)⁻¹) 2 =
      (-1 : ℂ) ^ m * m.factorial := by
    have h := congrFun (iter_deriv_inv_linear_sub m (1 : ℂ) 1) 2
    norm_num at h
    simpa using h
  rw [ό]
  field_simp [Nat.factorial_ne_zero]
  have ϋ : (((-1 : ℂ) ^ m) ^ 2) = 1 := by
    rw [← pow_mul]
    simp
  rw [ϋ, one_mul]
lemma ť {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (ϖ : ϋ ≠ 1) (ϔ : ϊ ≠ 1)
    (ϕ : ą ϋ ϊ ≠ 1) (m : ℕ) :
    ň ϋ ϊ m =
      ŀ ϋ ϊ m + ļ ϋ ϊ := by
  let ό : Set ℂ := {s | 1 < s.re}
  have ϒ : IsOpen ό := isOpen_lt continuous_const Complex.continuous_re
  have ϓ : (2 : ℂ) ∈ ό := by norm_num [ό]
  have heq : ό.EqOn (LSeries (Ŀ ϋ ϊ))
      (λ s ↦ Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1)) := by
    intro s ϗ
    have ϐ : s ≠ 1 := by
      intro h
      subst s
      norm_num [ό] at ϗ
    rw [ľ2 ϋ ϊ ϗ]
    change _ = Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1)
    rw [ū ϋ ϊ ϐ]
    rw [Ŕ]
    ring
  have ώ := heq.iteratedDeriv_of_isOpen ϒ m ϓ
  have Ϗ : ContDiffAt ℂ m (Ł ϋ ϊ) 2 :=
    (Ÿ ϋ ϊ ϖ ϔ ϕ).contDiff.contDiffAt
  have ϑ : ContDiffAt ℂ m
      (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 := by
    fun_prop (disch := norm_num)
  change iteratedDeriv m (LSeries (Ŀ ϋ ϊ)) 2 =
    iteratedDeriv m
      (Ł ϋ ϊ +
        λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 at ώ
  rw [iteratedDeriv_add Ϗ ϑ] at ώ
  rw [ň, ŀ,
    ŋ,
    ŋ, ώ]
  calc
    (-1 : ℂ) ^ m *
          ((iteratedDeriv m (Ł ϋ ϊ) 2 +
            iteratedDeriv m (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2) /
            (m.factorial : ℂ)) =
        (-1 : ℂ) ^ m *
            (iteratedDeriv m (Ł ϋ ϊ) 2 / (m.factorial : ℂ)) +
          (-1 : ℂ) ^ m *
            (iteratedDeriv m (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 /
              (m.factorial : ℂ)) := by ring
    _ = (-1 : ℂ) ^ m *
          (iteratedDeriv m (Ł ϋ ϊ) 2 / (m.factorial : ℂ)) +
        ļ ϋ ϊ := by
      have ύ := ľ4 (ļ ϋ ϊ) m
      rw [ŋ] at ύ
      rw [ύ]
def ũ {N M : ℕ}
    (ό : Ā N) (ϋ : Ā M)
    (ϊ : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ ę ϊ, ň ό ϋ m * (t : ℂ) ^ m
lemma ļ5 {N M : ℕ}
    (ώ : Ā N) (ύ : Ā M)
    (ϋ : ώ ^ 2 = 1) (ϊ : ύ ^ 2 = 1)
    {ό : ℕ} (Ϗ : 0 < ό) {t : ℝ} (ϐ : 0 ≤ t) :
    (1 : ℂ) ≤ ũ ώ ύ ό t := by
  calc
    (1 : ℂ) ≤ ň ώ ύ 0 :=
      ð ώ ύ ϋ ϊ
    _ = ň ώ ύ 0 * (t : ℂ) ^ 0 := by simp
    _ ≤ ∑ m ∈ ę ό,
        ň ώ ύ m * (t : ℂ) ^ m := by
      exact Finset.single_le_sum
        (λ m _ ↦ ĕ
          (Ó ώ ύ ϋ ϊ m)
          (pow_nonneg (by exact_mod_cast ϐ) m))
        (Finset.mem_range.mpr Ϗ)
lemma Þ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϋ : Ā M)
    (Ϗ : ό ≠ 1) (ύ : ϋ ≠ 1)
    (ώ : ą ό ϋ ≠ 1)
    (ϊ : ℕ) (t : ℝ) :
    (∑ m ∈ ę ϊ,
        ŀ ό ϋ m * (t : ℂ) ^ m) =
      ũ ό ϋ ϊ t -
        ļ ό ϋ * ∑ m ∈ ę ϊ, (t : ℂ) ^ m := by
  rw [ũ]
  simp_rw [ť ό ϋ Ϗ ύ ώ]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  ring
def Ū
    (a : ℕ → ℂ) (ϊ : ℕ) (t : ℝ) : ℂ :=
  ∑' k : ℕ, a (ϊ + k) * (t : ℂ) ^ (ϊ + k)
lemma ļ2
    (a : ℕ → ℂ) {A t : ℝ} (ϊ : ℕ)
    (ϑ : 0 ≤ A) (ώ : 0 ≤ t) (ϐ : t ≤ 9 / 8)
    (Ϗ : ∀ m, ‖a m‖ ≤ A * (2 / 3 : ℝ) ^ m) :
    ‖Ū a ϊ t‖ ≤
      4 * A * (3 / 4 : ℝ) ^ ϊ := by
  have ό (k : ℕ) :
      ‖a (ϊ + k) * (t : ℂ) ^ (ϊ + k)‖ ≤
        A * (3 / 4 : ℝ) ^ (ϊ + k) := by
    rw [ē, norm_pow, Ĭ, Ē, Ę ώ]
    calc
      ‖a (ϊ + k)‖ * t ^ (ϊ + k) ≤
          (A * (2 / 3 : ℝ) ^ (ϊ + k)) * t ^ (ϊ + k) :=
        Ą (Ϗ _) (pow_nonneg ώ _)
      _ = A * ((2 / 3 : ℝ) * t) ^ (ϊ + k) := by
        rw [mul_assoc, mul_pow]
      _ ≤ A * (3 / 4 : ℝ) ^ (ϊ + k) := by
        gcongr
        nlinarith
  have ύ : HasSum (λ k : ℕ ↦ (3 / 4 : ℝ) ^ k) 4 := by
    have h := hasSum_geometric_of_norm_lt_one (ξ := (3 / 4 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have ϋ : HasSum (λ k : ℕ ↦ A * (3 / 4 : ℝ) ^ (ϊ + k))
      (4 * A * (3 / 4 : ℝ) ^ ϊ) := by
    have h := ύ.mul_left (A * (3 / 4 : ℝ) ^ ϊ)
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using h
  exact tsum_of_norm_bounded ϋ ό
def Ň {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M) (s : ℂ) : ℂ :=
  riemannZeta s * Ŕ ϋ ϊ s
lemma â {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    {s : ℂ} (ό : s ≠ 1) :
    Ň ϋ ϊ s =
      Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1) := by
  rw [ū ϋ ϊ ό]
  unfold Ň
  ring
lemma û {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ώ : Ā N) (ύ : Ā M)
    (ϕ : ώ ≠ 1) (ϓ : ύ ≠ 1)
    (ϔ : ą ώ ύ ≠ 1)
    (ϋ : ℕ) {ϊ : ℝ} (ϒ : 0 < ϊ) :
    Ň ώ ύ (1 - ϊ) =
      ũ ώ ύ ϋ (1 + ϊ) +
        Ū (ŀ ώ ύ) ϋ (1 + ϊ) -
          ļ ώ ύ * ((1 + ϊ : ℝ) : ℂ) ^ ϋ / ϊ := by
  let s : ℂ := (1 - ϊ : ℝ)
  let t : ℝ := 1 + ϊ
  have Ϛ : s ≠ 1 := by
    intro h
    have Ϗ := congrArg Complex.re h
    dsimp [s] at Ϗ
    norm_num at Ϗ
    linarith
  have ό := ļ0 ώ ύ ϕ ϓ ϔ s
  have ϑ : Ł ώ ύ s =
      (∑ m ∈ ę ϋ, ŀ ώ ύ m * (t : ℂ) ^ m) +
        Ū (ŀ ώ ύ) ϋ t := by
    have ϐ := ό.summable.sum_add_tsum_nat_add ϋ
    rw [ό.tsum_eq] at ϐ
    have Ϙ : (2 - s : ℂ) = t := by
      dsimp [s, t]
      push_cast
      ring
    rw [Ϙ] at ϐ
    simpa only [Ū, Nat.add_comm] using ϐ.symm
  have ϗ : (1 : ℂ) - ϊ = s := by
    dsimp [s]
    push_cast
    rfl
  have ϖ : 1 + ϊ = t := rfl
  rw [ϗ, ϖ]
  rw [â ώ ύ Ϛ, ϑ]
  rw [Þ ώ ύ ϕ ϓ ϔ]
  have ϙ : (t : ℂ) ≠ 1 := by
    intro h
    have Ϗ := congrArg Complex.re h
    dsimp [t] at Ϗ
    norm_num at Ϗ
    linarith
  rw [geom_sum_eq ϙ]
  dsimp [s, t]
  push_cast
  field_simp [Ĥ ϒ.ne']
  ring
lemma õ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϓ : ύ ^ 2 = 1) (ϒ : ό ^ 2 = 1)
    (ϟ : ύ ≠ 1) (ϝ : ό ≠ 1)
    (Ϟ : ą ύ ό ≠ 1)
    {A ϋ : ℝ} (ϡ : 0 ≤ A) (ϙ : 0 < ϋ) (ϛ : ϋ ≤ 1 / 8)
    {ϊ : ℕ} (ϖ : 0 < ϊ)
    (Ϛ : ∀ m, ‖ŀ ύ ό m‖ ≤ A * (2 / 3 : ℝ) ^ m) :
    1 - (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ -
        4 * A * (3 / 4 : ℝ) ^ ϊ ≤
      (Ň ύ ό (1 - ϋ)).re := by
  let partialSum := ũ ύ ό ϊ (1 + ϋ)
  let tail := Ū (ŀ ύ ό) ϊ (1 + ϋ)
  have ώ : (1 : ℂ) ≤ partialSum :=
    ļ5 ύ ό ϓ ϒ ϖ (by linarith)
  have Ϝ : 1 ≤ partialSum.re := (Complex.le_def.mp ώ).1
  have ϔ : ‖tail‖ ≤ 4 * A * (3 / 4 : ℝ) ^ ϊ :=
    ļ2 (ŀ ύ ό) ϊ ϡ
      (by linarith) (by linarith) Ϛ
  have Ϡ : -(4 * A * (3 / 4 : ℝ) ^ ϊ) ≤ tail.re := by
    exact (neg_le_neg ϔ).trans ((abs_le.mp (Complex.abs_re_le_norm tail)).1)
  have ϑ := congrArg Complex.re
    (û ύ ό ϟ ϝ Ϟ ϊ ϙ)
  have ϐ : (((1 + ϋ : ℝ) : ℂ) ^ ϊ) =
      (((1 + ϋ) ^ ϊ : ℝ) : ℂ) := by
    norm_cast
  have Ϗ : (1 : ℂ) + ϋ = ((1 + ϋ : ℝ) : ℂ) := by
    push_cast
    rfl
  have ϗ : ((1 + (ϋ : ℂ)) ^ ϊ).re = (1 + ϋ) ^ ϊ := by
    rw [Ϗ, ϐ]
    rfl
  have Ϙ : ((1 + (ϋ : ℂ)) ^ ϊ).im = 0 := by
    rw [Ϗ, ϐ]
    rfl
  have ϕ :
      (ļ ύ ό * (((1 + ϋ : ℝ) : ℂ) ^ ϊ) / ϋ).re =
        (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ := by
    simp
    rw [ϗ, Ϙ]
    ring
  rw [Complex.sub_re, Complex.add_re, ϕ] at ϑ
  change (Ň ύ ό (1 - ϋ)).re =
      partialSum.re + tail.re -
        (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ at ϑ
  linarith
lemma Û {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (ύ : ϋ ^ 2 = 1) (ό : ϊ ^ 2 = 1)
    (ϕ : ϋ ≠ 1) (ϓ : ϊ ≠ 1)
    (ϔ : ą ϋ ϊ ≠ 1) :
    0 ≤ ļ ϋ ϊ := by
  obtain ⟨C, _hC, K, ϒ⟩ := Î
  let A : ℝ := C * ((N : ℝ) * (M : ℝ)) ^ K
  have ώ : Tendsto (λ m ↦ ŀ ϋ ϊ m)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (λ m ↦ Ĕ (ŀ ϋ ϊ m))
      (λ m ↦ ϒ ϋ ϊ ϕ ϓ ϔ m) ?_
    have ϗ := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(2 / 3 : ℝ)‖ < 1 by norm_num)
    have ϑ : Tendsto (λ _ : ℕ ↦ A) atTop (𝓝 A) := tendsto_const_nhds
    have Ϗ := ϑ.mul ϗ
    simpa [A] using Ϗ
  have ϐ : Tendsto (λ m ↦ ň ϋ ϊ m)
      atTop (𝓝 (ļ ϋ ϊ)) := by
    have ϖ : (λ m ↦ ň ϋ ϊ m) =
        λ m ↦ ŀ ϋ ϊ m + ļ ϋ ϊ := by
      funext m
      exact ť ϋ ϊ ϕ ϓ ϔ m
    rw [ϖ]
    simpa using ώ.add_const (ļ ϋ ϊ)
  exact ge_of_tendsto ϐ <| Ĝ λ m ↦
    Ó ϋ ϊ ύ ό m
def ŉ (B Q : ℝ) (K : ℕ) : ℕ :=
  ⌈4 * Ă (B * Q ^ K)⌉₊ + 1

lemma Ŀ3 {B Q : ℝ} {K : ℕ}
    (ύ : 1 ≤ B) (ϐ : 1 ≤ Q) :
    4 * Ă (B * Q ^ K) < ŉ B Q K := by
  have ό : 0 ≤ B := Į ύ
  have ϋ : 1 ≤ Q ^ K := one_le_pow₀ ϐ
  have Ϗ : 1 ≤ B * Q ^ K :=
    ύ.trans (by simpa only [mul_one] using ă ϋ ό)
  have ώ : 0 ≤ 4 * Ă (B * Q ^ K) :=
    ĕ (by norm_num) (Đ Ϗ)
  unfold ŉ
  rw [Nat.cast_add, Nat.cast_one]
  have ϊ := Nat.le_ceil (4 * Ă (B * Q ^ K))
  exact ϊ.trans_lt (lt_add_one _)
lemma Ŀ2 {B Q : ℝ} {K : ℕ}
    (ύ : 1 ≤ B) (Ϗ : 1 ≤ Q) :
    (ŉ B Q K : ℝ) <
      4 * Ă (B * Q ^ K) + 2 := by
  have ό : 0 ≤ B := Į ύ
  have ϊ : 1 ≤ Q ^ K := one_le_pow₀ Ϗ
  have ώ : 1 ≤ B * Q ^ K :=
    ύ.trans (by simpa only [mul_one] using ă ϊ ό)
  have ϋ : 0 ≤ 4 * Ă (B * Q ^ K) :=
    ĕ (by norm_num) (Đ ώ)
  unfold ŉ
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one ϋ]
lemma Ŀ7 {B Q ϊ : ℝ} {K : ℕ}
    (Ϛ : 1 ≤ B) (Ϝ : 1 ≤ Q) (ώ : 0 ≤ ϊ) (ϛ : ϊ ≤ 1 / 8) :
    (1 + ϊ) ^ ŉ B Q K ≤
      Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by
  let ϋ := ŉ B Q K
  let X := B * Q ^ K
  have ϝ : 0 ≤ B := Į Ϛ
  have ϐ : 0 ≤ Q := Į Ϝ
  have ϖ : 0 < Q := ĭ Ϝ
  have ϕ : 0 < X := mul_pos (ĭ Ϛ) (pow_pos ϖ K)
  have Ϗ := Ŀ2 (K := K) Ϛ Ϝ
  have Ϙ : (ϋ : ℝ) * ϊ ≤
      (4 * Ă X + 2) * ϊ :=
    Ą Ϗ.le ώ
  have ό : (ϋ : ℝ) * ϊ ≤ 4 * ϊ * Ă X + 2 := by
    calc
      (ϋ : ℝ) * ϊ ≤ (4 * Ă X + 2) * ϊ := Ϙ
      _ ≤ 4 * ϊ * Ă X + 2 := by nlinarith
  have ϔ : 1 + ϊ ≤ Real.exp ϊ := by
    simpa only [add_comm] using Real.add_one_le_exp ϊ
  have ϑ : 0 ≤ 1 + ϊ := by linarith
  have ϗ : (1 + ϊ) ^ ϋ ≤ (Real.exp ϊ) ^ ϋ := by
    exact pow_le_pow_left₀ ϑ ϔ ϋ
  calc
    (1 + ϊ) ^ ϋ ≤ (Real.exp ϊ) ^ ϋ := ϗ
    _ = Real.exp ((ϋ : ℝ) * ϊ) := by
      rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (4 * ϊ * Ă X + 2) := Real.exp_le_exp.mpr ό
    _ = Real.exp 2 * X ^ (4 * ϊ) := by
      rw [Real.exp_add, Real.rpow_def_of_pos ϕ]
      have ϙ : 4 * ϊ * Ă X = Ă X * (4 * ϊ) := by ring
      rw [ϙ]
      ring
    _ ≤ Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by
      have ϓ : B ^ (4 * ϊ) ≤ B := by
        simpa only [Real.rpow_one] using
          Č Ϛ (by nlinarith : 4 * ϊ ≤ 1)
      have ϒ : (Q ^ K) ^ (4 * ϊ) = Q ^ ((4 * K : ℝ) * ϊ) := by
        calc
          (Q ^ K) ^ (4 * ϊ) = (Q ^ (4 * ϊ)) ^ K :=
            (Real.rpow_pow_comm ϐ (4 * ϊ) K).symm
          _ = Q ^ ((4 * ϊ) * K) :=
            (Real.rpow_mul_natCast ϐ (4 * ϊ) K).symm
          _ = Q ^ ((4 * K : ℝ) * ϊ) := by
            congr 1
            ring
      dsimp [X]
      rw [Real.mul_rpow ϝ (pow_nonneg ϐ K), ϒ]
      have ύ : 0 ≤ Q ^ ((4 * K : ℝ) * ϊ) := Ď ϐ _
      calc
        Real.exp 2 * (B ^ (4 * ϊ) * Q ^ ((4 * K : ℝ) * ϊ)) ≤
            Real.exp 2 * (B * Q ^ ((4 * K : ℝ) * ϊ)) :=
          ă
            (Ą ϓ ύ) (Real.exp_nonneg 2)
        _ = Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by ring
lemma Ŀ0 {A B Q : ℝ} {K : ℕ}
    (Ϙ : 0 ≤ A) (ϗ : 1 ≤ B) (ϙ : 8 * A ≤ B) (ϖ : 1 ≤ Q) :
    4 * A * Q ^ K * (3 / 4 : ℝ) ^ ŉ B Q K < 1 / 2 := by
  let ϊ := ŉ B Q K
  let X := B * Q ^ K
  have ώ : 0 < B := ĭ ϗ
  have ϒ : 0 < Q := ĭ ϖ
  have ϋ : 0 < Q ^ K := pow_pos ϒ K
  have ϑ : 0 < X := mul_pos ώ ϋ
  have ϐ : Ă (3 / 4 : ℝ) ≤ -1 / 4 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (3 / 4 : ℝ) by norm_num)
    norm_num at h ⊢
    exact h
  have ϕ : 4 * Ă X < (ϊ : ℝ) := by
    exact Ŀ3 ϗ ϖ
  have ύ : 0 ≤ (ϊ : ℝ) := by positivity
  have ό : Ă (3 / 4 : ℝ) * (ϊ : ℝ) < -Ă X := by
    calc
      Ă (3 / 4 : ℝ) * (ϊ : ℝ) ≤
          (-1 / 4 : ℝ) * (ϊ : ℝ) :=
        Ą ϐ ύ
      _ < -Ă X := by nlinarith
  have ϔ : (3 / 4 : ℝ) ^ ϊ < 1 / X := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    have h := Real.exp_lt_exp.mpr ό
    rw [Real.exp_neg, Real.exp_log ϑ] at h
    simpa only [inv_eq_one_div] using h
  rcases Ϙ.eq_or_lt with rfl | ϓ
  · norm_num
  · have Ϗ : 0 < 4 * A * Q ^ K := mul_pos (mul_pos (by norm_num) ϓ) ϋ
    calc
      4 * A * Q ^ K * (3 / 4 : ℝ) ^ ϊ <
          4 * A * Q ^ K * (1 / X) := mul_lt_mul_of_pos_left ϔ Ϗ
      _ = 4 * A / B := by
        dsimp [X]
        field_simp
      _ ≤ 1 / 2 := by
        rw [div_le_iff₀ ώ]
        nlinarith
lemma Ŀ5 {A B Q ϊ : ℝ} {K : ℕ}
    (ϐ : 0 ≤ A) (Ϗ : 1 ≤ B) (ύ : 8 * A ≤ B) (ώ : 1 ≤ Q)
    (ϋ : 0 ≤ ϊ) (ό : ϊ ≤ 1 / 8) :
    4 * A * Q ^ K * (3 / 4 : ℝ) ^ ŉ B Q K < 1 / 2 ∧
      (1 + ϊ) ^ ŉ B Q K ≤
        Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) :=
  ⟨Ŀ0 ϐ Ϗ ύ ώ,
    Ŀ7 Ϗ ώ ϋ ό⟩
lemma à {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϑ : ύ ^ 2 = 1) (ϐ : ό ^ 2 = 1)
    (Ϝ : ύ ≠ 1) (Ϛ : ό ≠ 1)
    (ϛ : ą ύ ό ≠ 1)
    {C B Q ϊ : ℝ} {K : ℕ}
    (Ϣ : 0 < C) (ϣ : 1 ≤ B) (Ϟ : 8 * C ≤ B) (ϡ : 1 ≤ Q)
    (ϓ : 0 < ϊ) (Ϗ : ϊ ≤ 1 / 8)
    (ϙ : ∀ m, ‖ŀ ύ ό m‖ ≤
      C * Q ^ K * (2 / 3 : ℝ) ^ m)
    (Ϙ : 2 * (Real.exp 2 * B) * (ļ ύ ό).re *
      Q ^ ((4 * K : ℝ) * ϊ) < ϊ) :
    0 < (Ň ύ ό (1 - ϊ)).re := by
  let ϋ := ŉ B Q K
  have ϗ : 0 < ϋ := by
    dsimp [ϋ, ŉ]
    omega
  have ϖ := Û ύ ό ϑ ϐ Ϝ Ϛ ϛ
  have ϕ : 0 ≤ (ļ ύ ό).re :=
    (Complex.le_def.mp ϖ).1
  have ώ := Ŀ5 (K := K)
    Ϣ.le ϣ Ϟ ϡ ϓ.le Ϗ
  have ϟ : 4 * (C * Q ^ K) * (3 / 4 : ℝ) ^ ϋ < 1 / 2 := by
    simpa only [mul_assoc] using ώ.1
  have ϔ : (1 + ϊ) ^ ϋ ≤
      Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := ώ.2
  have ϒ :
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ ≤
        (ļ ύ ό).re *
          (Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ)) :=
    ă ϔ ϕ
  have Ϡ :
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ / ϊ < 1 / 2 := by
    calc
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ / ϊ ≤
          (ļ ύ ό).re *
            (Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ)) / ϊ :=
        Ķ ϒ ϓ.le
      _ < 1 / 2 := by
        rw [div_lt_iff₀ ϓ]
        ring_nf at Ϙ ⊢
        linarith
  have ϝ := õ ύ ό ϑ ϐ
    Ϝ Ϛ ϛ (ĕ Ϣ.le (pow_nonneg (Į ϡ) K))
    ϓ Ϗ ϗ ϙ
  linarith
lemma ŀ5 :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (ύ : Ā N) (ό : Ā M),
        ύ ^ 2 = 1 → ό ^ 2 = 1 → ύ ≠ 1 → ό ≠ 1 →
          ą ύ ό ≠ 1 →
          ∀ s : ℝ, 7 / 8 ≤ s → s < 1 →
            C * ‖ļ ύ ό‖ <
              (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) →
              0 < (Ň ύ ό s).re := by
  obtain ⟨C0, Ϥ, K, ϝ⟩ := Î
  let B : ℝ := max 1 (8 * C0)
  have Ϩ : 1 ≤ B := le_max_left _ _
  have Ϡ : 8 * C0 ≤ B := le_max_right _ _
  have ϟ : 0 < B := ĭ Ϩ
  refine ⟨2 * (Real.exp 2 * B), mul_pos (by norm_num) (mul_pos (Real.exp_pos 2) ϟ),
    4 * K, ?_⟩
  intro N M ϥ Ϧ ϡ ύ ό Ϗ ώ ϗ ϕ ϖ s Ϣ ϙ ϛ
  let Q : ℝ := (N : ℝ) * (M : ℝ)
  let ϊ : ℝ := 1 - s
  have Ϝ : 0 < ϊ := sub_pos.mpr ϙ
  have ϒ : ϊ ≤ 1 / 8 := by
    dsimp [ϊ]
    linarith
  have ϩ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have Ϫ : (1 : ℝ) ≤ M := by exact_mod_cast Ė M
  have ϧ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith [Ġ ϩ Ϫ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ N)]
  have Ϙ : 0 < Q := ĭ ϧ
  have ϣ : 0 ≤ Q := Ϙ.le
  have ϔ := Û ύ ό Ϗ ώ ϗ ϕ ϖ
  have ϋ := Complex.le_def.mp ϔ
  have ϑ : ‖ļ ύ ό‖ =
      (ļ ύ ό).re := by
    have Ϟ := Complex.abs_re_eq_norm.mpr ϋ.2.symm
    rw [Ę ϋ.1] at Ϟ
    exact Ϟ.symm
  have ϐ :
      2 * (Real.exp 2 * B) * (ļ ύ ό).re *
        Q ^ ((4 * K : ℝ) * ϊ) < ϊ := by
    have hsmall' : 2 * (Real.exp 2 * B) * (ļ ύ ό).re <
        ϊ * Q ^ (-((4 * K : ℝ) * ϊ)) := by
      simpa [Q, ϊ, ϑ] using ϛ
    have Ϛ : 0 < Q ^ ((4 * K : ℝ) * ϊ) := ċ Ϙ _
    calc
      2 * (Real.exp 2 * B) * (ļ ύ ό).re *
          Q ^ ((4 * K : ℝ) * ϊ) <
        (ϊ * Q ^ (-((4 * K : ℝ) * ϊ))) *
          Q ^ ((4 * K : ℝ) * ϊ) :=
        mul_lt_mul_of_pos_right hsmall' Ϛ
      _ = ϊ := by
        rw [Real.rpow_neg ϣ]
        field_simp
  have ϓ := à ύ ό Ϗ ώ
    ϗ ϕ ϖ Ϥ Ϩ Ϡ ϧ Ϝ ϒ
    (λ m ↦ by simpa [Q, mul_assoc] using ϝ ύ ό ϗ ϕ ϖ m) ϐ
  simpa [ϊ] using ϓ
def Á (C : ℝ) (D : ℕ) : Prop :=
  0 < C ∧
    ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
      (chi : Ā N) (psi : Ā M),
      chi ^ 2 = 1 → psi ^ 2 = 1 → chi ≠ 1 → psi ≠ 1 →
        ą chi psi ≠ 1 →
        ∀ s : ℝ, 7 / 8 ≤ s → s < 1 →
          C * ‖ļ chi psi‖ <
            (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) →
            0 < (Ň chi psi s).re

lemma Ľ6 :
    ∃ C : ℝ, ∃ D : ℕ, Á C D := by
  obtain ⟨C, ϋ, D, ϊ⟩ := ŀ5
  exact ⟨C, D, ϋ, ϊ⟩
lemma ì {C : ℝ} {D : ℕ}
    (ϑ : Á C D)
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1)
    (ϕ : ύ ≠ 1) (ϓ : ό ≠ 1)
    (ϔ : ą ύ ό ≠ 1)
    {s : ℝ} (Ϗ : 7 / 8 ≤ s) (ώ : s < 1)
    (ϖ : (Ň ύ ό s).re ≤ 0) :
    (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) ≤
      C * ‖ļ ύ ό‖ := by
  apply le_of_not_gt
  intro ϐ
  have ϒ := ϑ.2 ύ ό ϋ ϊ ϕ ϓ ϔ
    s Ϗ ώ ϐ
  linarith
lemma ü {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϊ : Ā M)
    (ϑ : ό ≠ 1) (ϐ : ą ό ϊ ≠ 1) :
    ‖ļ ό ϊ‖ ≤
      ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ϊ.LFunction 1‖ := by
  have ώ := æ ό ϑ
  have ύ := æ (ą ό ϊ) ϐ
  have ϒ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have Ϗ : 0 ≤ 1 + Ă N := by linarith [Đ ϒ]
  have ϋ : 0 ≤
      (ł * (1 + Ă N)) * ‖ϊ.LFunction 1‖ :=
    ĕ (ĕ ų.le Ϗ) (Ĕ _)
  rw [ļ, ē, ē]
  calc
    ‖ό.LFunction 1‖ * ‖ϊ.LFunction 1‖ *
        ‖(ą ό ϊ).LFunction 1‖ ≤
      (ł * (1 + Ă N)) *
        ‖ϊ.LFunction 1‖ *
          (ł * (1 + Ă (N.lcm M))) := by
      exact Ġ (Ą ώ (Ĕ _)) ύ
        (Ĕ _) ϋ
    _ = ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ϊ.LFunction 1‖ := by ring
lemma Ŀ4 {C : ℝ} {D : ℕ}
    (ώ : Á C D)
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1)
    (ϓ : ύ ≠ 1) (ϔ : ό ≠ 1)
    (ϒ : ą ύ ό ≠ 1)
    {s : ℝ} (ϐ : 7 / 8 ≤ s) (Ϗ : s < 1)
    (ϑ : (Ň ύ ό s).re ≤ 0) :
    (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) ≤
      C * (ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ό.LFunction 1‖) := by
  exact (ì ώ ύ ό ϋ ϊ
    ϓ ϔ ϒ ϐ Ϗ ϑ).trans
      (ă (ü ύ ό ϓ ϒ)
        ώ.1.le)
def Ŗ
    (C : ℝ) (N : ℕ) (ϊ : ℝ) : ℝ :=
  C * ł ^ 2 * (1 + Ă N) * (1 + ϊ⁻¹)
lemma Ï {C ϊ : ℝ} {N : ℕ}
    (ϐ : 0 < C) (Ϗ : 0 < N) (ό : 0 < ϊ) :
    0 < Ŗ C N ϊ := by
  have ύ : (1 : ℝ) ≤ N := by exact_mod_cast Ϗ
  have ώ : 0 < 1 + Ă N := by
    linarith [Đ ύ]
  have ϋ : 0 < 1 + ϊ⁻¹ := by
    have : 0 < ϊ⁻¹ := inv_pos.mpr ό
    linarith
  unfold Ŗ
  exact mul_pos (mul_pos (mul_pos ϐ (pow_pos ų 2)) ώ)
    ϋ
def Ř
    (C ϊ s : ℝ) (N : ℕ) : ℝ :=
  ((1 - s) / Ŗ C N (ϊ / 2)) *
    (N : ℝ) ^ (-ϊ)
lemma ļ9 {C ϊ s : ℝ} {N : ℕ}
    (Ϗ : 0 < C) (ό : 0 < ϊ) (ύ : 0 < N) (ώ : s < 1) :
    0 < Ř C ϊ s N := by
  have ϋ := Ï Ϗ ύ
    (div_pos ό zero_lt_two)
  unfold Ř
  exact mul_pos (div_pos (sub_pos.mpr ώ) ϋ)
    (ċ (by exact_mod_cast ύ) (-ϊ))
lemma ľ5 {x ϊ : ℝ}
    (ώ : 1 ≤ x) (ϋ : 0 < ϊ) :
    1 + Ă x ≤ (1 + ϊ⁻¹) * x ^ ϊ := by
  have ό : 1 ≤ x ^ ϊ := by
    simpa using ķ zero_le_one ώ ϋ.le
  have ύ := Real.log_le_rpow_div (Į ώ) ϋ
  calc
    1 + Ă x ≤ x ^ ϊ + x ^ ϊ / ϊ := add_le_add ό ύ
    _ = (1 + ϊ⁻¹) * x ^ ϊ := by
      rw [ė]
      ring
lemma Ľ5 {N M : ℕ}
    (ϑ : 0 < N) (ϒ : 0 < M) {ϊ : ℝ} (ώ : 0 < ϊ) :
    1 + Ă (N.lcm M) ≤
      (1 + ϊ⁻¹) * ((N : ℝ) * (M : ℝ)) ^ ϊ := by
  have Ϗ : 0 < N * M := Nat.mul_pos ϑ ϒ
  have ό : N.lcm M ≤ N * M :=
    Nat.le_of_dvd Ϗ (Nat.lcm_dvd_mul N M)
  have ϐ : (0 : ℝ) < N.lcm M := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero ϑ.ne' ϒ.ne')
  have ύ : (N.lcm M : ℝ) ≤ (N * M : ℕ) := by
    exact_mod_cast ό
  have ϋ : (1 : ℝ) ≤ (N * M : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Ϗ.ne'
  calc
    1 + Ă (N.lcm M) ≤ 1 + Ă (N * M : ℕ) := by
      simpa [add_comm] using add_le_add_left (đ ϐ ύ) 1
    _ ≤ (1 + ϊ⁻¹) * (N * M : ℕ) ^ ϊ :=
      ľ5 ϋ ώ
    _ = (1 + ϊ⁻¹) * ((N : ℝ) * (M : ℝ)) ^ ϊ := by
      norm_num
lemma ľ9 {prefactor ό base ϊ ϋ ώ value : ℝ}
    (ϑ : 0 < prefactor) (ϔ : 0 < ό) (ϖ : 1 ≤ base)
    (Ϙ : ϊ + ϋ ≤ ώ)
    (ϒ : prefactor * base ^ (-ϊ) ≤
      ό * base ^ ϋ * value) :
    (prefactor / ό) * base ^ (-ώ) ≤ value := by
  have ύ : 0 < base := ĭ ϖ
  have ϐ : 0 < base ^ ϋ := ċ ύ ϋ
  have Ϗ : 0 < ό * base ^ ϋ := mul_pos ϔ ϐ
  have ϕ :
      (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) ≤ value := by
    rw [div_le_iff₀ Ϗ]
    simpa [mul_assoc, mul_comm, mul_left_comm] using ϒ
  have ϓ :
      (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) =
        (prefactor / ό) * base ^ (-(ϊ + ϋ)) := by
    rw [show -(ϊ + ϋ) = -ϊ + -ϋ by ring,
      ď ύ, Real.rpow_neg ύ.le]
    field_simp
    rw [← ď ύ]
    norm_num
  have ϗ : base ^ (-ώ) ≤ base ^ (-(ϊ + ϋ)) :=
    Č ϖ (by linarith)
  calc
    (prefactor / ό) * base ^ (-ώ) ≤
        (prefactor / ό) * base ^ (-(ϊ + ϋ)) :=
      ă ϗ (div_nonneg ϑ.le ϔ.le)
    _ = (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) :=
      ϓ.symm
    _ ≤ value := ϕ
lemma ļ7 (s : ℝ) : (riemannZeta s).im = 0 := by
  have ϊ := riemannZeta_conj (s : ℂ)
  have ϋ := congrArg Complex.im ϊ
  simp at ϋ
  linarith
lemma Ľ7 :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ s : ℝ, 1 - eta < s → s < 1 → (riemannZeta s).re < 0 := by
  have ώ : Tendsto (λ s : ℝ ↦ (s : ℂ))
      (nhdsWithin 1 (Iio 1)) (nhdsWithin 1 ({1}ᶜ : Set ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin] with s ϔ
      have ϑ : s ≠ 1 := ne_of_lt (Set.mem_Iio.mp ϔ)
      change (s : ℂ) ≠ 1
      exact_mod_cast ϑ
  have ό : Tendsto
      (λ s : ℝ ↦ (((s : ℂ) - 1) * riemannZeta s).re)
      (nhdsWithin 1 (Iio 1)) (nhds 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp
      (riemannZeta_residue_one.comp ώ) using 1 <;>
        simp [Function.comp_def]
  have ϊ : ∀ᶠ s : ℝ in nhdsWithin 1 (Iio 1),
      0 < (((s : ℂ) - 1) * riemannZeta s).re :=
    ό (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨eta, ϒ, ϐ⟩ := Metric.mem_nhdsWithin_iff.mp ϊ
  refine ⟨eta, ϒ, ?_⟩
  intro s ϓ ϋ
  have Ϗ : dist s 1 < eta := by
    rw [Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr ϋ.le)]
    linarith
  have ύ : 0 < (((s : ℂ) - 1) * riemannZeta s).re :=
    ϐ ⟨Ϗ, ϋ⟩
  have ϕ := ļ7 s
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
    Complex.sub_im, Complex.ofReal_im, Complex.one_im, zero_mul,
    sub_zero] at ύ
  nlinarith
lemma Ľ2 {ϊ : ℝ}
    (Ϗ : 7 / 8 ≤ ϊ) (ώ : ϊ < 1) :
    ∃ s : ℝ, ϊ ≤ s ∧ 7 / 8 ≤ s ∧ s < 1 ∧ (riemannZeta s).re < 0 := by
  obtain ⟨eta, ϒ, ϐ⟩ := Ľ7
  let s := max ϊ (1 - eta / 2)
  have ό : ϊ ≤ s := le_max_left _ _
  have ύ : 7 / 8 ≤ s := Ϗ.trans ό
  have ϋ : s < 1 := by
    apply max_lt ώ
    linarith
  have ϑ : 1 - eta < s := by
    have : 1 - eta < 1 - eta / 2 := by linarith
    exact this.trans_le (le_max_right _ _)
  exact ⟨s, ό, ύ, ϋ, ϐ s ϑ ϋ⟩
lemma Œ {s : ℝ} (ϊ : 7 / 8 ≤ s)
    (ό : s ≤ 1) : (s : ℂ) ∈ Ō := by
  rw [Ō, Metric.mem_ball, Complex.dist_eq]
  have ϋ : s - 2 ≤ 0 := by linarith
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub,
    Ĭ, Ē,
    abs_of_nonpos ϋ]
  norm_num at ϊ ⊢
  linarith
lemma ý {N : ℕ} [Ć N]
    (ό : Ā N) (ϊ : ό ^ 2 = 1)
    (k : ℕ) (s : ℝ) : (Ö ό k s).im = 0 := by
  unfold Ö H.ņ
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j Ϗ
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr ϊ j with ϋ | ύ | ώ
  · simp [ϋ]
  · rw [ύ, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ (k * N + j.val),
      ← Complex.ofReal_cpow (Nat.cast_nonneg (k * N + j.val)) (-s)]
    simp
  · rw [ώ, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ (k * N + j.val),
      ← Complex.ofReal_cpow (Nat.cast_nonneg (k * N + j.val)) (-s)]
    simp
lemma œ {N : ℕ} [Ć N]
    (ϋ : Ā N) (ϊ : ϋ ^ 2 = 1) (ό : ϋ ≠ 1)
    {s : ℝ} (ώ : (s : ℂ) ∈ Ō) :
    (ϋ.LFunction s).im = 0 := by
  have ύ : Summable (λ k : ℕ ↦ Ö ϋ k s) := by
    apply Summable.of_norm
    exact (Ë N).of_nonneg_of_le
      (λ k ↦ Ĕ _) λ k ↦ Ñ ϋ ό k ώ
  rw [Æ ϋ ό ώ]
  unfold ÿ H.ō
  rw [Complex.im_tsum ύ]
  convert tsum_zero with k
  exact ý ϋ ϊ k s
lemma ţ {N : ℕ} [Ć N]
    (ό : Ā N) (ϊ : ό ^ 2 = 1) (Ϗ : ό ≠ 1)
    {s : ℝ} (ύ : 7 / 8 ≤ s) (ϋ : s < 1)
    (ώ : ∀ t : ℝ, s ≤ t → t ≤ 1 → ό.LFunction t ≠ 0) :
    0 < (ό.LFunction s).re := by
  let f : ℝ → ℝ := λ t ↦ (ό.LFunction t).re
  have ϓ : Continuous f := by
    exact Complex.continuous_re.comp
      ((ό.differentiable_LFunction Ϗ).continuous.comp Complex.continuous_ofReal)
  have ϔ : 0 < f 1 := Ţ ό ϊ Ϗ
  by_contra hnot
  have ϖ := œ ό ϊ Ϗ
    (Œ ύ ϋ.le)
  have ϑ : f s ≠ 0 := by
    intro ϙ
    apply ώ s le_rfl ϋ.le
    apply Complex.ext
    · simpa [f] using ϙ
    · simpa using ϖ
  have ϒ : f s < 0 := lt_of_le_of_ne (le_of_not_gt hnot) ϑ
  have ϐ : 0 ∈ Icc (f s) (f 1) := ⟨ϒ.le, ϔ.le⟩
  obtain ⟨t, ϗ, Ϙ⟩ := intermediate_value_Icc ϋ.le ϓ.continuousOn ϐ
  have ϕ := œ ό ϊ Ϗ
    (Œ (ύ.trans ϗ.1) ϗ.2)
  apply ώ t ϗ.1 ϗ.2
  apply Complex.ext
  · simpa [f] using Ϙ
  · simpa using ϕ
lemma Ð {N : ℕ} [Ć N]
    (ώ : Ā N) [Ć ώ.conductor]
    (ύ : ώ ^ 2 = 1) (ϕ : ώ ≠ 1)
    {s : ℝ} (ϓ : 7 / 8 ≤ s) (ϒ : s < 1)
    (ϔ : ∀ t : ℝ, s ≤ t → t ≤ 1 →
      ώ.primitiveCharacter.LFunction t ≠ 0) :
    0 < (ώ.LFunction s).re := by
  have ϋ := Ű ώ ϕ
  have ϊ := Ž ώ ύ
  have Ϗ := ţ ώ.primitiveCharacter
    ϊ ϋ ϓ ϒ ϔ
  have ϑ := Ľ3 ώ ύ
    (show 0 < s by linarith)
  have ό := Complex.lt_def.mp ϑ
  have ϐ := œ ώ.primitiveCharacter
    ϊ ϋ
    (Œ ϓ ϒ.le)
  rw [ë ώ ϕ, Complex.mul_re]
  rw [ϐ]
  norm_num
  exact mul_pos Ϗ (by simpa using ό.1)
lemma ú {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (Ϗ : Ā N) (ώ : Ā M)
    (ϋ : Ϗ ^ 2 = 1) (ϊ : ώ ^ 2 = 1)
    (ϗ : Ne Ϗ 1) (ϕ : Ne ώ 1)
    (ϖ : Ne (ą Ϗ ώ) 1)
    {s : ℝ} (ύ : 7 / 8 ≤ s) (ό : s < 1) :
    (Ň Ϗ ώ s).re =
      (riemannZeta s).re * (Ϗ.LFunction s).re * (ώ.LFunction s).re *
        ((ą Ϗ ώ).LFunction s).re := by
  have ϐ := ó Ϗ ώ ϋ ϊ
  have ϑ := ļ7 s
  have ϔ := œ Ϗ ϋ ϗ
    (Œ ύ ό.le)
  have ϒ := œ ώ ϊ ϕ
    (Œ ύ ό.le)
  have ϓ := œ (ą Ϗ ώ)
    ϐ ϖ (Œ ύ ό.le)
  simp only [Ň, Ŕ, Complex.mul_re, Complex.mul_im,
    ϑ, ϔ, ϒ, ϓ, mul_zero, zero_mul, add_zero, sub_zero]
  ring
def ő (s : ℝ) : Prop :=
  ∀ (N : ℕ) [Ć N] (chi : Ā N),
    DirichletCharacter.IsPrimitive chi → chi ^ 2 = 1 → Ne chi 1 ->
      ∀ t : ℝ, s ≤ t → t ≤ 1 → Ne (chi.LFunction t) 0

lemma ő.mono {ό s : ℝ}
    (ϋ : ő ό) (h : ό ≤ s) :
    ő s := by
  intro N _ ϐ ϊ ύ Ϗ t ώ ϑ
  exact ϋ N ϐ ϊ ύ Ϗ t (h.trans ώ) ϑ
lemma á {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ό : Ā M)
    {s : ℝ} (ϊ : ϋ.LFunction s = 0) :
    (Ň ϋ ό s).re ≤ 0 := by
  simp [Ň, Ŕ, ϊ]
lemma È {M : ℕ}
    [Ć M] [Ć ((4 : ℕ).lcm M)]
    (ϋ : Ā M)
    (ό : DirichletCharacter.IsPrimitive ϋ)
    (ϊ : ϋ ^ 2 = 1) (ϗ : Ne ϋ 1)
    (ϝ : 4 < M) {s : ℝ} (ϑ : 7 / 8 ≤ s) (ϐ : s < 1)
    (Ϝ : (riemannZeta s).re < 0)
    (Ϗ : ő s) :
    (Ň ľ ϋ s).re ≤ 0 := by
  have ϛ : Ne 4 M := Ne.symm (Nat.ne_of_gt ϝ)
  have Ϙ := ŵ ľ ϋ
    ŧ ό ϛ
  have ϓ := ó ľ ϋ
    Š ϊ
  have ϔ := Ϗ 4 ľ
    ŧ Š
      ŗ
  have ϖ := ţ ľ
    Š ŗ ϑ ϐ ϔ
  have ϕ := Ϗ M ϋ ό ϊ ϗ
  have ϙ := ţ ϋ ϊ ϗ
    ϑ ϐ ϕ
  let _ : Ć (ą ľ ϋ).conductor :=
    ⟨(ą ľ ϋ).conductor_ne_zero⟩
  have ύ := Ž
    (ą ľ ϋ) ϓ
  have ϒ := Ű
    (ą ľ ϋ) Ϙ
  have ώ := Ϗ
    (ą ľ ϋ).conductor
    (ą ľ ϋ).primitiveCharacter
    (ą ľ ϋ).primitiveCharacter_isPrimitive
    ύ ϒ
  have Ϛ := Ð
    (ą ľ ϋ) ϓ Ϙ
      ϑ ϐ ώ
  rw [ú ľ ϋ
    Š ϊ ŗ ϗ Ϙ
      ϑ ϐ]
  exact (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos Ϝ ϖ) ϙ)
      Ϛ).le
def ŀ4 (ϋ : ℝ) (N : ℕ) (ϊ : Ā N)
    (s : ℝ) : Prop :=
  0 < N ∧ DirichletCharacter.IsPrimitive ϊ ∧ ϊ ^ 2 = 1 ∧ Ne ϊ 1 ∧
    ϋ ≤ s ∧ 7 / 8 ≤ s ∧ s < 1 ∧
      ∀ (M : ℕ) [Ć N] [Ć M] [Ć (N.lcm M)]
        (psi : Ā M), N < M ->
          DirichletCharacter.IsPrimitive psi → psi ^ 2 = 1 → Ne psi 1 ->
            (Ň ϊ psi s).re ≤ 0
lemma ŀ6 {ώ : ℝ}
    (ϔ : 7 / 8 ≤ ώ) (ϗ : ώ < 1) :
    ∃ (N : ℕ) (ϕ : Ā N) (s : ℝ),
      ŀ4 ώ N ϕ s := by
  by_cases ϊ : ő ώ
  · obtain ⟨s, ϋ, Ϗ, ό, Ϛ⟩ :=
      Ľ2 ϔ ϗ
    have ϐ := ϊ.mono ϋ
    refine ⟨4, ľ, s, ?_⟩
    refine ⟨by norm_num, ŧ,
      Š, ŗ,
      ϋ, Ϗ, ό, ?_⟩
    intro M _ _ _ ϙ ϟ ύ ϑ Ϝ
    exact È ϙ ύ
      ϑ Ϝ ϟ Ϗ ό Ϛ ϐ
  · rw [ő] at ϊ
    push Not at ϊ
    obtain ⟨N, Ϟ, ϕ, ϒ, ϓ, Ϙ, s,
      ϋ, ϛ, ϖ⟩ := ϊ
    let _ : Ć N := Ϟ
    have ό : s < 1 := by
      apply lt_of_le_of_ne ϛ
      intro ϝ
      apply ϕ.LFunction_apply_one_ne_zero Ϙ
      simpa [ϝ] using ϖ
    refine ⟨N, ϕ, s, ?_⟩
    refine ⟨Ė N, ϒ, ϓ, Ϙ,
      ϋ, ϔ.trans ϋ, ό, ?_⟩
    intro M _ _ _ ϙ _ _ _ _
    exact á ϕ ϙ ϖ
lemma Ľ4 {C ϋ : ℝ} {D N : ℕ}
    {Ϥ : Ā N} {s : ℝ}
    (ϖ : Á C D) (Ϝ : 0 < ϋ)
    (ϥ : ŀ4 (Í ϋ D) N Ϥ s) :
    ∀ (M : ℕ) [Ć M] [Ć (N.lcm M)]
      (Ϗ : Ā M), N < M ->
        DirichletCharacter.IsPrimitive Ϗ → Ϗ ^ 2 = 1 → Ne Ϗ 1 ->
          Ř C ϋ s N * (M : ℝ) ^ (-ϋ) ≤
            (Ϗ.LFunction 1).re := by
  obtain ⟨Ϩ, ϐ, ϔ, Ϭ, Ϡ,
    ϝ, ϒ, ϑ⟩ := ϥ
  let _ : Ć N := ⟨Ϩ.ne'⟩
  intro M _ _ Ϗ ϩ ώ ό Ϛ
  have ϭ : 0 < M := Ė M
  have Ϫ := ŵ Ϥ Ϗ
    ϐ ώ (Ne.symm (Nat.ne_of_gt ϩ))
  have ϟ := ϑ M Ϗ ϩ ώ ό Ϛ
  have ϣ := Ŀ4 ϖ Ϥ Ϗ ϔ ό
    Ϭ Ϛ Ϫ ϝ ϒ ϟ
  have Ϧ := ù Ϗ ό Ϛ
  rw [Ϧ] at ϣ
  have Ϙ := Ţ Ϗ ό Ϛ
  let ϊ : ℝ := ϋ / 2
  let base : ℝ := (N : ℝ) * (M : ℝ)
  let ύ : ℝ := C * ł ^ 2 * (1 + Ă N)
  have ϛ : 0 < ϊ := by
    dsimp [ϊ]
    positivity
  have ϧ : 1 ≤ base := by
    dsimp [base]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero Ϩ.ne' ϭ.ne')
  have ϡ : 0 < ύ := by
    have Ϣ : (1 : ℝ) ≤ N := by exact_mod_cast Ϩ
    have ϫ : 0 < 1 + Ă N := by
      linarith [Đ Ϣ]
    dsimp [ύ]
    exact mul_pos (mul_pos ϖ.1 (pow_pos ų 2)) ϫ
  have ϙ : 1 + Ă (N.lcm M) ≤
      (1 + ϊ⁻¹) * base ^ ϊ := by
    simpa [ϊ, base] using Ľ5 Ϩ ϭ ϛ
  have Ϟ : ύ * (1 + Ă (N.lcm M)) * (Ϗ.LFunction 1).re ≤
      ύ * ((1 + ϊ⁻¹) * base ^ ϊ) * (Ϗ.LFunction 1).re :=
    Ą
      (ă ϙ ϡ.le) Ϙ.le
  have ϗ :
      (1 - s) * base ^ (-((D : ℝ) * (1 - s))) ≤
        Ŗ C N ϊ * base ^ ϊ *
          (Ϗ.LFunction 1).re := by
    calc
      (1 - s) * base ^ (-((D : ℝ) * (1 - s))) ≤
          ύ * (1 + Ă (N.lcm M)) * (Ϗ.LFunction 1).re := by
        simpa [base, ύ, mul_assoc] using ϣ
      _ ≤ ύ * ((1 + ϊ⁻¹) * base ^ ϊ) *
          (Ϗ.LFunction 1).re := Ϟ
      _ = Ŗ C N ϊ * base ^ ϊ *
          (Ϗ.LFunction 1).re := by
        dsimp [ύ]
        unfold Ŗ
        ring
  have ϓ := ľ9 (sub_pos.mpr ϒ)
    (Ï ϖ.1 Ϩ ϛ) ϧ
      (ľ3 Ϝ D Ϡ) ϗ
  have ϕ : base ^ (-ϋ) =
      (N : ℝ) ^ (-ϋ) * (M : ℝ) ^ (-ϋ) := by
    dsimp [base]
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [ϕ] at ϓ
  simpa [Ř, ϊ, mul_assoc] using ϓ
lemma Ł0 :
    ∀ ϊ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (M : ℕ) [Ć M] (ϑ : Ā M), 3 ≤ M ->
        DirichletCharacter.IsPrimitive ϑ → ϑ ^ 2 = 1 → Ne ϑ 1 ->
          c * (M : ℝ) ^ (-ϊ) ≤ (ϑ.LFunction 1).re := by
  intro ϊ ύ
  obtain ⟨C, D, ϓ⟩ := Ľ6
  obtain ⟨N, Ϛ, s, ϒ⟩ := ŀ6
    (í ϊ D)
    (Ľ8 ύ D)
  have ϗ : 0 < N := ϒ.1
  have ϔ : s < 1 := ϒ.2.2.2.2.2.2.1
  let _ : Ć N := ⟨ϗ.ne'⟩
  let c := min (ş ϊ N)
    (Ř C ϊ s N)
  have ϐ : 0 < c := by
    apply lt_min
    · exact ľ6 ϊ N
    · exact ļ9 ϓ.1 ύ ϗ ϔ
  refine ⟨c, ϐ, ?_⟩
  intro M _ ϑ ϙ Ϗ ώ ϕ
  have ό : 0 ≤ (M : ℝ) ^ (-ϊ) :=
    Ď (Nat.cast_nonneg M) (-ϊ)
  by_cases ϖ : M ≤ N
  · have ϋ : c ≤ ş ϊ N := min_le_left _ _
    exact (Ą ϋ ό).trans
      (Ľ1 ϖ ϙ ϑ ώ ϕ)
  · have Ϙ : N < M := Nat.lt_of_not_ge ϖ
    let _ : Ć (N.lcm M) :=
      ⟨Nat.lcm_ne_zero ϗ.ne' (NeZero.ne M)⟩
    have ϋ : c ≤ Ř C ϊ s N :=
      min_le_right _ _
    exact (Ą ϋ ό).trans
      (Ľ4 ϓ ύ ϒ M ϑ Ϙ
        Ϗ ώ ϕ)

end S
end

section
open Filter Real Complex Metric DirichletCharacter H
open scoped Topology
namespace B

lemma Ł8 {q : ℕ} [Ć q] (χ : Ā q)
    {x M t : ℝ} (ϊ : 0 < x) (ώ : 0 < M) (ϋ : 16*M^8*x < 1)
    (ό : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ύ : ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ M) :
    2*M*x < ‖χ.LFunction (1+x+I*t)‖ := by
  by_contra! h
  have H := χ.norm_LFunction_product_ge_one ϊ t
  simp only [ē,norm_pow] at H
  have H' : (1:ℝ) ≤ (M/x)^3*(2*M*x)^4*M := H.trans (by gcongr)
  have e : (M/x)^3*(2*M*x)^4*M = 16*M^8*x := by field_simp; ring
  linarith [e]
lemma ł0 {q : ℕ} [Ć q] (χ : Ā q) (ϐ : χ ≠ 1)
    {x M t : ℝ} (ϋ : 0 < x) (ύ : 0 < M) (ώ : 16*M^8*x < 1)
    (Ϗ : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ϒ : ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ M)
    (D : ∀ z ∈ Metric.closedBall (1+x+I*t) (3*x/2), ‖deriv χ.LFunction z‖ ≤ M)
    {z : ℂ} (ϊ : z ∈ Metric.closedBall (1+x+I*t) (3*x/2)) :
    M*x/2 < ‖χ.LFunction z‖ ∧ ‖deriv χ.LFunction z / χ.LFunction z‖ ≤ 2/x := by
  let c : ℂ := 1+x+I*t
  have ϓ : c ∈ Metric.closedBall c (3*x/2) := Metric.mem_closedBall_self (by positivity)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (λ z _ ↦ (differentiable_LFunction ϐ z)) D (convex_closedBall c _) ϊ ϓ
  have ϔ : ‖c-z‖ ≤ 3*x/2 := by rw [←dist_eq_norm,dist_comm]; exact ϊ
  have ϑ := Ł8 χ ϋ ύ ώ Ϗ ϒ
  change 2*M*x < ‖χ.LFunction c‖ at ϑ
  have ό : M*x/2 < ‖χ.LFunction z‖ := by
    linarith [norm_sub_norm_le (χ.LFunction c) (χ.LFunction z), ă ϔ ύ.le]
  refine ⟨ό, ?_⟩
  rw [ī, div_le_div_iff₀ (lt_trans (by positivity) ό) ϋ]
  nlinarith [Ą (D z ϊ) ϋ.le]
lemma ŀ8 {q : ℕ} [Ć q] {u : ℝ} (ϊ : 1 < u) :
    ‖LFunctionTrivChar q u‖ ≤ ‖riemannZeta u‖ := by
  have h : (u:ℂ) ≠ 1 := by exact_mod_cast ϊ.ne'
  rw [LFunctionTrivChar_eq_mul_riemannZeta h, ē, norm_prod]
  apply į (Ĕ _)
  apply Finset.prod_le_one (λ _ _ ↦ Ĕ _)
  intro p ϋ
  have ό : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors ϋ).one_le
  have ώ : 0 ≤ (p:ℝ)^(-u) := by positivity
  have ύ := Real.rpow_le_one_of_one_le_of_nonpos ό (show -u ≤ 0 by linarith)
  have e : (1:ℂ) - (p:ℂ)^(-(u:ℂ)) = ((1-(p:ℝ)^(-u):ℝ):ℂ) := by
    push_cast; rw [Complex.ofReal_cpow (by positivity)]; simp
  rw [e, Ĭ, Ē, Ę (by linarith)]; linarith
lemma ŀ7 : ∀ᶠ u : ℝ in 𝓝[>] 1, ∀ (q : ℕ) [Ć q],
    ‖LFunctionTrivChar q u‖ ≤ 2 / (u-1) := by
  have ώ : Tendsto (λ x : ℝ ↦ (x:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (by
      intro x ύ; change (x:ℂ) ≠ 1; exact_mod_cast (show 1 < x from ύ).ne')
  have Ϗ := (riemannZeta_residue_one.comp ώ).norm.eventually (gt_mem_nhds (show ‖(1:ℂ)‖ < 2 by norm_num))
  filter_upwards [Ϗ, eventually_mem_nhdsWithin] with u ϋ ό
  have ϊ : 1 < u := ό
  intro q _
  apply (ŀ8 ϊ).trans
  apply (le_div_iff₀ (sub_pos.mpr ϊ)).mpr
  change ‖((u:ℂ)-1)*riemannZeta u‖ < 2 at ϋ
  rw [ē, ←ofReal_one, ←ofReal_sub, norm_real, Ē, ĸ (sub_pos.mpr ϊ)] at ϋ
  simpa [mul_comm] using ϋ.le
lemma ŀ9 : 0 ≤ C := by unfold C; positivity

lemma Ł7 {q : ℕ} [Ć q] (χ : Ā q) (ϗ : χ ≠ 1)
    {x r T L D M : ℝ} (ϒ : 0 < x) (ϰ : x ≤ 1/4) (ϓ : 0 < r) (ϱ : r ≤ 1/2)
    (_hL : 0 < L) (Ϟ : 0 < D) (ϴ : 2 ≤ M) (Ϙ : D ≤ M)
    (ϊ : ∀ t : ℝ, |t| ≤ 2*|T|+2 → Ă (Q q t) ≤ L)
    (ϋ : 3*x ≤ 1/(52*L)) (ύ : 16*M^8*x < 1)
    (ϔ : 52*C*L^2 ≤ D) (ϕ : 2*C*L+1/r ≤ M)
    (Ϩ : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ϑ : χ^2 = 1 → 2*D*(x+r) ≤ ‖χ.LFunction 1‖)
    {s : ℂ} (ϖ : |s.re-1| ≤ x/2) (ϧ : |s.im| ≤ T) :
    χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ 2/x := by
  have ϩ := (abs_nonneg _).trans ϧ
  have H {z : ℂ} (a : |z.re-1| ≤ 3*x) (b : |z.im| ≤ 2*|T|+2) :=
    Ń6 χ ϗ z (a.trans (ϋ.trans (ı
      (by have := ŀ0 (N:=q) z.im; positivity) (ă (ϊ _ b) (by norm_num)))))
  have ϐ {z : ℂ} (a : |z.re-1| ≤ 3*x) (b : |z.im| ≤ 2*|T|+2) : ‖deriv χ.LFunction z‖ ≤ D := by
    apply (H a b).2.trans; apply le_trans _ ϔ; gcongr; exact ĕ (by norm_num) ŀ9; exact (ŀ0 (N:=q) z.im).trans' (by norm_num); exact ϊ _ b
  have Ϯ : |s.im| ≤ 2*|T|+2 := by rw [Ę ϩ]; linarith
  have Ϫ := ϐ (by linarith : |s.re-1| ≤ 3*x) Ϯ
  by_cases ό : χ^2 = 1 ∧ |s.im| ≤ r
  · let K := {z : ℂ | |z.re-1| ≤ x ∧ |z.im| ≤ r}
    have ϭ : Convex ℝ K := by
      intro a ϝ b Ϝ u v Ϧ ϥ Ϗ
      obtain ⟨ϝ,ϳ⟩ := ϝ; obtain ⟨Ϝ,ϲ⟩ := Ϝ
      change |(u • a + v • b).re-1| ≤ x ∧ |(u • a + v • b).im| ≤ r
      simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul]
      rw [show u*a.re+v*b.re-1=u*(a.re-1)+v*(b.re-1) by linear_combination Ϗ]
      constructor <;> apply (abs_add_le ..).trans <;> rw [abs_mul, abs_mul,Ę Ϧ,Ę ϥ]
      · calc _ ≤ u*x+v*x := by gcongr
             _ = x := by linear_combination x*Ϗ
      · calc _ ≤ u*r+v*r := by gcongr
             _ = r := by linear_combination r*Ϗ
    have Ϭ : ∀ z ∈ K, ‖deriv χ.LFunction z‖ ≤ D := λ z ώ ↦ ϐ (ώ.1.trans (by linarith)) (ώ.2.trans (by linarith [abs_nonneg T]))
    have oneK : (1:ℂ) ∈ K := by change |(1:ℂ).re-1| ≤ x ∧ |(1:ℂ).im| ≤ r; simpa using And.intro ϒ.le ϓ.le
    have ϣ : s ∈ K := ⟨ϖ.trans (by linarith),ό.2⟩
    have ϯ := Convex.norm_image_sub_le_of_norm_deriv_le (λ z _ ↦ (differentiable_LFunction ϗ z)) Ϭ ϭ ϣ oneK
    have d : ‖1-s‖ ≤ x+r := by
      apply (norm_le_abs_re_add_abs_im _).trans
      simp only [sub_re,one_re,sub_im,one_im,zero_sub,abs_neg,abs_sub_comm 1 s.re]; linarith [ό.2]
    have Ϥ : D*(x+r) ≤ ‖χ.LFunction s‖ := by linarith [norm_sub_norm_le (χ.LFunction 1) (χ.LFunction s),ă d Ϟ.le,ϑ ό.1]
    have pos : 0 < ‖χ.LFunction s‖ := Ĳ (by positivity) Ϥ
    refine ⟨norm_pos_iff.mp pos, ?_⟩
    rw [ī,div_le_div_iff₀ pos ϒ]; nlinarith [Ą Ϫ ϒ.le,mul_pos Ϟ ϓ]
  · let c : ℂ := 1+x+I*s.im
    have ϟ : c.re = 1+x := by simp [c,mul_re]
    have Ϡ : c.im = s.im := by simp [c,mul_im]
    have ϫ : ∀ z ∈ closedBall c (3*x/2), ‖deriv χ.LFunction z‖ ≤ M := by
      intro z ώ; rw [mem_closedBall,dist_eq_norm] at ώ
      have a := (abs_re_le_norm (z-c)).trans ώ; have b := (abs_im_le_norm (z-c)).trans ώ
      rw [sub_re,ϟ] at a; rw [sub_im,Ϡ] at b
      apply (ϐ _ _).trans Ϙ
      · rw [abs_le] at a ⊢; constructor <;> linarith [a.1,a.2]
      · have := abs_add_le (z.im-s.im) s.im; rw [sub_add_cancel] at this; linarith [le_abs_self T]
    have ώ : s ∈ closedBall c (3*x/2) := by
      rw [mem_closedBall,dist_eq_norm]; apply (norm_le_abs_re_add_abs_im _).trans; rw [sub_re,sub_im,ϟ,Ϡ,sub_self,abs_zero,add_zero,abs_le]; rw [abs_le] at ϖ; constructor <;> linarith [ϖ.1,ϖ.2]
    have ϙ : ‖(χ^2).LFunction (1+x+2*I*s.im)‖ ≤ M := by
      by_cases Ϛ : χ^2 = 1
      · have ϛ : r < |s.im| := lt_of_not_ge (λ h ↦ ό ⟨Ϛ,h⟩)
        apply (Ń4 s.im χ ϗ ϒ (by linarith) (abs_pos.mp (ϓ.trans ϛ))).trans
        apply le_trans _ ϕ; apply add_le_add
        · exact ă (ϊ _ (by rw [abs_mul]; norm_num; linarith [le_abs_self T])) (by positivity [ŀ9])
        · exact ı ϓ ϛ.le
      · let z : ℂ := 1+x+2*I*s.im
        have ϡ : z.re = 1+x := by simp [z,mul_re,mul_im]
        have Ϣ : z.im = 2*s.im := by simp [z,mul_re,mul_im]
        have B := ϊ z.im (by rw [Ϣ,abs_mul]; norm_num; linarith [le_abs_self T])
        have V := (Ń6 (χ^2) Ϛ z (by rw [ϡ,add_sub_cancel_left,ĸ ϒ]; apply le_trans (by linarith : x ≤ 1/(52*L)); apply ı (by have := ŀ0 (N:=q) z.im; positivity); gcongr)).1
        apply V.trans; nlinarith [ă B ŀ9, ĕ ŀ9 _hL.le,one_div_pos.mpr ϓ]
    obtain ⟨a,b⟩ := ł0 χ ϗ ϒ (by linarith) ύ Ϩ ϙ ϫ ώ
    exact ⟨norm_pos_iff.mp (lt_trans (by positivity) a), b⟩
def E (t a : ℝ) := Real.exp (a*t)
lemma ł5 (t a : ℝ) : 0 < E t a := exp_pos _
lemma ń7 (t a b : ℝ) : E t (a+b) = E t a * E t b := by simp [E, add_mul,Real.exp_add]
lemma ń9 (t a : ℝ) : E t (-a) = (E t a)⁻¹ := by simp [E,Real.exp_neg]
lemma ń3 (t a : ℝ) (n : ℕ) : E t a ^ n = E t (n*a) := by simp [E,mul_assoc,Real.exp_nat_mul]
lemma ľ8 (a b K k : ℝ) (ϊ : a < b) (ό : 0 < k) :
    ∀ᶠ t : ℝ in atTop, K*E t a < k*E t b := by
  have ύ := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr ϊ))).eventually (eventually_gt_atTop (K/k))
  filter_upwards [ύ] with t ϋ
  change K/k < E t (b-a) at ϋ
  have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ ό).mp ϋ) (ł5 t a)
  rwa [mul_right_comm,←ń7,sub_add_cancel,mul_comm (E t b)] at h
lemma ł2 (A B : ℝ) (ϒ : 0 < A) (ϑ : 0 < B) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : ℕ), (q:ℝ) ≤ E t B → ∀ y : ℝ,
    |y| ≤ 2*|E t A|+2 → Ă (Q q y) ≤ E t (1/256) := by
  have ύ := (isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0:ℝ)<1/256)).def (show 0 < 1/(A+B+8) by positivity)
  filter_upwards [ύ,ĳ (1:ℝ)] with t ϊ Ϗ
  have ώ : 1 ≤ E t A := Real.one_le_exp (by positivity)
  have ϐ : 1 ≤ E t B := Real.one_le_exp (by positivity)
  intro q ό y ϋ
  rw [ĸ (ł5 ..)] at ϋ
  have H : Q q y ≤ 8 * (E t A*E t B) := by unfold Q; nlinarith [Ą ό (by positivity : 0 ≤ 2+|y|),Ą ϋ (ł5 t B).le,Ą ώ (ł5 t B).le]
  have H' := đ (by unfold Q; positivity) H
  rw [← ń7, ĺ (by norm_num) (ł5 ..).ne', E,Real.log_exp] at H'
  simp only [pow_one] at ϊ
  change ‖t‖ ≤ (1/(A+B+8))*‖E t (1/256)‖ at ϊ
  rw [Ē,ĸ (by linarith),Ē,ĸ (ł5 ..),one_div_mul_eq_div] at ϊ
  have h := (le_div_iff₀ (by positivity)).mp ϊ
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
lemma ń8 (t : ℝ) : E t 0 = 1 := by simp [E]
lemma ń2 (A B : ℝ) (ϓ : 0 < A) (ϒ : 0 < B) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
      (q:ℝ) ≤ E t B → ∀ s : ℂ, |s.re-1| ≤ E t (-1/2) → |s.im| ≤ E t A →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ E t (1/2) := by
  have ύ : 0 < 1/(128*B) := by positivity
  obtain ⟨k,ϐ,ϑ⟩ := S.Ł0 _ ύ
  have p : Tendsto (λ t ↦ 1+E t (-1/3)) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr; constructor
    · simpa [E] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1/3:ℝ)<0))).const_add 1
    · exact Ĝ (λ t ↦ show 1 < 1+E t (-1/3) by linarith [ł5 t (-1/3)])
  filter_upwards [p.eventually ŀ7,ł2 A B ϓ ϒ,
    ľ8 (-1/3) 0 1 (1/4) (by norm_num) (by norm_num), ľ8 (-1/32) 0 1 (1/2) (by norm_num) (by norm_num),
    ľ8 0 (1/28) 2 1 (by norm_num) (by norm_num), ľ8 (1/64) (1/28) 1 1 (by norm_num) (by norm_num),
    ľ8 (-1/3+1/256) 0 156 1 (by norm_num) (by norm_num),
    ľ8 (8*(1/28)-1/3) 0 16 1 (by norm_num) (by norm_num),
    ľ8 (2*(1/256)) (1/64) (52*C) 1 (by norm_num) (by norm_num),
    ľ8 (1/256) (1/28) (2*C) (1/2) (by norm_num) (by norm_num),
    ľ8 (1/32) (1/28) 1 (1/2) (by norm_num) (by norm_num),
    ľ8 (1/64-1/3) (-1/128) 2 (k/2) (by norm_num) (by positivity),
    ľ8 (1/64-1/32) (-1/128) 2 (k/2) (by norm_num) (by positivity),
    ľ8 (-1/2) (-1/3) 2 1 (by norm_num) (by norm_num), ľ8 (1/3) (1/2) 2 1 (by norm_num) (by norm_num)] with t hp hlog hx hr hM hDM hna hsm hd hdb1 hdb2 hs1 hs2 hw hfin
  simp only [ń8,one_mul,mul_one] at *
  intro q _ χ ϊ ϋ ό s ϔ Ϗ
  have IX (a : ℝ) : 1 / E t (-a) = E t a := by rw [ń9,one_div,inv_inv]
  obtain ⟨a,b⟩ := Ł7 χ ϊ (x:=E t (-1/3)) (r:=E t (-1/32)) (T:=E t A) (L:=E t (1/256)) (D:=E t (1/64)) (M:=E t (1/28)) (ł5 ..) hx.le (ł5 ..) hr.le (ł5 ..) (ł5 ..) hM.le hDM.le (hlog _ ό) (by
    apply (le_div_iff₀ (mul_pos (by norm_num) (ł5 ..))).mpr; rw [ń7] at hna; linarith) (by
    rw [ń3]; norm_num only [Nat.cast_ofNat]; rw [sub_eq_add_neg,ń7] at hsm; linarith) (by simpa only [ń3,Nat.cast_ofNat] using hd.le) (by
    rw [show (-1/32:ℝ) = -(1/32) by ring,IX]; linarith) (by
    have H := hp q; rw [add_sub_cancel_left] at H; push_cast at H; exact H.trans (Ķ hM.le (ł5 ..).le)) (by
    intro ώ; have h := ϑ q χ (S.î χ ϊ) ϋ ώ ϊ
    have pow := č (show 0 < (q:ℝ) by exact_mod_cast Ė q) ό (neg_nonpos.mpr ύ.le)
    have e : (E t B)^(-(1/(128*B))) = E t (-1/128) := by unfold E; rw [← Real.exp_mul]; congr 1; field_simp
    rw [e] at pow
    have z := le_trans (ă pow ϐ.le) (h.trans (re_le_norm _))
    rw [sub_eq_add_neg,ń7] at hs1 hs2
    norm_num only [neg_div] at *; nlinarith) (by linarith) Ϗ
  refine ⟨a,b.trans ?_⟩
  rw [div_eq_mul_one_div, show (-1/3:ℝ) = -(1/3) by ring, IX]; exact hfin.le
lemma ł1 (A B : ℝ) (ύ : 0 < A) (ό : 0 < B) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
      (q:ℝ) ≤ (Ă X)^B → ∀ s : ℂ, |s.re-1| ≤ 1/Real.sqrt (Ă X) → |s.im| ≤ (Ă X)^A →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.sqrt (Ă X) := by
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (ń2 A B ύ ό),eventually_gt_atTop (1:ℝ)] with X ϊ ϋ
  have e (a : ℝ) : E (Ă (Ă X)) a = (Ă X)^a := by rw [Real.rpow_def_of_pos (Ĺ ϋ),mul_comm]; rfl
  change ∀ (q : ℕ) [Ć q] (χ : Ā q), _ at ϊ
  simp only [Function.comp_apply, e] at ϊ
  rw [Real.sqrt_eq_rpow]; have en : (-1/2:ℝ) = -(1/2) := by ring
  simpa only [en,Real.rpow_neg (Ĺ ϋ).le,one_div] using ϊ

end B
end

section
open Complex Real MeasureTheory Set Filter DirichletCharacter FourierTransform
open scoped Topology
namespace P



abbrev ź (c t : ℝ) : ℂ := (c : ℂ) + I * t
abbrev κ (s : ℂ) : ℂ := (s * (s + 1))⁻¹
abbrev Ń5 {q : ℕ} (χ : Ā q) (Y : ℝ) : ℂ :=
  ∑ k ∈ Ě 1 ⌊Y⌋₊, (ā k : ℂ) * χ k * ((Y : ℂ) - k)
abbrev Ń7 {q : ℕ} [Ć q] (χ : Ā q) (s : ℂ) : ℂ := -deriv χ.LFunction s / χ.LFunction s

lemma Ń9 {c : ℝ} (ϊ : 0 < c) (t : ℝ) : ź c t ≠ 0 := λ e ↦ by
  have := congr_arg re e; simp [ź, mul_re] at this; linarith
lemma ł7 {c : ℝ} (ϊ : 0 < c) (t : ℝ) : ź c t + 1 ≠ 0 := λ e ↦ by
  have := congr_arg re e; simp [ź, mul_re] at this; linarith
lemma ń5 {c : ℝ} (ύ : 0 < c) (t : ℝ) : ‖κ (ź c t)‖ ≤ (c ^ 2 + t ^ 2)⁻¹ := by
  rw [κ, norm_inv, ē]
  have ό : c ^ 2 + t ^ 2 = ‖ź c t‖ ^ 2 := by rw [Complex.sq_norm, normSq_apply]; simp [ź, mul_re, mul_im, sq]
  have ϋ : ‖ź c t‖ ≤ ‖ź c t + 1‖ := by
    rw [← sq_le_sq₀ (Ĕ _) (Ĕ _), Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp [ź, mul_re, mul_im]; nlinarith
  have ϊ : 0 < ‖ź c t‖ := norm_pos_iff.mpr (Ń9 ύ t)
  rw [inv_le_inv₀ (mul_pos ϊ (ϊ.trans_le ϋ)) (by positivity), ό, sq]
  exact ă ϋ ϊ.le
lemma ł8 {c : ℝ} (ϊ : 0 < c) : Integrable (λ t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) :=
  ((integrable_inv_one_add_sq.comp_div ϊ.ne').const_mul (c ^ 2)⁻¹).congr
    (Ĝ λ _ ↦ by field_simp [ϊ.ne'])
lemma Ń8 {c : ℝ} (ϊ : 1 < c) : Summable (λ n : ℕ ↦ ā n / (n : ℝ) ^ c) := by
  refine ((ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa)).norm).congr λ n ↦ ?_
  rcases eq_or_ne n 0 with rfl | h
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero h, ī, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  simp [norm_real, Ę (Ĉ n)]
lemma ń4 {q : ℕ} (χ : Ā q) {c : ℝ} (t : ℝ) (n : ℕ) :
    ‖LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n‖ ≤
      ā n / (n : ℝ) ^ c := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero h, ī, ē, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  simp only [ź, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero,
    norm_real, Ē, Ę (Ĉ n)]
  gcongr; exact İ (Ĉ n) (χ.norm_le_one n)

lemma ń6 {c y : ℝ} (ώ : 0 < c) (ύ : 0 < y) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ ź c t * κ (ź c t) = if 1 ≤ y then 1 - (y : ℂ)⁻¹ else 0 := by
  let h : ℝ → ℂ := λ u ↦ if 0 ≤ u then cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u) else 0
  have Ϙ : Continuous h := Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id λ _ e ↦ by simp [← e]
  have ϖ : Integrable h := by
    rw [show h = (Ici (0 : ℝ)).indicator (λ u : ℝ ↦ cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u)) by ext; simp [h, indicator, mem_Ici],
      integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_complex_Ioi (a := -(c : ℂ)) (by simpa) 0).sub
      (integrableOn_exp_mul_complex_Ioi (a := -((c : ℂ) + 1)) (by simp; linarith) 0)
  have ϐ : ∀ ξ : ℝ, 𝓕 h ξ = κ (ź c (2 * π * ξ)) := λ ξ ↦ by
    rw [Real.fourier_eq']
    have ϗ : (λ v : ℝ ↦ cexp (↑(-2 * π * inner ℝ v ξ) * I) • h v) =
        (Ici (0 : ℝ)).indicator (λ v : ℝ ↦ cexp (-ź c (2 * π * ξ) * v) - cexp (-(ź c (2 * π * ξ) + 1) * v)) := by
      ext v; by_cases Ϗ : 0 ≤ v
      · simp only [h, ź, Ϗ, ↓reduceIte, indicator_of_mem (mem_Ici.mpr Ϗ), smul_eq_mul,
          RCLike.inner_apply, conj_trivial, mul_sub, ← Complex.exp_add]
        congr 1 <;> (congr 1; push_cast; ring)
      · simp [h, Ϗ]
    have ϕ : (-ź c (2 * π * ξ)).re < 0 := by simp [ź, mul_re]; linarith
    have ϔ : (-(ź c (2 * π * ξ) + 1)).re < 0 := by simp [ź, mul_re]; linarith
    rw [ϗ, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_sub (integrableOn_exp_mul_complex_Ioi ϕ 0) (integrableOn_exp_mul_complex_Ioi ϔ 0),
      integral_exp_mul_complex_Ioi ϕ 0, integral_exp_mul_complex_Ioi ϔ 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, div_neg, neg_div, neg_neg]
    rw [div_sub_div _ _ (Ń9 ώ _) (ł7 ώ _), one_mul, mul_one,
      show ź c (2 * π * ξ) + 1 - ź c (2 * π * ξ) = 1 by ring, one_div]
  have ϒ : Integrable (𝓕 h) :=
    ((ł8 ώ).comp_mul_left' (by positivity : (2 * π) ≠ 0)).mono'
      (show Continuous (𝓕 h) by rw [show 𝓕 h = _ from funext ϐ]; exact Continuous.inv₀ (by fun_prop) λ ξ ↦ mul_ne_zero (Ń9 ώ _) (ł7 ώ _)).aestronglyMeasurable
      (Ĝ λ ξ ↦ by rw [ϐ]; exact ń5 ώ _)
  have ϊ := congr_fun (Ϙ.fourierInv_fourier_eq ϖ ϒ) (Ă y)
  rw [Real.fourierInv_eq'] at ϊ
  simp_rw [ϐ, smul_eq_mul, RCLike.inner_apply, conj_trivial] at ϊ
  have ό := Measure.integral_comp_mul_left (g := λ t : ℝ ↦ cexp (↑(Ă y * t) * I) * κ (ź c t)) (a := 2 * π)
  rw [ĸ (by positivity : (0 : ℝ) < (2 * π)⁻¹)] at ό
  rw [show (λ ξ : ℝ ↦ cexp (↑(2 * π * (Ă y * ξ)) * I) * κ (ź c (2 * π * ξ))) =
      λ ξ : ℝ ↦ cexp (↑(Ă y * (2 * π * ξ)) * I) * κ (ź c (2 * π * ξ)) by ext ξ; rw [show 2 * π * (Ă y * ξ) = Ă y * (2 * π * ξ) by ring], ό] at ϊ
  have ϓ := congr_arg ((y : ℂ) ^ (c : ℂ) * ·) ϊ
  have ϑ : (y : ℂ) ^ (c : ℂ) * ((2 * π)⁻¹ • ∫ t : ℝ, cexp (↑(Ă y * t) * I) * κ (ź c t)) =
      (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ ź c t * κ (ź c t) := by
    rw [real_smul, ← mul_assoc, mul_comm ((y : ℂ) ^ (c : ℂ)), mul_assoc, ← integral_const_mul]
    simp only [one_div, ofReal_inv, ofReal_mul, ofReal_ofNat]
    congr 1; refine integral_congr_ae (Ĝ λ t ↦ ?_)
    dsimp only; rw [← mul_assoc]; congr 1
    rw [cpow_def_of_ne_zero (Ĥ ύ.ne'), cpow_def_of_ne_zero (Ĥ ύ.ne'),
      ← Complex.exp_add, ← ofReal_log ύ.le]; congr 1; dsimp [ź]; ring
  rw [ϑ] at ϓ; rw [ϓ]; dsimp only [h]
  by_cases ϋ : 1 ≤ y
  · simp only [ϋ, Đ ϋ, ↓reduceIte, mul_sub]
    rw [cpow_def_of_ne_zero (Ĥ ύ.ne'), ← ofReal_log ύ.le, ← Complex.exp_add, ← Complex.exp_add,
      show (Ă y : ℂ) * c + -(c : ℂ) * Ă y = 0 by ring,
      show (Ă y : ℂ) * c + -((c : ℂ) + 1) * Ă y = -(Ă y : ℂ) by ring,
      Complex.exp_zero, Complex.exp_neg, ← ofReal_exp, Real.exp_log ύ]
  · simp [ϋ, not_le.mpr (Real.log_neg ύ (not_le.mp ϋ))]
lemma Ń1 {c : ℝ} (ύ : 1 < c) (ϗ : c ≤ 2) :
    (∑' n : ℕ, ā n / (n : ℝ) ^ c) ≤ 6 / (c - 1) ^ 2 := by
  set d := (c - 1) / 2
  have ϑ : 0 < d := by positivity
  have ϐ : ∀ n : ℕ, ā n / (n : ℝ) ^ c ≤ (1 / d) * ((n : ℝ) ^ (1 + d))⁻¹ := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ϕ
    · simp; positivity
    have ϋ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ϕ)
    have ϖ : Ă (n : ℝ) ≤ (n : ℝ) ^ d / d := by
      have := Real.log_le_sub_one_of_pos (ċ ϋ d)
      rw [Real.log_rpow ϋ] at this; rw [le_div_iff₀ ϑ]; linarith
    refine (Ķ (ArithmeticFunction.vonMangoldt_le_log.trans ϖ) (by positivity)).trans_eq ?_
    rw [show (n : ℝ) ^ c = (n : ℝ) ^ d * (n : ℝ) ^ (1 + d) by rw [← ď ϋ]; congr 1; dsimp [d]; ring]
    field_simp [ϑ.ne', (ċ ϋ d).ne', (ċ ϋ (1 + d)).ne']
  have ό : Summable (λ n : ℕ ↦ ((n : ℝ) ^ (1 + d))⁻¹) := Real.summable_nat_rpow_inv.mpr (by linarith)
  have ϒ : (∑' n : ℕ, ((n : ℝ) ^ (1 + d))⁻¹) ≤ 1 + 1 / d := by
    rw [ό.tsum_eq_zero_add, show ((0 : ℕ) : ℝ) ^ (1 + d) = 0 by simp [Real.zero_rpow (by linarith : 1 + d ≠ 0)],
      inv_zero, zero_add]
    let f : ℝ → ℝ := λ x ↦ (x + 1) ^ (-(1 + d))
    have ϊ : (Ioi (0 : ℝ)).indicator f = λ x ↦ (Ioi (1 : ℝ)).indicator (λ y : ℝ ↦ y ^ (-(1 + d))) (x + 1) := by
      ext x; by_cases Ϗ : 0 < x <;> simp [f, indicator, mem_Ioi, Ϗ, show 1 < x + 1 ↔ 0 < x by constructor <;> intro h <;> linarith]
    have ϓ := (show AntitoneOn f (Ici 0) from λ x Ϗ y _ hxy ↦
      č (by linarith [mem_Ici.mp Ϗ]) (by linarith) (by linarith)).tsum_le_integral
        (by rw [← integrable_indicator_iff measurableSet_Ioi, ϊ]
            exact ((integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)).comp_add_right 1)
        (λ _ ϐ ↦ Ď (by linarith [mem_Ioi.mp ϐ]) _)
    have ώ : ∫ x in Ioi (0 : ℝ), f x = 1 / d := by
      rw [← integral_indicator measurableSet_Ioi, ϊ, integral_add_right_eq_self,
        integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
        show -(1 + d) + 1 = -d by ring, Real.one_rpow]; field_simp [ϑ.ne']
    rw [show f 0 = 1 by simp [f], ώ] at ϓ
    rwa [show (λ n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 + d))⁻¹) = λ n : ℕ ↦ f n by
      ext n; dsimp [f]; rw [Real.rpow_neg (by positivity)]; push_cast; rfl]
  have ϔ : 0 < c - 1 := sub_pos.mpr ύ
  exact ((Ń8 ύ).tsum_le_tsum ϐ (ό.mul_left _)).trans <|
    (tsum_mul_left.le.trans (ă ϒ (by positivity))).trans <| by
      rw [show 1 / d * (1 + 1 / d) = 2 * (c + 1) / (c - 1) ^ 2 by dsimp [d]; field_simp [ϔ.ne']; ring]
      gcongr; linarith
lemma Ń2 {q : ℕ} [Ć q] (χ : Ā q) {X c : ℝ} (ϛ : 1 ≤ X) (ϓ : 1 < c) :
    Ń5 χ X = (1 / (2 * π : ℂ)) * ∫ t : ℝ, Ń7 χ (ź c t) * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) := by
  have ϊ : 0 < X := ĭ ϛ
  have ϋ : 0 < c := zero_lt_one.trans ϓ
  let F : ℕ → ℝ → ℂ := λ n t ↦
    LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n * (X : ℂ) ^ (ź c t + 1) * κ (ź c t)
  have Ϙ : ∀ n, AEStronglyMeasurable (F n) volume := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ό
    · simp [F, LSeries.term]; exact aestronglyMeasurable_const
    refine Continuous.aestronglyMeasurable ?_
    dsimp [F, κ]; simp only [LSeries.term_of_ne_zero ό]
    have ϐ : Continuous (λ t : ℝ ↦ (n : ℂ) ^ ź c t) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr ό))
    have Ϝ : Continuous (λ t : ℝ ↦ (X : ℂ) ^ (ź c t + 1)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Ĥ ϊ.ne'))
    exact ((continuous_const.div ϐ λ _ ↦ by rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr ό)]; exact Complex.exp_ne_zero _).mul Ϝ).mul
      (Continuous.inv₀ (by fun_prop) λ t ↦ mul_ne_zero (Ń9 ϋ t) (ł7 ϋ t))
  have ϙ : (∑' n : ℕ, ∫⁻ t, ‖F n t‖ₑ) ≠ ⊤ := by
    have ϖ : ∀ n, ∫⁻ t, ‖F n t‖ₑ ≤
        ENNReal.ofReal ((ā n / (n : ℝ) ^ c) * X ^ (c + 1)) * ∫⁻ t, ENNReal.ofReal ((c ^ 2 + t ^ 2)⁻¹) := λ n ↦ by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono λ t ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity [Ĉ n]), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [F]; rw [ē, ē, ě ϊ]
      simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
      exact Ġ (Ą (ń4 χ t n) (by positivity)) (ń5 ϋ t) (Ĕ _) (by positivity)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum ϖ)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_
      ((hasFiniteIntegral_iff_ofReal (Ĝ λ _ ↦ by positivity)).mp (ł8 ϋ).hasFiniteIntegral).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (λ n ↦ by positivity [Ĉ n]) ((Ń8 ϓ).mul_right _)]
    exact ENNReal.ofReal_ne_top
  have ϑ := (MeasureTheory.integral_tsum Ϙ ϙ).symm
  have ϕ : ∀ t : ℝ, (∑' n : ℕ, F n t) = Ń7 χ (ź c t) * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) := λ t ↦ by
    have ώ : 1 < (ź c t).re := by simp [ź, mul_re]; exact ϓ
    have ϗ : ∑' n : ℕ, LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n = Ń7 χ (ź c t) := by
      have ϐ := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ ώ
      rw [Ń7, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ ώ, Ċ χ ώ, ← ϐ]
      change LSeries _ _ = LSeries _ _; congr 1; funext k; simp [Pi.mul_apply, mul_comm]
    simp_rw [F, mul_assoc, tsum_mul_right, ϗ]
  simp_rw [ϕ] at ϑ
  rw [← ϑ, ← tsum_mul_left]
  have ϔ : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ t : ℝ, F n t =
      if n ∈ Ě 1 ⌊X⌋₊ then (ā n : ℂ) * χ n * ((X : ℂ) - n) else 0 := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ό
    · simp [F, LSeries.term]
    have Ϗ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ό)
    have Ϛ : (λ t : ℝ ↦ F n t) = λ t : ℝ ↦
        ((ā n : ℂ) * χ n * (X : ℂ)) * (((X / n : ℝ) : ℂ) ^ ź c t * κ (ź c t)) := by
      ext t; dsimp [F]; rw [LSeries.term_of_ne_zero ό]
      have hc' : (X : ℂ) ^ (ź c t + 1) / (n : ℂ) ^ ź c t = (X : ℂ) * ((X / n : ℝ) : ℂ) ^ ź c t := by
        rw [add_comm, cpow_add _ _ (Ĥ ϊ.ne'), cpow_one, mul_div_assoc]; congr 1
        rw [cpow_def_of_ne_zero (Ĥ ϊ.ne'), cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr ό),
          cpow_def_of_ne_zero (Ĥ (div_pos ϊ Ϗ).ne'), ← Complex.exp_sub,
          ← ofReal_log ϊ.le, ← ofReal_natCast, ← ofReal_log Ϗ.le,
          ← ofReal_log (div_pos ϊ Ϗ).le, Real.log_div ϊ.ne' Ϗ.ne']; congr 1; push_cast; ring
      rw [show (ā n : ℂ) * χ n / (n : ℂ) ^ ź c t * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) =
        (ā n : ℂ) * χ n * ((X : ℂ) ^ (ź c t + 1) / (n : ℂ) ^ ź c t) * κ (ź c t) by ring, hc']; ring
    rw [Ϛ, integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * π : ℂ)), mul_assoc, ń6 ϋ (div_pos ϊ Ϗ)]
    have ύ : 1 ≤ X / n ↔ n ∈ Ě 1 ⌊X⌋₊ := by
      rw [one_le_div Ϗ, Finset.mem_Icc, Nat.le_floor_iff ϊ.le]
      exact ⟨λ h ↦ ⟨Nat.one_le_iff_ne_zero.mpr ό, h⟩, λ h ↦ h.2⟩
    by_cases ϒ : n ∈ Ě 1 ⌊X⌋₊
    · simp only [ϒ, ύ.mpr ϒ, ↓reduceIte, ofReal_div, inv_div]; push_cast; field_simp [Ĥ ϊ.ne']
    · have ϐ : ¬ 1 ≤ X / n := λ h ↦ ϒ (ύ.mp h); simp [ϒ, ϐ]
  simp_rw [ϔ]
  rw [tsum_eq_sum (s := Ě 1 ⌊X⌋₊) (λ _ h ↦ if_neg h)]
  exact (Finset.sum_congr rfl λ _ h ↦ if_pos h).symm
lemma ń1 {q : ℕ} [Ć q] (χ : Ā q) (Ϣ : χ ≠ 1)
    {Y a c T M : ℝ} (ϛ : 1 ≤ Y) (Ϫ : 1 / 2 ≤ a) (Ϗ : a ≤ c) (ϊ : 1 < c) (ϟ : c ≤ 2)
    (Ϥ : 1 ≤ T) (ϥ : 0 ≤ M)
    (H : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) :
    ‖Ń5 χ Y‖ ≤ (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T + 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
  have ύ : 0 < Y := ĭ ϛ
  have ϋ : 0 < T := ĭ Ϥ
  have ϔ : 0 < c := zero_lt_one.trans ϊ
  let g : ℂ → ℂ := λ s ↦ Ń7 χ s * (Y : ℂ) ^ (s + 1) * κ s
  rw [Ń2 χ ϛ ϊ, ē]
  refine (į (Ĕ _) (by
    rw [one_div, norm_inv, ē, Complex.norm_ofNat, norm_real, Ē, ĸ pi_pos]
    exact inv_le_one_of_one_le₀ (by linarith [pi_gt_three]))).trans ?_
  have ϓ : ∀ t : ℝ, ‖g (ź c t)‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := λ t ↦ by
    have ϒ : 1 < (ź c t).re := by simp [ź, mul_re]; exact ϊ
    have Ϧ : ‖Ń7 χ (ź c t)‖ ≤ 6 / (c - 1) ^ 2 := by
      have ϖ := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ ϒ
      rw [Ń7, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ ϒ, Ċ χ ϒ,
        show -deriv (LSeries λ x ↦ χ ↑x) (ź c t) / LSeries (λ x ↦ χ ↑x) (ź c t) =
          ∑' n : ℕ, LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n by
            rw [← ϖ]; change LSeries _ _ = LSeries _ _; congr 1; funext k; simp [Pi.mul_apply, mul_comm]]
      have ϑ : Summable (λ n : ℕ ↦ ‖LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n‖) :=
        (Ń8 ϊ).of_norm_bounded λ n ↦ by rw [norm_norm]; exact ń4 χ t n
      exact (norm_tsum_le_tsum_norm ϑ).trans ((ϑ.tsum_le_tsum (ń4 χ t) (Ń8 ϊ)).trans (Ń1 ϊ ϟ))
    dsimp [g]; rw [ē, ē, ě ύ]
    simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
    exact Ġ (Ą Ϧ (by positivity)) (ń5 ϔ t) (Ĕ _) (by positivity)
  have ϙ : ∀ s : ℂ, 0 < s.re → χ.LFunction s ≠ 0 → DifferentiableAt ℂ g s := λ s hs hnz ↦ by
    have Ϛ := ĉ Ϣ
    change DifferentiableAt ℂ (λ z ↦ (-deriv χ.LFunction z / χ.LFunction z) * (Y : ℂ) ^ (z + 1) * (z * (z + 1))⁻¹) s
    exact (((Ϛ.deriv.differentiableAt.neg.div Ϛ.differentiableAt hnz).mul
      ((differentiableAt_id.add (differentiableAt_const 1)).const_cpow (Or.inl (Ĥ ύ.ne')))).mul
      ((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))).inv
        (mul_ne_zero (λ e ↦ by subst e; simp at hs) (λ e ↦ by have := congr_arg re e; simp at this; linarith))))
  have ό : Integrable (λ t : ℝ ↦ g (ź c t)) :=
    ((ł8 ϔ).const_mul _).mono'
      (continuous_iff_continuousAt.mpr λ t ↦ ContinuousAt.comp (f := ź c)
        (ϙ _ (by simp [ź, mul_re]; exact ϔ)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl Ϣ) (by simp [ź, mul_re]; exact ϊ.le))).continuousAt
        (by fun_prop)).aestronglyMeasurable (Ĝ ϓ)
  have ϗ : ∀ f : ℝ → ℂ, Integrable f → (∀ t : ℝ, ‖f t‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) →
      ‖∫ t in Ioi T, f t‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T := λ f hfi hfb ↦ by
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hfi.norm.integrableOn
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ϋ).const_mul _) measurableSet_Ioi λ t ώ ↦
        (hfb t).trans (ă (by
          rw [Real.rpow_neg (ϋ.trans ώ).le, Real.rpow_two]
          exact inv_anti₀ (sq_pos_of_pos (ϋ.trans ώ)) (by nlinarith)) (by positivity))).trans_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ϋ, show -(2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]; ring
  have ϝ : (∫ t : ℝ, g (ź c t)) =
      (∫ t in -T..T, g (ź c t)) + (∫ t in Iic (-T), g (ź c t)) + (∫ t in Ioi T, g (ź c t)) := by
    have ϖ := integral_add_compl measurableSet_Ioc ό (s := Ioc (-T) T)
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [show (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T by
        ext t; simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ioi]; constructor <;> intro h
        · by_cases ώ : t ≤ -T; exact Or.inl ώ; exact Or.inr (lt_of_not_ge λ ϕ ↦ h ⟨lt_of_not_ge ώ, ϕ⟩)
        · rcases h with h | h <;> intro ϕ <;> linarith [ϕ.1, ϕ.2],
      setIntegral_union (disjoint_left.mpr λ _ ϖ ϕ ↦ by simp only [mem_Iic, mem_Ioi] at ϖ ϕ; linarith)
        measurableSet_Ioi ό.integrableOn ό.integrableOn] at ϖ
    rw [← ϖ]; ring
  have ϐ := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (⟨a, -T⟩ : ℂ) (⟨c, T⟩ : ℂ)
    (λ s hs ↦ by
      simp only [mem_reProdIm, uIcc_of_le Ϗ, uIcc_of_le (show -T ≤ T by linarith)] at hs
      exact (ϙ s (by linarith [hs.1.1]) (H s hs.1.1 hs.1.2 (abs_le.mpr hs.2)).1).differentiableWithinAt)
  simp only [smul_eq_mul, show ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I = ź c t by intro; dsimp [ź]; ring,
    show ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I = ź a t by intro; dsimp [ź]; ring] at ϐ
  have Ϟ : (∫ t in -T..T, g (ź c t)) = (∫ t in -T..T, g (ź a t)) +
      I * (∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)) - I * (∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)) := by
    have ϣ := congr_arg ((-I) * ·) ϐ
    simp only [mul_zero, mul_add, mul_sub, neg_mul, ← mul_assoc, I_mul_I, neg_neg, one_mul] at ϣ
    linear_combination ϣ
  have ϧ : ‖∫ t in -T..T, g (ź a t)‖ ≤ 4 * M * Y ^ (a + 1) * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M * Y ^ (a + 1)) λ t ώ ↦ ?_).trans_eq
      (by rw [sub_neg_eq_add, ĸ (by linarith)]; ring)
    rw [uIoc_of_le (by linarith)] at ώ
    have Ϝ := (H (ź a t) (by simp [ź, mul_re]) (by simp [ź, mul_re]; exact Ϗ)
      (by simp only [ź, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul, zero_add]; exact abs_le.mpr ⟨ώ.1.le, ώ.2⟩)).2
    dsimp [g, Ń7, κ]; rw [ē, ē, norm_inv, ← ė, neg_div, norm_neg, ě ύ]
    simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
    have ϡ : 1 / 2 ≤ ‖ź a t‖ := by have := abs_re_le_norm (ź a t); simp [ź, mul_re] at this; linarith [le_abs_self a]
    have Ϡ : 1 ≤ ‖ź a t + 1‖ := by have := abs_re_le_norm (ź a t + 1); simp [ź, mul_re] at this; linarith [le_abs_self (a + 1)]
    exact (div_le_div₀ (by positivity) (Ą Ϝ (Ď ύ.le _)) (by norm_num : (0 : ℝ) < 1 / 2)
      (show 1 / 2 ≤ ‖ź a t * (ź a t + 1)‖ by rw [ē]; nlinarith)).trans_eq (by ring)
  have Ϙ : ∀ sgn : ℝ, |sgn| = T → ‖∫ x in a..c, g ((x : ℂ) + (sgn : ℂ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := λ sgn hsgn ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Y ^ (c + 1) / T ^ 2) λ x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le Ϗ] at hx
      have Ϝ := (H ((x : ℂ) + (sgn : ℂ) * I) (by simp [mul_re]; exact hx.1.le) (by simp [mul_re]; exact hx.2) (by simp [mul_im, hsgn])).2
      dsimp [g, Ń7, κ]; rw [ē, ē, norm_inv, ← ė, neg_div, norm_neg, ě ύ]
      simp only [add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
      have ϡ : T ≤ ‖(x : ℂ) + (sgn : ℂ) * I‖ := by simpa [mul_im, hsgn] using abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * I)
      have Ϡ : T ≤ ‖(x : ℂ) + (sgn : ℂ) * I + 1‖ := by simpa [mul_im, hsgn] using abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * I + 1)
      exact div_le_div₀ (by positivity) (Ġ Ϝ (Č ϛ (by linarith [hx.2])) (by positivity) ϥ)
        (by positivity) (by rw [ē, sq]; exact Ġ ϡ Ϡ ϋ.le (Ĕ _))
    · rw [Ę (sub_nonneg.mpr Ϗ)]
      exact (ă (show c - a ≤ 2 by linarith) (by positivity)).trans_eq (by ring)
  change ‖∫ t : ℝ, g (ź c t)‖ ≤ _; rw [ϝ]
  have Ϩ := ϗ _ ό ϓ
  have ϩ : ‖∫ t in Iic (-T), g (ź c t)‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T := by
    rw [show ∫ t in Iic (-T), g (ź c t) = ∫ t in Ioi T, g (ź c (-t)) by
      simpa using integral_comp_neg_Iic (-T) (λ t : ℝ ↦ g (ź c (-t)))]
    exact ϗ _ ό.comp_neg λ t ↦ by simpa [neg_sq] using ϓ (-t)
  have ϑ : ‖∫ t in -T..T, g (ź c t)‖ ≤ 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
    rw [Ϟ]
    have Ϭ : ‖I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := by
      rw [ē, norm_I, one_mul]; simpa using Ϙ (-T) (by rw [abs_neg, ĸ ϋ])
    have ϫ : ‖I * ∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := by
      rw [ē, norm_I, one_mul]; exact Ϙ T (ĸ ϋ)
    set H := M * Y ^ (c + 1) / T ^ 2
    linarith [Ī ((∫ t in -T..T, g (ź a t)) + I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I))
        (I * ∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)),
      ĩ (∫ t in -T..T, g (ź a t)) (I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)),
      show 4 * M * Y ^ (c + 1) / T ^ 2 = 4 * H by dsimp [H]; ring,
      show 2 * M * Y ^ (c + 1) / T ^ 2 = 2 * H by dsimp [H]; ring]
  set E := (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T
  linarith [ĩ ((∫ t in -T..T, g (ź c t)) + ∫ t in Iic (-T), g (ź c t)) (∫ t in Ioi T, g (ź c t)),
    ĩ (∫ t in -T..T, g (ź c t)) (∫ t in Iic (-T), g (ź c t)),
    show (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T = 2 * E by dsimp [E]; ring]
lemma Ŀ9
    (Ϗ : ∀ A B : ℝ, 0 < A → 0 < B →
      ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
        (q : ℝ) ≤ (Ă X) ^ B → ∀ s : ℂ, |s.re - 1| ≤ 1 / Real.sqrt (Ă X) →
        |s.im| ≤ (Ă X) ^ A →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.sqrt (Ă X)) :
    ∀ B A : ℝ, 0 < B → 0 < A → ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [Ć q] (χ : Ā q), χ.IsPrimitive → χ ≠ 1 →
        (q : ℝ) ≤ (Ă n) ^ B →
        ‖∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k‖ ≤ K * n / (Ă n) ^ A := by
  intro B A Ϫ ϶; refine ⟨1000, by norm_num, ?_⟩
  have ϥ : ∀ᶠ n : ℕ in atTop, 4 ≤ Ă (n : ℝ) :=
    (Real.tendsto_log_atTop.comp ğ).eventually (eventually_ge_atTop (4 : ℝ))
  have ϕ : ∀ᶠ n : ℕ in atTop, (Ă (n : ℝ)) ^ (A + 2) ≤ n := by
    filter_upwards [ğ.eventually
      (((isLittleO_log_rpow_rpow_atTop (A + 2) zero_lt_one).def zero_lt_one).and (ĳ (1 : ℝ)))] with n hn
    simpa [Real.norm_of_nonneg (Ď (Đ hn.2) _),
      Real.norm_of_nonneg (Į hn.2), Real.rpow_one] using hn.1
  have ύ : ∀ᶠ n : ℕ in atTop, (Ă (n : ℝ)) ^ (4 * A + 13) ≤ Real.exp (Real.sqrt (Ă (n : ℝ))) := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ğ)).eventually
        ((isLittleO_rpow_exp_atTop (8 * A + 26)).def zero_lt_one), ϥ] with n hu h4
    simp only [Function.comp_apply] at hu h4
    rw [Real.norm_of_nonneg (Ď (Real.sqrt_nonneg _) _), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hu
    rwa [show (Real.sqrt (Ă (n : ℝ))) ^ (8 * A + 26) = (Ă (n : ℝ)) ^ (4 * A + 13) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring] at hu
  filter_upwards [ğ.eventually (Ϗ (2 * A + 10) B (by linarith) Ϫ),
    ϥ, ϕ, ύ, eventually_ge_atTop 4] with n H hL4 ϕ ύ hn4
  intro q _ χ ϧ ϣ Ϧ
  set L := Ă (n : ℝ); set a := 1 - 1 / Real.sqrt L; set c := 1 + 1 / L
  set T := L ^ (2 * A + 10); set h := (n : ℝ) / L ^ (A + 2)
  set U := (n : ℝ) ^ 2 / L ^ (2 * A + 2); set V := (n : ℝ) / L ^ A
  have ϊ : 0 < L := by linarith
  have ϋ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ϴ : 0 ≤ U := by positivity
  have ϳ : 0 ≤ V := by positivity
  have ϛ : 2 ≤ Real.sqrt L := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have ϖ : Real.sqrt L ≤ L := by nlinarith [Real.sq_sqrt ϊ.le]
  have ϩ : 1 / 2 ≤ a := by dsimp [a]; linarith [ı (by norm_num) ϛ]
  have Ϡ : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr ϊ]
  have ϟ : c ≤ 2 := by dsimp [c]; linarith [(div_le_one ϊ).mpr (by linarith : 1 ≤ L)]
  have ϐ : 1 ≤ T := Real.one_le_rpow (by linarith) (by linarith)
  have ώ : 0 < h := by positivity
  have ϰ : 1 ≤ h := by dsimp [h]; rwa [one_le_div (by positivity)]
  have ϯ : h ≤ n := div_le_self ϋ.le (Real.one_le_rpow (by linarith) (by linarith))
  have Ϥ : ∀ Y : ℝ, (n : ℝ) ≤ Y → Y ≤ 2 * n → ‖Ń5 χ Y‖ ≤ 400 * U := λ Y hYn hY2 ↦ by
    have ϱ : 0 < Y := ϋ.trans_le hYn
    have ϵ := ń1 χ ϣ ((show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)).trans hYn) ϩ
      (by dsimp [a, c]; linarith [one_div_pos.mpr ϊ, one_div_pos.mpr (by linarith : 0 < Real.sqrt L)]) Ϡ ϟ ϐ
      (Real.sqrt_nonneg L) λ s ό ϔ Ϛ ↦
        H q χ ϣ ϧ Ϧ s (abs_le.mpr ⟨by linarith, by linarith [ı (by linarith) ϖ]⟩) Ϛ
    have ϡ : Y ^ (c + 1) ≤ 24 * (n : ℝ) ^ 2 := by
      have ό : Y ^ (c + 1) ≤ (2 : ℝ) ^ (c + 1) * (n : ℝ) ^ (c + 1) := by
        rw [← Real.mul_rpow (by norm_num) ϋ.le]; exact ķ (by positivity) hY2 (by linarith)
      have ϔ : (2 : ℝ) ^ (c + 1) ≤ 8 := (Č (by norm_num) (by linarith : c + 1 ≤ (3 : ℝ))).trans_eq (by norm_num)
      have Ϛ : (n : ℝ) ^ (c + 1) ≤ 3 * (n : ℝ) ^ 2 := by
        rw [show c + 1 = 2 + 1 / L by dsimp [c]; ring, ď ϋ, Real.rpow_two,
          Real.rpow_def_of_pos ϋ, mul_one_div_cancel ϊ.ne']
        nlinarith [Real.exp_one_lt_d9, sq_nonneg (n : ℝ)]
      exact ό.trans ((Ġ ϔ Ϛ (by positivity) (by norm_num)).trans_eq (by ring))
    have ϲ : Y ^ (a + 1) ≤ 4 * (n : ℝ) ^ 2 / Real.exp (Real.sqrt L) := by
      have ό : Y ^ (a + 1) ≤ (2 : ℝ) ^ (a + 1) * (n : ℝ) ^ (a + 1) := by
        rw [← Real.mul_rpow (by norm_num) ϋ.le]; exact ķ (by positivity) hY2 (by linarith)
      have ϔ : (2 : ℝ) ^ (a + 1) ≤ 4 := (Č (by norm_num)
        (by dsimp [a]; linarith [one_div_pos.mpr (by linarith : 0 < Real.sqrt L)] : a + 1 ≤ (2 : ℝ))).trans_eq (by norm_num)
      rw [show (n : ℝ) ^ (a + 1) = (n : ℝ) ^ 2 / Real.exp (Real.sqrt L) by
        rw [show a + 1 = 2 + -(1 / Real.sqrt L) by dsimp [a]; ring, ď ϋ, Real.rpow_two,
          Real.rpow_def_of_pos ϋ, show L * -(1 / Real.sqrt L) = -Real.sqrt L by
            field_simp [(by linarith : 0 < Real.sqrt L).ne']; linarith [Real.mul_self_sqrt ϊ.le],
          Real.exp_neg, ė]] at ό
      exact ό.trans ((Ą ϔ (by positivity)).trans_eq (by ring))
    have Ϯ : (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T ≤ 288 * U := by
      rw [show c - 1 = 1 / L by dsimp [c]; ring, one_div_pow, one_div, div_inv_eq_mul]
      have ό : L ^ (2 * A + 2) * L ^ 2 / T ≤ 1 := by
        rw [← Real.rpow_natCast L 2, ← ď ϊ, div_le_one (by positivity)]
        exact Č (by linarith) (by norm_num; linarith)
      refine ((Ķ (ă ϡ (by positivity)) (by positivity)).trans_eq ?_).trans
        ((ă ό (by positivity)).trans_eq (mul_one _))
      dsimp [U]; field_simp [(ċ ϊ (2 * A + 2)).ne', (ĭ ϐ).ne']; ring
    have ϭ : 4 * Real.sqrt L * Y ^ (a + 1) * T ≤ 16 * U := by
      have ϙ : L ^ (4 * A + 13) = L ^ (2 * A + 2) * L * L ^ (2 * A + 10) := by
        rw [show 4 * A + 13 = (2 * A + 2) + 1 + (2 * A + 10) by ring, ď ϊ, ď ϊ, Real.rpow_one]
      have ό : 4 * Real.sqrt L * Y ^ (a + 1) * T ≤ 4 * L * (4 * (n : ℝ) ^ 2 / Real.exp (Real.sqrt L)) * T := by gcongr
      refine (ό.trans_eq ?_).trans ((ă ((div_le_one (Real.exp_pos _)).mpr ύ) (by positivity)).trans_eq (mul_one _))
      dsimp [U, T]; rw [ϙ]; field_simp [(ċ ϊ (2 * A + 2)).ne', (Real.exp_pos _).ne']; ring
    have Ϭ : 4 * Real.sqrt L * Y ^ (c + 1) / T ^ 2 ≤ 48 * U := by
      have ό : L ^ (2 * A + 2) * L / T ^ 2 ≤ 1 / 2 := by
        dsimp [T]; rw [div_le_iff₀ (by positivity), ← Real.rpow_add_one ϊ.ne', ← Real.rpow_natCast _ 2, ← Real.rpow_mul ϊ.le]
        have ϸ : L ^ (2 * A + 2 + 1) * 2 ≤ L ^ (2 * A + 2 + 1 + 1) := by
          rw [Real.rpow_add_one ϊ.ne' (2 * A + 2 + 1)]; exact ă (by linarith) (Ď ϊ.le _)
        have Ϸ : L ^ (2 * A + 2 + 1 + 1) ≤ L ^ ((2 * A + 10) * (2 : ℝ)) :=
          Č (by linarith) (by linarith)
        rw [Nat.cast_ofNat]; linarith
      have ϔ : 4 * Real.sqrt L * Y ^ (c + 1) / T ^ 2 ≤ 4 * L * (24 * (n : ℝ) ^ 2) / T ^ 2 := by gcongr
      refine (ϔ.trans_eq ?_).trans ((ă ό (show 0 ≤ 96 * U by positivity)).trans_eq (by ring))
      dsimp [U]; field_simp [(ċ ϊ (2 * A + 2)).ne', (ĭ ϐ).ne']; ring
    linarith
  have Ϝ : n ≤ ⌊(n : ℝ) + h⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have Ϟ : (h : ℂ) * (∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k) =
      Ń5 χ ((n : ℝ) + h) - Ń5 χ (n : ℝ) -
      (∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)) := by
    dsimp [Ń5]; rw [Nat.floor_natCast,
      show Ě 1 ⌊(n : ℝ) + h⌋₊ = Ě 1 n ∪ Finset.Ioc n ⌊(n : ℝ) + h⌋₊ by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr λ _ a b ↦ by simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega),
      add_sub_right_comm, add_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl λ _ _ ↦ by push_cast; ring
  have Ϣ : ‖∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)‖ ≤
      h * ((h + 1) * Ă ((n : ℝ) + h)) := by
    refine (norm_sum_le _ _).trans ((Ļ (g := λ _ ↦ h * Ă ((n : ℝ) + h)) λ k hk ↦ ?_).trans ?_)
    · rw [Finset.mem_Ioc] at hk
      have ϝ : (k : ℝ) ≤ n + h := (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (by positivity))
      rw [ē, ē, norm_real, Ē, Ę (Ĉ k),
        show ((((n : ℝ) + h : ℝ) : ℂ) - k) = (((n : ℝ) + h - k : ℝ) : ℂ) by push_cast; ring,
        norm_real, Ē, Ę (by linarith)]
      have ό : ā k * ‖χ k‖ ≤ Ă ((n : ℝ) + h) :=
        (İ (Ĉ k) (χ.norm_le_one k)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (đ (Nat.cast_pos.mpr (by omega)) ϝ))
      exact (Ġ ό (show (n : ℝ) + h - k ≤ h by linarith [show (n : ℝ) < k from Nat.cast_lt.mpr hk.1])
        (by linarith) (Đ (by linarith))).trans_eq (mul_comm _ _)
    · rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      have Ϩ : ((⌊(n : ℝ) + h⌋₊ - n : ℕ) : ℝ) ≤ h + 1 := by rw [Nat.cast_sub Ϝ]; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ n + h)]
      exact (Ą Ϩ (ĕ ώ.le (Đ (by linarith)))).trans_eq (by ring)
  have ϑ := congr_arg norm Ϟ
  rw [ē, norm_real, Ē, ĸ ώ] at ϑ
  have ϓ : h * ‖∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k‖ ≤
      800 * U + h * ((h + 1) * Ă ((n : ℝ) + h)) := by
    linarith [Ϥ ((n : ℝ) + h) (by linarith) (by linarith), Ϥ (n : ℝ) le_rfl (by linarith),
      Ī (Ń5 χ ((n : ℝ) + h) - Ń5 χ (n : ℝ))
        (∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)),
      Ī (Ń5 χ ((n : ℝ) + h)) (Ń5 χ (n : ℝ))]
  have Ϙ : 800 * U / h = 800 * V := by
    dsimp [U, V, h]; rw [show L ^ (2 * A + 2) = L ^ A * L ^ (A + 2) by rw [← ď ϊ]; congr 1; ring]
    field_simp [ϋ.ne', (ċ ϊ A).ne', (ċ ϊ (A + 2)).ne']
  have ϫ : (h + 1) * Ă ((n : ℝ) + h) ≤ 4 * V := by
    have ό := đ (by positivity) (show (n : ℝ) + h ≤ 2 * n by linarith)
    rw [ĺ (by norm_num) ϋ.ne'] at ό
    have ϒ : Ă ((n : ℝ) + h) ≤ 2 * L := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine ((Ġ (show h + 1 ≤ 2 * h by linarith) ϒ (Đ (by linarith)) (by positivity)).trans_eq ?_).trans
      ((ă ((div_le_one ϊ).mpr (by linarith : 1 ≤ L)) (by positivity)).trans_eq (mul_one _))
    dsimp [h, V]; rw [show L ^ (A + 2) = L ^ A * L ^ 2 by rw [← Real.rpow_natCast L 2, ← ď ϊ]; push_cast; rfl]
    field_simp [(ċ ϊ A).ne', ϊ.ne']; ring
  have ϗ := (le_div_iff₀' ώ).mpr ϓ
  rw [add_div, mul_div_cancel_left₀ _ ώ.ne', Ϙ] at ϗ
  rw [show 1000 * (n : ℝ) / L ^ A = 1000 * V by dsimp [V]; ring]; linarith
end P
end

namespace V
open Filter Finset
open scoped Topology

lemma Ń0 (ϝ : ∀ B A : ℝ, 0 < B → 0 < A → ∃ K > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
    ∀ (d : ℕ) [Ć d] (χ : Ā d), χ.IsPrimitive → χ ≠ 1 → (d : ℝ) ≤ Ă X ^ B →
    ‖∑ n ∈ Icc 1 X, (ā n : ℂ) * χ n‖ ≤ K * X / Ă X ^ A) :
    ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Ă x ^ B → ∀ χ : Ā d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
    ‖∑ n ∈ Icc 1 y, (ā n : ℂ) * χ n‖ ≤ C * x / Ă x ^ A := by
  intro A B Ϛ Ϣ
  obtain ⟨K, Ϩ, h⟩ := ϝ (B + 1) A (by linarith) Ϛ
  obtain ⟨T, Ϡ⟩ := eventually_atTop.mp h
  refine ⟨max 1 (K * (2 : ℝ) ^ A), ĭ (le_max_left _ _), ?_⟩
  have ϥ := ğ.eventually (Real.tendsto_sqrt_atTop.eventually (ĳ (max 3 (T : ℝ))))
  have Ϥ := ğ.eventually (Real.tendsto_log_atTop.eventually (ĳ (2 * (2 : ℝ) ^ B)))
  have ϣ := ğ.eventually ((((isLittleO_log_rpow_rpow_atTop (A + 1) (by norm_num : (0 : ℝ) < 1 / 2)).def zero_lt_one).and (ĳ (1 : ℝ))).mono λ X hX ↦ by
    simpa only [Real.norm_of_nonneg (Ď (Đ hX.2) _), Real.norm_of_nonneg (Ď (Į hX.2) _), one_mul] using hX.1)
  filter_upwards [ϥ, Ϥ, ϣ] with x ϙ ϒ ϐ
  intro d ϧ ϗ χ ϕ ϛ y Ϝ
  let _ : Ć d := ⟨by omega⟩
  rw [← Real.sqrt_eq_rpow] at ϐ
  have Ϙ : 3 ≤ Real.sqrt x := (le_max_left 3 _).trans ϙ
  have ϑ : 0 < Real.sqrt x := by linarith
  have ϊ : 0 < (x : ℝ) := Real.sqrt_pos.mp ϑ
  have ύ : 0 < Ă x := Ĳ (by positivity : 0 < 2 * (2 : ℝ) ^ B) ϒ
  have Ϗ : (y : ℝ) ≤ x := Nat.cast_le.mpr Ϝ
  by_cases ώ : (y : ℝ) ≤ Real.sqrt x
  · have ϖ : ‖∑ n ∈ Icc 1 y, (ā n : ℂ) * χ n‖ ≤ Real.sqrt x * Ă x := by
      have ϔ : (1 : ℝ) ≤ x := by nlinarith [Real.sq_sqrt ϊ.le]
      refine (norm_sum_le _ _).trans ((Ļ (g := λ _ ↦ Ă x) λ n hn ↦ ?_).trans ?_)
      · rw [ē, Ĭ, Ē, Ę (Ĉ n)]
        exact (İ (Ĉ n) (χ.norm_le_one n)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (đ (Nat.cast_pos.mpr (mem_Icc.mp hn).1) ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans Ϗ)))
      · simpa [Nat.card_Icc] using Ą ώ (Đ ϔ)
    refine ϖ.trans ?_
    calc Real.sqrt x * Ă x
        ≤ ((x : ℝ) / Ă x ^ (A + 1)) * Ă x := Ą ((le_div_iff₀ (ċ ύ _)).mpr
          ((ă ϐ (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt ϊ.le))) ύ.le
      _ = (x : ℝ) / Ă x ^ A := by rw [ď ύ, Real.rpow_one]; field_simp
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_left ϊ.le (le_max_left _ _)
  · have ϓ : Real.sqrt x ≤ y := le_of_not_ge ώ
    have Ϧ : 3 ≤ (y : ℝ) := Ϙ.trans ϓ
    have ό : 0 < Ă y := Ĺ (by linarith)
    have ϋ : Ă x ≤ 2 * Ă y := by have h := đ ϑ ϓ; rw [Real.log_sqrt ϊ.le] at h; linarith
    have Ϟ : (d : ℝ) ≤ Ă y ^ (B + 1) := by
      calc (d : ℝ) ≤ Ă x ^ B := ϗ
        _ ≤ (2 * Ă y) ^ B := ķ ύ.le ϋ Ϣ.le
        _ = (2 : ℝ) ^ B * Ă y ^ B := Real.mul_rpow (by norm_num) ό.le
        _ ≤ Ă y * Ă y ^ B := Ą (by linarith) (by positivity)
        _ = Ă y ^ (B + 1) := by rw [ď ό, Real.rpow_one]; ring
    have ϡ := Ϡ y (by exact_mod_cast ((le_max_right 3 _).trans ϙ).trans ϓ) d χ ϕ ϛ Ϟ
    have ϟ : Ă x ^ A ≤ (2 : ℝ) ^ A * Ă y ^ A := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ό.le]; exact ķ ύ.le ϋ Ϛ.le
    refine ϡ.trans (le_trans (show K * y / Ă y ^ A ≤ K * (2 : ℝ) ^ A * x / Ă x ^ A from
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
        calc K * y * Ă x ^ A ≤ K * y * ((2 : ℝ) ^ A * Ă y ^ A) := ă ϟ (by positivity)
          _ = (K * (2 : ℝ) ^ A * Ă y ^ A) * y := by ring
          _ ≤ (K * (2 : ℝ) ^ A * Ă y ^ A) * x := ă Ϗ (by positivity)
          _ = K * (2 : ℝ) ^ A * x * Ă y ^ A := by ring))
      (by gcongr; exact le_max_right (1 : ℝ) _))
end V

end
theorem OMA_SW5_H1.sol :
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0:ℝ), ∀ᶠ x : ℕ in Filter.atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (Real.log x)^B →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
      ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤ C*x/(Real.log x)^A :=
  V.Ń0 (P.Ŀ9 B.ł1)

theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_case1Proof : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA_SW5_H1.sol


noncomputable section
namespace V
open MeasureTheory Real
open DirichletCharacter (IsPrimitive isPrimitive_def conductor_inv)
open scoped BigOperators Classical ComplexConjugate Convolution FourierTransform Interval
instance (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _
abbrev D := DirichletCharacter ℂ
abbrev Z := ZMod
abbrev Λ := ArithmeticFunction.vonMangoldt
abbrev μ : ArithmeticFunction ℝ := ArithmeticFunction.moebius
abbrev ζ : ArithmeticFunction ℝ := ArithmeticFunction.zeta
abbrev φ := Nat.totient
abbrev β := Nat.divisorsAntidiagonal
abbrev γ := @Nat.mem_divisorsAntidiagonal
abbrev η := @Nat.right_ne_zero_of_mem_divisorsAntidiagonal
abbrev θ := @ArithmeticFunction.mul_apply
abbrev κ := @mul_le_mul_of_nonneg_left
abbrev ν := @mul_le_mul_of_nonneg_right
abbrev σ := @mul_le_mul
abbrev τ := @mul_nonneg
abbrev ψ := @abs_of_nonneg
abbrev ω := Real.log_natCast_nonneg
abbrev Γ := @Real.log_le_log
abbrev Δ := @div_le_div_of_nonneg_right
abbrev Θ := @Finset.sum_congr
abbrev Ξ := @Finset.sum_le_sum
abbrev Φ := @Finset.sum_le_sum_of_subset_of_nonneg
abbrev Ψ := @Finset.mem_Icc
abbrev Ω := @Finset.mem_filter
abbrev υ := @Finset.mem_range
abbrev ς := @norm_sum_le
abbrev Α := @pow_le_pow_left₀
abbrev Β := Real.fourierChar
abbrev Ε := @ZMod.stdAddChar
abbrev Ζ := @ArithmeticFunction.vonMangoldt_nonneg
abbrev Η := @ArithmeticFunction.vonMangoldt_le_log
abbrev Κ := ArithmeticFunction.moebius_eq_or
abbrev Μ := @ArithmeticFunction.zeta_apply_ne
abbrev Ν := @DirichletCharacter.norm_le_one
abbrev Ο := @norm_nonneg
abbrev Ρ := @sq_nonneg
abbrev Τ := @Real.sqrt_nonneg
abbrev Υ := @Real.sqrt_le_sqrt
abbrev Χ := @Complex.normSq_eq_conj_mul_self
abbrev À := @Nat.le_div_iff_mul_le
abbrev Á := @Nat.pos_of_ne_zero
abbrev Â := @MeasureTheory.integral_indicator
abbrev Ã := @norm_mul
abbrev Ä := @Finset.mul_sum
abbrev Å := @Finset.sum_mul
abbrev Æ := @Finset.sum_nonneg
abbrev Ç := @Finset.sum_eq_zero
abbrev È := @Finset.sum_add_distrib
abbrev É := @Complex.norm_real
abbrev Ê := @Complex.ofReal_sum
abbrev Ë := @Complex.ofReal_mul
abbrev Ì := Complex.I
abbrev Í := Complex.exp
abbrev Î := @Complex.normSq_eq_norm_sq
abbrev Ï := @Complex.norm_conj
abbrev Ð := @Nat.mul_comm
abbrev Ñ := @Nat.mul_pos
abbrev Ò := @Nat.ne_of_gt
abbrev Ó := @Nat.cast_mul
abbrev Ô := @Nat.one_le_iff_ne_zero
abbrev Õ := @Nat.le_of_lt_succ
abbrev Ö := @Nat.le_mul_of_pos_right
abbrev Ø := @Nat.lt_floor_add_one
abbrev Ù := ArithmeticFunction.vonMangoldt_mul_zeta
abbrev Ú := Real.continuous_fourierChar
abbrev Û := @Circle.smul_def
abbrev Ü := @Nat.pow_log_le_self
abbrev Ý := @Real.log_nonneg
abbrev Þ := @Real.log_mul
abbrev ß := @Real.sqrt_eq_rpow
abbrev à := @Real.sq_sqrt
abbrev á := @Real.rpow_mul
abbrev â := @Finset.sum_comm
abbrev ã := @Finset.le_sup'
abbrev ä := @norm_add_le
abbrev å := @pow_nonneg
abbrev æ := @MeasureTheory.ae_of_all
abbrev ç := @Finset.sum_filter
abbrev è := @Real.log_le_sub_one_of_pos
abbrev é := @Real.mul_self_sqrt
abbrev ê := @nsmul_eq_mul
section
open Finset

lemma č
    {A : Type*} [AddCommMonoid A] (F : ℕ → ℕ → A) (y : ℕ) :
    ∑ n ∈ Icc 1 y, ∑ pr ∈ β n,
        F pr.1 pr.2 =
      ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), F m k := by
  classical
  rw [sum_sigma', sum_sigma']
  apply sum_bij
    (fun x _ => Sigma.mk x.2.1 x.2.2)
  · intro x hx
    rcases mem_sigma.1 hx with ⟨hn, hp⟩
    rcases γ.1 hp with ⟨a, hn0⟩
    have g : Ne x.2.1 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have h : Ne x.2.2 0 := η hp
    apply mem_sigma.2
    constructor
    · exact Ψ.2 ⟨Ô.2 g, by
        calc
          x.2.1 ≤ x.2.1 * x.2.2 :=
            Ö x.2.1 (Á h)
          _ = x.1 := a
          _ ≤ y := (Ψ.1 hn).2⟩
    · apply Ψ.2
      constructor
      · exact Ô.2 h
      · apply (À (Á g)).2
        simpa [Ð, a] using (Ψ.1 hn).2
  · intro x hx z hz f
    rcases x with ⟨n, ⟨m, k⟩⟩
    rcases z with ⟨n', ⟨m', k'⟩⟩
    simp only [Sigma.mk.injEq] at f
    rcases f with ⟨rfl, rfl⟩
    have e := (γ.1
      (mem_sigma.1 hx).2).1
    have d := (γ.1
      (mem_sigma.1 hz).2).1
    have i : n = n' := e.symm.trans d
    cases i
    rfl
  · intro z hz
    rcases z with ⟨m, k⟩
    rcases mem_sigma.1 hz with ⟨hm, hk⟩
    have b : 0 < m := (Ψ.1 hm).1
    have c : 0 < k := (Ψ.1 hk).1
    have a : m * k ≤ y :=
      (by
        have := (À b).1 (Ψ.1 hk).2
        simpa [Ð] using this)
    refine ⟨Sigma.mk (m * k) (m, k), ?_, ?_⟩
    · apply mem_sigma.2
      constructor
      · exact Ψ.2 ⟨Ñ b c, a⟩
      · exact γ.2 ⟨rfl,
          (Ñ b c).ne'⟩
    · rfl
  · intro x hx
    rfl

def ë (q : ℕ) : Finset (D q) := by
  classical
  exact univ.filter IsPrimitive
def ô (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    (χ : D q) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)), a n * χ (n : Z q)
def ù {q : ℕ} (a : (Z q)ˣ → ℂ)
    (χ : D q) : ℂ := by
  letI : Fintype (Z q)ˣ := Fintype.ofFinite _
  exact ∑ x, a x * χ (x : Z q)

def ð (a b : ℕ → ℂ)
    (M N Y q : ℕ) (χ : D q) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
    if m * n ≤ Y then a m * b n * χ ((m * n : ℕ) : Z q) else 0
def Ė (a b : ℕ → ℂ)
    (M N X : ℕ) {q : ℕ} (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖ð a b M N Y q χ‖
def ą (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, ‖a m‖ ^ 2
def ċ (a : ℕ → ℂ) (n : ℤ) : ℂ :=
  a n.toNat
def ñ (a : ℕ → ℂ) (M q : ℕ)
    (χ : D q) : ℂ :=
  ô (ċ a) 0 M q χ
def ú (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc (0 : ℤ) (M : ℤ), ‖ċ a n‖ ^ 2
def ě (a b : ℕ → ℂ) (M N q : ℕ)
    (χ : D q) : ℂ :=
  ñ a M q χ * ñ b N q χ

lemma aj {q : ℕ} [NeZero q] (x : Z q) :
    star (Ε x) = Ε (-x) := by
  have a : 0 < ringChar (Z q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Á (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply a (φ := Ε) x)
lemma ab {q : ℕ} [NeZero q] (x y : Z q) :
    (∑ a : Z q,
        star (Ε (x * a)) * Ε (y * a)) =
      if x = y then (q : ℂ) else 0 := by
  have b (a : Z q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [aj, ← AddChar.map_add_eq_mul, b]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := Z q) (R' := ℂ) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
def Ĝ {q : ℕ} [NeZero q] (f : Z q → ℂ)
    (a : Z q) : ℂ :=
  ∑ x, f x * Ε (x * a)
lemma bd {q : ℕ} [NeZero q] (f : Z q → ℂ) :
    (∑ a : Z q, star (Ĝ f a) * Ĝ f a) =
      (q : ℂ) * ∑ x, star (f x) * f x := by
  classical
  unfold Ĝ
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, x]
    rw [â]
  have b (a x y : Z q) :
      star (Ε (x * a)) * star (f x) *
          (f y * Ε (y * a)) =
        (star (f x) * f y) *
          (star (Ε (x * a)) * Ε (y * a)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ab]
  simp [mul_ite]
  rw [← Å]
  ring

lemma ay (q : ℕ) (f : D q → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) :
    ∑ χ ∈ ë q, f χ ≤ ∑ χ, f χ := by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s := ë q) hf
lemma a1 {q : ℕ} (χ : D q)
    (x : (Z q)ˣ) :
    star (χ (x : Z q)) = χ ((x : Z q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
lemma ū {q : ℕ} [NeZero q]
    (x y : (Z q)ˣ) :
    (∑ χ : D q,
        star (χ (x : Z q)) * χ (y : Z q)) =
      if x = y then ((φ q) : ℂ) else 0 := by
  simp_rw [a1]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
      x.isUnit (y : Z q))
lemma b7 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q,
        star (ù a χ) * ù a χ) =
      ((φ q) : ℂ) * ∑ x, star (a x) * a x := by
  classical
  unfold ù
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, y]
    rw [â]
  have b (χ : D q) (x y : (Z q)ˣ) :
      star (χ (x : Z q)) * star (a x) *
          (a y * χ (y : Z q)) =
        (star (a x) * a y) *
          (star (χ (x : Z q)) * χ (y : Z q)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ū]
  simp [mul_ite]
  rw [← Å]
  ring
lemma a6 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q, ‖ù a χ‖ ^ 2) =
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Î]
  push_cast
  simpa only [Χ, RCLike.star_def] using
    (b7 a)
lemma Ŭ {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    ∑ χ ∈ ë q, ‖ù a χ‖ ^ 2 ≤
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ ≤ ∑ χ : D q,
        ‖ù a χ‖ ^ 2 :=
      ay q _ (fun χ => Ρ ‖ù a χ‖)
    _ = _ := a6 a

lemma ō {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ x : Z q, star (χ x) * χ x) = ((φ q) : ℂ) := by
  calc
    _ = ∑ x : Z q, (star χ * χ) x := by
      simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : Z q, (1 : D q) x := by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      convert ZMod.card_units_eq_totient q
lemma ak {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      (q : ℂ) * ((φ q) : ℂ) := by
  calc
    _ = ∑ a : Z q,
        star (Ĝ (fun x => χ x) a) *
          Ĝ (fun x => χ x) a := by
      simp only [Ĝ, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : ℂ) * ∑ x : Z q, star (χ x) * χ x :=
      bd (fun x => χ x)
    _ = _ := by rw [ō]
lemma Ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive Ε c]
  simp_rw [star_mul]
  have b (a : Z q) :
      star (gaussSum χ Ε) * star (χ⁻¹ a) *
          (χ⁻¹ a * gaussSum χ Ε) =
        (star (χ⁻¹ a) * χ⁻¹ a) *
          (star (gaussSum χ Ε) * gaussSum χ Ε) := by
    ring
  simp_rw [b]
  rw [← Å]
  rw [ō (χ := χ⁻¹)]
lemma Ō {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    star (gaussSum χ Ε) * gaussSum χ Ε =
      (q : ℂ) := by
  have b : ((φ q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  apply mul_left_cancel₀ b
  calc
    ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) =
      ∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a) :=
      (Ŗ c).symm
    _ = (q : ℂ) * ((φ q) : ℂ) := ak χ
    _ = ((φ q) : ℂ) * (q : ℂ) := by ring
lemma ż {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    Complex.normSq (gaussSum χ Ε) = (q : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [Χ]
  simpa only [RCLike.star_def] using Ō a
lemma ļ {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    ‖gaussSum χ Ε‖ ^ 2 = (q : ℝ) := by
  rw [← Î]
  exact ż a

lemma be {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (k : ι → ι → ℝ) (hk : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ k i j)
    (d : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    {B : ℝ} (c : ∀ i ∈ s, ∑ j ∈ s, k i j ≤ B) (b : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j ≤
      B * ∑ i ∈ s, b i ^ 2 := by
  have a (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      2 * (b i * b j * k i j) ≤ b i ^ 2 * k i j + b j ^ 2 * k i j := by
    have g : 2 * (b i * b j) ≤ b i ^ 2 + b j ^ 2 := by
      nlinarith [Ρ (b i - b j)]
    nlinarith [ν g (hk i hi j hj)]
  have e (j : ι) (hj : j ∈ s) : ∑ i ∈ s, k i j ≤ B := by
    calc
      ∑ i ∈ s, k i j = ∑ i ∈ s, k j i := by
        apply Θ rfl
        intro i hi
        exact d i hi j hj
      _ ≤ B := c j hj
  have f :
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) ≤
        2 * (B * ∑ i ∈ s, b i ^ 2) := by
    calc
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) =
          ∑ i ∈ s, ∑ j ∈ s, 2 * (b i * b j * k i j) := by
        simp_rw [Ä]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s,
          (b i ^ 2 * k i j + b j ^ 2 * k i j) := by
        exact Ξ fun i hi => Ξ fun j hj =>
          a i hi j hj
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ i ∈ s, ∑ j ∈ s, b j ^ 2 * k i j) := by
        simp_rw [È, Ä]
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ j ∈ s, b j ^ 2 * ∑ i ∈ s, k i j) := by
        congr 1
        rw [â]
        simp_rw [Ä]
      _ ≤ (∑ i ∈ s, b i ^ 2 * B) + (∑ j ∈ s, b j ^ 2 * B) := by
        apply add_le_add
        · exact Ξ fun i hi =>
            κ (c i hi) (Ρ (b i))
        · exact Ξ fun j hj =>
            κ (e j hj) (Ρ (b j))
      _ = 2 * (B * ∑ i ∈ s, b i ^ 2) := by
        simp_rw [← Å]
        ring
  linarith

lemma ŵ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ) :
    (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℝ) : ℂ) =
      ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
        ∑ r ∈ sr, conj (A r i) * A r j := by
  have a (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [a]
  simp_rw [map_sum, map_mul, Å, Ä]
  rw [â]
  apply Θ rfl
  intro i hi
  rw [â]
  apply Θ rfl
  intro j hj
  apply Θ rfl
  intro r hr
  ring
lemma Ŷ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ)
    (k : ι → ι → ℝ)
    (hk : ∀ i ∈ si, ∀ j ∈ si, 0 ≤ k i j)
    (c : ∀ i ∈ si, ∀ j ∈ si, k i j = k j i)
    {B : ℝ} (e : ∀ i ∈ si, ∑ j ∈ si, k i j ≤ B)
    (d : ∀ i ∈ si, ∀ j ∈ si,
      ‖∑ r ∈ sr, conj (A r i) * A r j‖ ≤ k i j) :
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 ≤
      B * ∑ i ∈ si, ‖b i‖ ^ 2 := by
  let G : ℂ := ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
    ∑ r ∈ sr, conj (A r i) * A r j
  have a := ŵ sr si A b
  change ((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ) = G at a
  have f : ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := by
    calc
      ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 =
          (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ)).re :=
        (Complex.ofReal_re _).symm
      _ = G.re := congrArg Complex.re a
  calc
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := f
    _ ≤ ‖G‖ := Complex.re_le_norm G
    _ ≤ ∑ i ∈ si, ‖∑ j ∈ si, conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact ς _ _
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact Ξ fun i hi => ς _ _
    _ = ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ *
          ‖∑ r ∈ sr, conj (A r i) * A r j‖ := by
      apply Θ rfl
      intro i hi
      apply Θ rfl
      intro j hj
      simp only [Ã, Ï]
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ * k i j := by
      exact Ξ fun i hi => Ξ fun j hj =>
        κ (d i hi j hj)
          (τ (Ο _) (Ο _))
    _ ≤ B * ∑ i ∈ si, ‖b i‖ ^ 2 :=
      be si k hk c e (fun i => ‖b i‖)
lemma Ű {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (he : Function.Injective e)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ a, g (e a) ≤ ∑ b, g b := by
  have c : univ.image e ⊆ (univ : Finset β) := by
    exact fun b hb => Finset.mem_univ b
  calc
    ∑ a, g (e a) = ∑ b ∈ univ.image e, g b :=
      (sum_image he.injOn).symm
    _ ≤ ∑ b, g b :=
      Φ c (by
        intro b hb d
        exact hg b)

lemma a7 {D : ℕ} (hD : 0 < D) {z : ℚ}
    (e : z.den ≤ D) (hz : Ne z 0) :
    (1 : ℝ) / (D : ℝ) ≤ |(z : ℝ)| := by
  have b : 1 ≤ z.num.natAbs :=
    Ô.2 (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hz))
  have f : (1 : ℝ) ≤ |(z.num : ℝ)| := by
    calc
      (1 : ℝ) ≤ (z.num.natAbs : ℝ) := by exact_mod_cast b
      _ = |(z.num : ℝ)| := by simp
  have d : 0 < (D : ℝ) := by exact_mod_cast hD
  have a : 0 < (z.den : ℝ) := by exact_mod_cast z.den_pos
  have c : (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := by
    gcongr
  calc
    (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := c
    _ ≤ |(z.num : ℝ)| / (z.den : ℝ) := by gcongr
    _ = |(z : ℝ)| := by
      rw [Rat.cast_def, abs_div, abs_of_pos a]
lemma az {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (hx : x.den ≤ Q) (hy : y.den ≤ Q) (c : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(x : ℝ) - (y : ℝ)| := by
  let z : ℚ := x - y
  have d : Ne z 0 := sub_ne_zero.2 c
  have b : z.den ≤ x.den * y.den :=
    Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have a : z.den ≤ Q ^ 2 := by
    calc
      z.den ≤ x.den * y.den := b
      _ ≤ Q * Q := Nat.mul_le_mul hx hy
      _ = Q ^ 2 := by ring
  simpa [z, Nat.cast_pow] using
    a7 (D := Q ^ 2) (Nat.pow_pos hQ) a d
def ĩ (x y : ℚ) : ℝ :=
  min |(x : ℝ) - (y : ℝ)| (1 - |(x : ℝ) - (y : ℝ)|)
lemma b0 {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (o : 0 ≤ x) (k : x < 1) (n : 0 ≤ y) (m : y < 1)
    (e : x.den ≤ Q) (c : y.den ≤ Q) (j : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ x y := by
  have f := az hQ e c j
  have a : |x - y| < (1 : ℚ) := by
    rw [abs_lt]
    constructor <;> linarith
  let w : ℚ := 1 - |x - y|
  have d : 0 < w := sub_pos.2 a
  have i : w.den ≤ Q ^ 2 := by
    have g : (x - y).den ≤ Q ^ 2 := by
      apply Nat.le_trans
      · exact Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      · simpa [pow_two] using Nat.mul_le_mul e c
    simpa [w] using g
  have b : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(w : ℝ)| := by
    simpa only [Nat.cast_pow] using
      a7 (D := Q ^ 2) (Nat.pow_pos hQ) i d.ne'
  have h : |(w : ℝ)| = 1 - |(x : ℝ) - (y : ℝ)| := by
    rw [abs_of_pos]
    · simp [w]
    · exact_mod_cast d
  rw [ĩ, le_min_iff]
  exact And.intro f (h ▸ b)

def ø {q : ℕ} (a : (Z q)ˣ) : ℚ :=
  (a.1.val : ℚ) / (q : ℚ)
lemma ł {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    Nat.Coprime a.1.val q := by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit
lemma bf {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).den = q := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  have d : ((ø a).den : ℤ) = (q : ℤ) := by
    simpa [ø] using Rat.den_div_eq_of_coprime b c
  exact Int.ofNat_inj.1 d
lemma a8 {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).num = (a.1.val : ℤ) := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  simpa [ø] using Rat.num_div_eq_of_coprime b c
abbrev Ā (Q : ℕ) :=
  Sigma fun q : {q : ℕ // q ∈ Icc 1 Q} => (Z q.1)ˣ
def í {Q : ℕ} (i : Ā Q) : ℚ :=
  ø i.2
lemma Ő {Q : ℕ} (i : Ā Q) :
    (í i).den = i.1.1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  exact bf i.2
lemma ĝ {Q : ℕ} (i : Ā Q) :
    0 ≤ í i := by
  unfold í ø
  positivity
lemma Ğ {Q : ℕ} (i : Ā Q) :
    í i < 1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  unfold í ø
  rw [div_lt_one]
  · exact_mod_cast ZMod.val_lt i.2.val
  · exact_mod_cast NeZero.pos i.1.1
lemma ī (Q : ℕ) :
    Function.Injective (í (Q := Q)) := by
  intro x y g
  have e : 0 < x.1.1 := (Ψ.1 x.1.2).1
  have f : 0 < y.1.1 := (Ψ.1 y.1.2).1
  let _ : NeZero x.1.1 := ⟨e.ne'⟩
  let _ : NeZero y.1.1 := ⟨f.ne'⟩
  have i : x.1.1 = y.1.1 := by
    calc
      x.1.1 = (í x).den := (Ő x).symm
      _ = (í y).den := congrArg Rat.den g
      _ = y.1.1 := Ő y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at i
          have k : q = r := Subtype.ext i
          subst r
          have h : (a.1.val : ℤ) = (b.1.val : ℤ) := by
            calc
              (a.1.val : ℤ) = (ø a).num := (a8 a).symm
              _ = (ø b).num := congrArg Rat.num g
              _ = (b.1.val : ℤ) := a8 b
          have d : a.1.val = b.1.val := Int.ofNat_inj.1 h
          have c : a.val = b.val := ZMod.val_injective q.1 d
          have j : a = b := Units.ext c
          subst b
          rfl
lemma ű {Q : ℕ} (hQ : 0 < Q)
    {x y : Ā Q} (b : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ (í x) (í y) := by
  apply b0 hQ
  · exact ĝ x
  · exact Ğ x
  · exact ĝ y
  · exact Ğ y
  · rw [Ő]
    exact (Ψ.1 x.1.2).2
  · rw [Ő]
    exact (Ψ.1 y.1.2).2
  · intro a
    exact b (ī Q a)

def ì (x : ℝ) : ℂ :=
  circleMap 0 1 (2 * π * x)
@[simp]
lemma ŷ (x : ℝ) : ‖ì x‖ = 1 := by
  simp [ì]
@[simp]
lemma bp : ì 0 = 1 := by
  simp [ì, circleMap_zero]
lemma ē (x y : ℝ) :
    ì (x + y) = ì x * ì y := by
  simpa [ì, mul_add] using
    (circleMap_zero_mul 1 1 (2 * π * x) (2 * π * y)).symm
lemma š (n : ℕ) (x : ℝ) :
    ì ((n : ℝ) * x) = ì x ^ n := by
  rw [ì, ì, circleMap_zero, circleMap_zero]
  norm_num
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
@[simp]
lemma bq : ì 1 = 1 := by
  simp [ì, circleMap_zero, Complex.exp_two_pi_mul_I]
@[simp]
lemma b8 (n : ℕ) : ì (n : ℝ) = 1 := by
  calc
    ì (n : ℝ) = ì ((n : ℝ) * 1) := by simp
    _ = ì 1 ^ n := š n 1
    _ = 1 := by simp
@[simp]
lemma į (x : ℝ) :
    conj (ì x) = ì (-x) := by
  rw [ì, ì, conj_circleMap_zero]
  congr 2
  ring
def ò (N : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range N, ì ((j : ℝ) * x)
lemma bo (N : ℕ) (x : ℝ) :
    conj (ò N x) = ò N (-x) := by
  simp [ò, į]
lemma bg (N : ℕ) (x : ℝ) :
    ò N (1 - x) = conj (ò N x) := by
  rw [ò, ò]
  simp_rw [map_sum]
  apply Θ rfl
  intro j hj
  calc
    ì ((j : ℝ) * (1 - x)) =
        ì ((j : ℝ) + (-((j : ℝ) * x))) := by
      congr 1
      ring
    _ = ì (j : ℝ) * ì (-((j : ℝ) * x)) :=
      ē _ _
    _ = 1 * conj (ì ((j : ℝ) * x)) := by
      rw [b8, į]
    _ = conj (ì ((j : ℝ) * x)) := one_mul _
@[simp]
lemma Ž (N : ℕ) (x : ℝ) :
    ‖ò N (-x)‖ = ‖ò N x‖ := by
  rw [← bo]
  exact Ï _
@[simp]
lemma al (N : ℕ) (x : ℝ) :
    ‖ò N (1 - x)‖ = ‖ò N x‖ := by
  rw [bg]
  exact Ï _
@[simp]
lemma ž (N : ℕ) (x : ℝ) :
    ‖ò N |x|‖ = ‖ò N x‖ := by
  by_cases a : 0 ≤ x
  · rw [ψ a]
  · rw [abs_of_neg (lt_of_not_ge a), Ž]
def þ (x : ℝ) : ℝ := min |x| (1 - |x|)
lemma b9 {x : ℝ} (b : Ne x 0) (a : |x| < 1) :
    0 < þ x := by
  rw [þ, lt_min_iff]
  exact And.intro (abs_pos.2 b) (sub_pos.2 a)
def ā (N : ℕ) (x : ℝ) : ℝ :=
  (2 / (N : ℝ)) * ‖ò N x‖ ^ 2
@[simp]
lemma af (N : ℕ) (x : ℝ) :
    ā N (-x) = ā N x := by
  unfold ā
  rw [Ž]
lemma b1 (N : ℕ) (x : ℝ) :
    0 ≤ ā N x := by
  unfold ā
  positivity
@[simp]
lemma br (x : ℝ) : ā 0 x = 0 := by
  simp [ā]
lemma bh (N : ℕ) (x : ℝ) :
    ‖ò N x‖ ≤ N := by
  calc
    ‖ò N x‖ ≤ ∑ j ∈ range N, ‖ì ((j : ℝ) * x)‖ :=
      ς _ _
    _ = N := by simp
lemma am (N : ℕ) (x : ℝ) :
    ā N x ≤ 2 * N := by
  by_cases a : N = 0
  · simp [a]
  have c : (0 : ℝ) < N := by exact_mod_cast Á a
  have b : ‖ò N x‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    exact Α (Ο _) (bh N x) 2
  calc
    ā N x ≤ (2 / (N : ℝ)) * (N : ℝ) ^ 2 := by
      exact κ b (by positivity)
    _ = 2 * N := by field_simp
lemma bi (N : ℕ) (x : ℝ) :
    ò N x = ∑ j ∈ range N, ì x ^ j := by
  apply Θ rfl
  intro j hj
  exact š j x
lemma au (N : ℕ) (x : ℝ) :
    ò N x * (ì x - 1) = ì x ^ N - 1 := by
  rw [bi]
  exact geom_sum_mul (ì x) N
lemma ś {x : ℝ}
    (f : 0 ≤ x) (hx : x ≤ 1 / 2) :
    4 * x ≤ ‖ì x - 1‖ := by
  have a : 0 ≤ π * x := τ pi_pos.le f
  have b : |π * x| ≤ π / 2 := by
    rw [ψ a]
    nlinarith [pi_pos]
  have c := Real.mul_abs_le_abs_sin b
  rw [ψ a] at c
  rw [ì, circleMap_zero]
  norm_num
  have d : (2 : ℂ) * π * x * Ì =
      Ì * ((2 * π * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [d, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * π * x) / 2 = π * x by ring]
  rw [norm_eq_abs, abs_mul, ψ (by norm_num : (0 : ℝ) ≤ 2)]
  have e : 2 / π * (π * x) = 2 * x := by
    field_simp [pi_ne_zero]
  nlinarith [pi_pos]
lemma Ŧ {N : ℕ} {x : ℝ}
    (d : 0 < x) (hx : x ≤ 1 / 2) :
    ‖ò N x‖ ≤ 1 / (2 * x) := by
  have e := ś d.le hx
  have a := congrArg norm (au N x)
  rw [Ã] at a
  have b : ‖ì x ^ N - 1‖ ≤ 2 := by
    calc
      ‖ì x ^ N - 1‖ ≤
          ‖ì x ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [ŷ]
  have c : ‖ò N x‖ * ‖ì x - 1‖ ≤ 2 := by
    rw [a]
    exact b
  have g : ‖ò N x‖ * (4 * x) ≤ 2 := by
    calc
      ‖ò N x‖ * (4 * x) ≤
          ‖ò N x‖ * ‖ì x - 1‖ :=
        κ e (Ο _)
      _ ≤ 2 := c
  have f : ‖ò N x‖ * (2 * x) ≤ 1 := by
    nlinarith [Ο (ò N x)]
  exact (le_div_iff₀ (mul_pos (by norm_num) d)).2 f
lemma Ĵ {N : ℕ} {x : ℝ}
    (f : Ne x 0) (e : |x| < 1) :
    ‖ò N x‖ ≤ 1 / (2 * þ x) := by
  have d : 0 < |x| := abs_pos.2 f
  by_cases a : |x| ≤ 1 / 2
  · have b : min |x| (1 - |x|) = |x| := min_eq_left (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ ≤ 1 / (2 * |x|) := Ŧ d a
      _ = 1 / (2 * þ x) := by rw [þ, b]
  · have a' : 1 - |x| ≤ 1 / 2 := by linarith
    have c : 0 < 1 - |x| := sub_pos.2 e
    have b : min |x| (1 - |x|) = 1 - |x| := min_eq_right (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ = ‖ò N (1 - |x|)‖ := (al N |x|).symm
      _ ≤ 1 / (2 * (1 - |x|)) := Ŧ c a'
      _ = 1 / (2 * þ x) := by rw [þ, b]
lemma Ŝ {N : ℕ} (hN : 0 < N)
    {x : ℝ} (d : Ne x 0) (c : |x| < 1) :
    ā N x ≤ 1 / (2 * (N : ℝ) * þ x ^ 2) := by
  have a := b9 d c
  have b := Ĵ (N := N) d c
  have e : ‖ò N x‖ ^ 2 ≤ (1 / (2 * þ x)) ^ 2 :=
    Α (Ο _) b 2
  unfold ā
  calc
    2 / (N : ℝ) * ‖ò N x‖ ^ 2 ≤
        2 / (N : ℝ) * (1 / (2 * þ x)) ^ 2 := by
      exact κ e (by positivity)
    _ = 1 / (2 * (N : ℝ) * þ x ^ 2) := by
      field_simp [Ò hN, ne_of_gt a]
lemma Ţ (x y : ℚ) :
    þ ((x : ℝ) - (y : ℝ)) = ĩ x y := rfl
lemma ag {N : ℕ} (hN : 0 < N)
    {x y : ℚ} (e : 0 ≤ x) (b : x < 1)
    (d : 0 ≤ y) (c : y < 1) (h : Ne x y) :
    ā N ((x : ℝ) - (y : ℝ)) ≤
      1 / (2 * (N : ℝ) * ĩ x y ^ 2) := by
  have e' : (0 : ℝ) ≤ x := by exact_mod_cast e
  have b' : (x : ℝ) < 1 := by exact_mod_cast b
  have d' : (0 : ℝ) ≤ y := by exact_mod_cast d
  have c' : (y : ℝ) < 1 := by exact_mod_cast c
  have a : Ne (x : ℝ) (y : ℝ) := by exact_mod_cast h
  have g : Ne ((x : ℝ) - (y : ℝ)) 0 := sub_ne_zero.2 a
  have f : |(x : ℝ) - (y : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  simpa [Ţ] using
    Ŝ hN g f

def õ (Q : ℕ) : Finset (Ā Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    let : Fintype (Z q.1)ˣ := Fintype.ofFinite _
    exact univ
@[simp]
lemma bj {Q : ℕ} (x : Ā Q) : x ∈ õ Q := by
  rcases x with ⟨q, a⟩; simp [õ]

lemma bk {α : Type*} [DecidableEq α] {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset α) (d f : α → ℝ)
    (hd : ∀ y ∈ S, 0 ≤ d y)
    (t : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ ≤ |d y - d z|)
    (w : ∀ y ∈ S, f y ≤ 2 * N)
    (x : ∀ y ∈ S, 0 < d y → f y ≤ 1 / (2 * N * (d y) ^ 2)) :
    ∑ y ∈ S, f y ≤ 2 * N + 3 / δ := by
  let a (y : α) : ℕ := ⌊d y / δ⌋₊
  have p : Set.InjOn a S := by
    intro y hy z hz e
    by_contra hne
    have ø := Nat.floor_le (div_nonneg (hd y hy) hδ.le)
    have ö := Ø (d y / δ)
    have ù := Nat.floor_le (div_nonneg (hd z hz) hδ.le)
    have ú := Ø (d z / δ)
    have î : |d y / δ - d z / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith [show (a y : ℝ) = (a z : ℝ) by exact_mod_cast e]
    have q : δ / δ ≤ |d y - d z| / δ := Δ (t y hy z hz hne) hδ.le
    rw [div_self hδ.ne', ← abs_of_pos hδ, ← abs_div, sub_div] at q
    linarith
  let m : ℕ := ⌊1 / ((N : ℝ) * δ)⌋₊ + 1
  let M : ℕ := (S.image a).sup id + 1
  let g (k : ℕ) : ℝ := if k < m then 2 * N else 1 / (2 * N * ((k : ℝ) * δ) ^ 2)
  have í : (0 : ℝ) < N := by exact_mod_cast hN
  have ë : ∀ y ∈ S, f y ≤ g (a y) := by
    intro y hy
    dsimp [g]
    split_ifs with o
    · exact w y hy
    · have n : 1 ≤ a y := by omega
      have v : (a y : ℝ) * δ ≤ d y := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg (hd y hy) hδ.le))
      have c : 0 < (a y : ℝ) * δ := by positivity
      exact (x y hy (c.trans_le v)).trans (by gcongr)
  have ì : ∑ y ∈ S, f y ≤ ∑ k ∈ range (max m M), g k := by
    calc ∑ y ∈ S, f y ≤ ∑ y ∈ S, g (a y) := Ξ ë
      _ = ∑ k ∈ S.image a, g k := (sum_image fun y hy z hz h => p hy hz h).symm
      _ ≤ ∑ k ∈ range (max m M), g k := by
        refine Φ (fun k hk => υ.2 ?_) (fun k _ _ => by dsimp [g]; split_ifs <;> positivity)
        have ð : k ≤ (S.image a).sup id := le_sup (f := id) hk
        omega
  have u : ∑ k ∈ range (max m M), g k = (∑ k ∈ range m, g k) + ∑ k ∈ Ico m (max m M), g k := by
    rw [← sum_range_add_sum_Ico _ (le_max_left m M)]
  have ò : ∑ k ∈ range m, g k ≤ 2 * N + 2 / δ := by
    have e : ∑ k ∈ range m, g k = (m : ℝ) * (2 * N) := by
      calc _ = ∑ _k ∈ range m, (2 * (N : ℝ)) := Θ rfl fun k hk => by simp [g, υ.1 hk]
        _ = _ := by simp
    rw [e]
    have s : ((m - 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) * δ) := Nat.floor_le (by positivity)
    have ï' : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by dsimp [m]; push_cast; ring
    rw [ï', add_mul, one_mul]
    have : ((m - 1 : ℕ) : ℝ) * (2 * N) ≤ 2 / δ := by
      calc _ ≤ (1 / ((N : ℝ) * δ)) * (2 * N) := ν s (by positivity)
        _ = 2 / δ := by field_simp
    linarith
  have j : ∀ b, m ≤ b → ∑ k ∈ Ico m b, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / (m : ℝ) - 1 / (b : ℝ) := by
    intro b hb; induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih => rw [sum_Ico_succ_top hb, ih]; push_cast; ring
  have ô : ∑ k ∈ Ico m (max m M), g k ≤ 1 / δ := by
    calc ∑ k ∈ Ico m (max m M), g k
        ≤ ∑ k ∈ Ico m (max m M), (1 / ((N : ℝ) * δ ^ 2)) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          refine Ξ fun k hk => ?_
          have ó : m ≤ k := (mem_Ico.1 hk).1
          have n : 1 ≤ k := by omega
          have ñ : (1 : ℝ) ≤ k := by exact_mod_cast n
          have õ : (0 : ℝ) < k := by linarith
          dsimp [g]; rw [if_neg (by omega)]
          have r : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
            rw [show 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by field_simp; ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          calc 1 / (2 * (N : ℝ) * ((k : ℝ) * δ) ^ 2) = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (2 * (k : ℝ) ^ 2)) := by field_simp
            _ ≤ _ := κ r (by positivity)
      _ = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ) - 1 / ((max m M : ℕ) : ℝ)) := by
          rw [← Ä, j _ (le_max_left m M)]
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ)) :=
          κ (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * ((N : ℝ) * δ) := by
          refine κ ?_ (by positivity)
          have o : 1 / ((N : ℝ) * δ) < (m : ℝ) := by
            have := Ø (1 / ((N : ℝ) * δ)); dsimp [m]; push_cast; linarith
          have i : (0 : ℝ) < m := by positivity
          rw [div_le_iff₀ i]; have := (div_lt_iff₀ (show (0 : ℝ) < (N : ℝ) * δ by positivity)).1 o; linarith
      _ = 1 / δ := by field_simp
  linarith [show 2 / δ + 1 / δ = 3 / δ by ring]

lemma bl {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N) (x : Ā Q) :
    ∑ y ∈ õ Q, ā N ((í x : ℝ) - (í y : ℝ)) ≤
      18 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
  let f (y : Ā Q) : ℝ := ā N ((í x : ℝ) - (í y : ℝ))
  let δ : ℝ := 1 / (Q : ℝ) ^ 2
  have j : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < δ := by positivity
  have a : ∀ (S : Finset (Ā Q)) (s c : ℝ), (s = 1 ∨ s = -1) →
      (∀ y ∈ S, y ≠ x ∧ þ ((í x : ℝ) - (í y : ℝ)) = s * (í y : ℝ) + c) →
      ∑ y ∈ S, f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 := by
    intro S s c hs hS
    have g := bk hN hδ S (fun y => s * (í y : ℝ) + c) f
      (fun y hy => by rw [← (hS y hy).2]; exact le_min (abs_nonneg _) (by
        have o : (0 : ℝ) ≤ í x := by exact_mod_cast ĝ x
        have n : (í x : ℝ) < 1 := by exact_mod_cast Ğ x
        have r : (0 : ℝ) ≤ í y := by exact_mod_cast ĝ y
        have q : (í y : ℝ) < 1 := by exact_mod_cast Ğ y
        rw [sub_nonneg, abs_le]; constructor <;> linarith))
      (fun y hy z hz e => by
        have i : |s * (í y : ℝ) + c - (s * (í z : ℝ) + c)| = |(í y : ℝ) - (í z : ℝ)| := by
          rcases hs with rfl | rfl
          · simp
          · rw [show (-1 : ℝ) * (í y : ℝ) + c - ((-1 : ℝ) * (í z : ℝ) + c) =
              -((í y : ℝ) - (í z : ℝ)) by ring, abs_neg]
        rw [i]
        exact (ű hQ e).trans (min_le_left _ _))
      (fun y _ => am N _)
      (fun y hy _ => by
        rw [← (hS y hy).2, Ţ]
        exact ag hN (ĝ x) (Ğ x)
          (ĝ y) (Ğ y) (fun h => (hS y hy).1 (ī Q h).symm))
    simpa [δ] using g
  let E := (õ Q).erase x
  have m := (sum_filter_add_sum_filter_not E (fun y => (í x : ℝ) < (í y : ℝ)) f).symm
  have t := (sum_filter_add_sum_filter_not (E.filter fun y => (í x : ℝ) < (í y : ℝ))
    (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2) f).symm
  have p := (sum_filter_add_sum_filter_not (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ))
    (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2) f).symm
  have i : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (-(í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_left (by linarith)]; ring
  have w : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (1 + (í x : ℝ)) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  have v : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (í x : ℝ) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_left (by linarith)]; ring
  have u : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (1 - (í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_right (by linarith)]; ring
  have k : f x ≤ 2 * N := by simpa [f] using am N 0
  have b := sum_erase_add (õ Q) f (bj x)
  change (∑ y ∈ E, f y) + f x = ∑ y ∈ õ Q, f y at b
  linarith [show (0 : ℝ) ≤ N by positivity, show (0 : ℝ) ≤ (Q : ℝ) ^ 2 by positivity]

def Ą {ι : Type*} (L : ℕ) (x : ι → ℝ)
    (r : Fin L × Fin L) (i : ι) : ℂ :=
  ì ((r.1 : ℕ) * x i) * ì (-((r.2 : ℕ) * x i))
lemma ba {ι : Type*} (L : ℕ) (x : ι → ℝ) (i j : ι) :
    ∑ r : Fin L × Fin L,
        conj (Ą L x r i) * Ą L x r j =
      ò L (x j - x i) * conj (ò L (x j - x i)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Ą, map_mul, į]
  simp only [neg_neg]
  have b (u v : Fin L) :
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := by
    calc
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì (-((u : ℕ) * x i) + (v : ℕ) * x i) *
          ì ((u : ℕ) * x j + (-((v : ℕ) * x j))) := by
            rw [ē, ē]
      _ = ì
          ((-((u : ℕ) * x i) + (v : ℕ) * x i) +
            ((u : ℕ) * x j + (-((v : ℕ) * x j)))) :=
        (ē _ _).symm
      _ = ì
          ((u : ℕ) * (x j - x i) + (-((v : ℕ) * (x j - x i)))) := by
        congr 1
        ring
      _ = ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := ē _ _
  simp_rw [b]
  simp_rw [← Ä]
  rw [← Å]
  have a : (∑ u : Fin L, ì ((u : ℕ) * (x j - x i))) =
      ò L (x j - x i) := by
    rw [ò]
    exact (sum_range (fun u => ì ((u : ℝ) * (x j - x i)))).symm
  have c : (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
      conj (ò L (x j - x i)) := by
    calc
      (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
          ∑ v : Fin L, conj (ì ((v : ℕ) * (x j - x i))) := by
        apply Θ rfl
        intro v hv
        rw [į]
      _ = conj (∑ v : Fin L, ì ((v : ℕ) * (x j - x i))) := by
        rw [map_sum]
      _ = conj (ò L (x j - x i)) := by rw [a]
  rw [a, c]
lemma ah {ι : Type*} {N : ℕ} (hN : 0 < N)
    (x : ι → ℝ) (i j : ι) :
    ‖∑ r : Fin (2 * N) × Fin (2 * N),
        conj (Ą (2 * N) x r i) *
          Ą (2 * N) x r j‖ =
      (N : ℝ) * ā (2 * N) (x j - x i) := by
  rw [ba, Ã, Ï]
  unfold ā
  have a : Ne (N : ℝ) 0 := by exact_mod_cast Ò hN
  push_cast
  field_simp [a]
lemma a9 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ r ∈ (univ : Finset (Fin (2 * N) × Fin (2 * N))),
        ‖∑ i ∈ õ Q,
          Ą (2 * N)
            (fun y => (í y : ℝ)) r i * b i‖ ^ 2 ≤
      ((N : ℝ) * 18 * ((2 * N : ℕ) + (Q : ℝ) ^ 2)) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  let a : Ā Q → ℝ := fun y => (í y : ℝ)
  let k : Ā Q → Ā Q → ℝ := fun i j =>
    (N : ℝ) * ā (2 * N) (a j - a i)
  apply Ŷ
    (univ : Finset (Fin (2 * N) × Fin (2 * N)))
    (õ Q) (Ą (2 * N) a) b k
  · intro i hi j hj
    dsimp [k]
    exact τ (Nat.cast_nonneg N) (b1 _ _)
  · intro i hi j hj
    dsimp [k, a]
    congr 1
    rw [show (í j : ℝ) - (í i : ℝ) =
      -((í i : ℝ) - (í j : ℝ)) by ring, af]
  · intro i hi
    have c := bl hQ
      (Ñ (by norm_num : 0 < 2) hN) i
    dsimp [k, a]
    calc
      ∑ j ∈ õ Q, (N : ℝ) *
          ā (2 * N) ((í j : ℝ) - (í i : ℝ)) =
        (N : ℝ) * ∑ j ∈ õ Q,
          ā (2 * N) ((í j : ℝ) - (í i : ℝ)) := by
            rw [Ä]
      _ = (N : ℝ) * ∑ j ∈ õ Q,
          ā (2 * N) ((í i : ℝ) - (í j : ℝ)) := by
        congr 1
        apply Θ rfl
        intro j hj
        rw [show (í j : ℝ) - (í i : ℝ) =
          -((í i : ℝ) - (í j : ℝ)) by ring, af]
      _ ≤ (N : ℝ) *
          (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2)) := by
        gcongr
      _ = (N : ℝ) * 18 * ((2 * N : ℕ) + (Q : ℝ) ^ 2) := by ring
  · intro i hi j hj
    simpa using (ah hN a i j).le
def Č {Q : ℕ} (b : Ā Q → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ õ Q,
    ì ((n : ℝ) * (í i : ℝ)) * b i
def ė (N : ℕ) :
    Fin N × Fin N → Fin (2 * N) × Fin (2 * N) := fun p =>
  (⟨p.1.1 + p.2.1, by omega⟩, ⟨p.2.1, by omega⟩)
lemma ŝ (N : ℕ) :
    Function.Injective (ė N) := by
  intro p q b
  have a : p.2.1 = q.2.1 := congrArg (fun z => z.2.1) b
  have c : p.1.1 + p.2.1 = q.1.1 + q.2.1 :=
    congrArg (fun z => z.1.1) b
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    exact a
lemma Ų {Q N : ℕ}
    (b : Ā Q → ℂ) (p : Fin N × Fin N) :
    ∑ i ∈ õ Q,
        Ą (2 * N) (fun y => (í y : ℝ))
          (ė N p) i * b i =
      Č b p.1.1 := by
  apply Θ rfl
  intro i hi
  dsimp [Ą, ė, Č]
  congr 1
  rw [← ē]
  congr 1
  push_cast
  ring
lemma Ş {Q N : ℕ}
    (b : Ā Q → ℂ) :
    (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      ∑ r : Fin (2 * N) × Fin (2 * N),
        ‖∑ i ∈ õ Q,
          Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2 := by
  let g : (Fin (2 * N) × Fin (2 * N)) → ℝ := fun r =>
    ‖∑ i ∈ õ Q,
      Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2
  have a := ŝ N
  have c := Ű (ė N) a g
    (fun r => Ρ _)
  have d : ∑ p : Fin N × Fin N, g (ė N p) =
      (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [g, Ų]
    simp only [sum_const, card_univ, Fintype.card_fin, ê]
    rw [Ä]
  rw [← d]
  exact c
lemma bm {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  have c := Ş (N := N) b
  have a := a9 hQ hN b
  have h : (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      (N : ℝ) *
        (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
          ∑ i ∈ õ Q, ‖b i‖ ^ 2) := by
    exact c.trans (by simpa [mul_assoc] using a)
  have d : (0 : ℝ) < N := by exact_mod_cast hN
  have f : ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 :=
    (mul_le_mul_iff_of_pos_left d).1 h
  apply f.trans
  have g : 0 ≤ ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by positivity
  have e : 18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
    push_cast
    nlinarith [Ρ (Q : ℝ)]
  exact ν e g
def Ă {Q : ℕ} (a : ℕ → ℂ) (N : ℕ)
    (i : Ā Q) : ℂ :=
  ∑ n ∈ range N,
    a n * ì ((n : ℝ) * (í i : ℝ))
lemma an {Q N : ℕ} (a : ℕ → ℂ) :
    (((∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 : ℝ) : ℝ) :
        ℂ) =
      ∑ n ∈ range N, a n *
        Č (Q := Q)
          (fun i : Ā Q => conj (Ă (Q := Q) a N i)) n := by
  have b (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [b, Ă, Ä]
  rw [â]
  simp_rw [Č, Ä]
  apply Θ rfl
  intro n hn
  apply Θ rfl
  intro i hi
  ring
lemma b2 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (a : ℕ → ℂ) :
    ∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  let S : Ā Q → ℂ := fun i => Ă a N i
  let E : ℝ := ∑ i ∈ õ Q, ‖S i‖ ^ 2
  let c : ℝ := ∑ n ∈ range N, ‖a n‖ ^ 2
  let b : Ā Q → ℂ := fun i => conj (S i)
  let T : ℕ → ℂ := fun n => Č b n
  let B : ℝ := 36 * ((N : ℝ) + (Q : ℝ) ^ 2)
  have e : 0 ≤ E := by dsimp [E]; positivity
  have k := an (Q := Q) (N := N) a
  change (E : ℂ) = ∑ n ∈ range N, a n * T n at k
  have h : E = ‖∑ n ∈ range N, a n * T n‖ := by
    calc
      E = ‖(E : ℂ)‖ := by simp [ψ e]
      _ = ‖∑ n ∈ range N, a n * T n‖ := congrArg norm k
  have o : E ≤ ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
    calc
      E = ‖∑ n ∈ range N, a n * T n‖ := h
      _ ≤ ∑ n ∈ range N, ‖a n * T n‖ := ς _ _
      _ = ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
        apply Θ rfl
        intro n hn
        rw [Ã]
  have r : E ^ 2 ≤ (∑ n ∈ range N, ‖a n‖ * ‖T n‖) ^ 2 :=
    Α e o 2
  have s := Finset.sum_mul_sq_le_sq_mul_sq (range N)
    (fun n => ‖a n‖) (fun n => ‖T n‖)
  have p : E ^ 2 ≤ c * ∑ n ∈ range N, ‖T n‖ ^ 2 := by
    exact r.trans (by simpa [c] using s)
  have d := bm hQ hN b
  have j : ∑ n ∈ range N, ‖T n‖ ^ 2 ≤ B * E := by
    rw [sum_range]
    simpa [T, B, b, E] using d
  have f : 0 ≤ c := by dsimp [c]; positivity
  have t : E ^ 2 ≤ c * (B * E) :=
    p.trans (κ j f)
  by_cases m : E = 0
  · change E ≤ B * c
    rw [m]
    dsimp [B, c]
    positivity
  · have g : 0 < E := lt_of_le_of_ne e (Ne.symm m)
    have q : E ≤ c * B := by
      apply (mul_le_mul_iff_of_pos_right g).1
      nlinarith [t]
    change E ≤ B * c
    nlinarith

lemma ŧ {q : ℕ} [NeZero q]
    (n : ℤ) (u : (Z q)ˣ) :
    ì ((n : ℝ) * (ø u : ℝ)) =
      Ε ((n : Z q) * (u : Z q)) := by
  rw [show (n : Z q) * (u : Z q) =
    (n * u.1.val : ℤ) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [ì, circleMap_zero]
  unfold ø
  push_cast
  field_simp [NeZero.ne q]
lemma a2 {q : ℕ} [NeZero q]
    (χ : D q) (f : Z q → ℂ) :
    ∑ u : (Z q)ˣ, χ (u : Z q) * f u =
      ∑ x : Z q, χ x * f x := by
  classical
  let s : Finset (Z q) := univ.filter IsUnit
  have c : (∑ u : (Z q)ˣ, χ (u : Z q) * f u) =
      ∑ x ∈ s, χ x * f x := by
    apply sum_bij (s := (univ : Finset (Z q)ˣ))
      (t := s) (fun u hu => (u : Z q))
    · intro u hu
      simp [s, u.isUnit]
    · intro u hu v hv e
      exact Units.ext e
    · intro x hx
      have a : IsUnit x := by simpa [s] using hx
      exact ⟨a.unit, Finset.mem_univ _, a.unit_spec⟩
    · intro u hu
      rfl
  rw [c]
  apply sum_subset (filter_subset _ _)
  intro x g d
  have b : ¬IsUnit x := by simpa [s] using d
  rw [MulChar.map_nonunit χ b, zero_mul]
def î (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    [NeZero q] (u : (Z q)ˣ) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)),
    a n * Ε ((n : Z q) * (u : Z q))
lemma ĵ {q : ℕ} [NeZero q]
    {χ : D q} (d : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    gaussSum χ⁻¹ Ε * ô a M N q χ =
      ù (î a M N q) χ⁻¹ := by
  classical
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact d
  have c (n : ℤ) :
      ∑ u : (Z q)ˣ,
          χ⁻¹ (u : Z q) *
            Ε ((n : Z q) * (u : Z q)) =
        χ (n : Z q) * gaussSum χ⁻¹ Ε := by
    calc
      _ = ∑ x : Z q,
          χ⁻¹ x * Ε ((n : Z q) * x) :=
        a2 χ⁻¹ _
      _ = gaussSum χ⁻¹ (Ε.mulShift (n : Z q)) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive Ε b (n : Z q))
  unfold ô ù î
  rw [Ä]
  simp_rw [Å]
  rw [â]
  apply Θ rfl
  intro n hn
  calc
    gaussSum χ⁻¹ Ε * (a n * χ (n : Z q)) =
        a n * (χ (n : Z q) * gaussSum χ⁻¹ Ε) := by ring
    _ = a n * ∑ u : (Z q)ˣ,
        χ⁻¹ (u : Z q) * Ε ((n : Z q) * (u : Z q)) := by
      rw [c n]
    _ = ∑ u : (Z q)ˣ,
        a n * (χ⁻¹ (u : Z q) *
          Ε ((n : Z q) * (u : Z q))) := by
      rw [Ä]
    _ = ∑ u : (Z q)ˣ,
        a n * Ε ((n : Z q) * (u : Z q)) *
          χ⁻¹ (u : Z q) := by
      apply Θ rfl
      intro u hu
      ring
lemma ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
      ‖ù (î a M N q) χ⁻¹‖ ^ 2 := by
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact c
  calc
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
        ‖gaussSum χ⁻¹ Ε‖ ^ 2 *
          ‖ô a M N q χ‖ ^ 2 := by
      rw [ļ b]
    _ = ‖gaussSum χ⁻¹ Ε * ô a M N q χ‖ ^ 2 := by
      rw [Ã]
      ring
    _ = _ := by
      rw [ĵ c a M N]
lemma bb (q : ℕ) (f : D q → ℝ) :
    ∑ χ ∈ ë q, f χ⁻¹ =
      ∑ χ ∈ ë q, f χ := by
  classical
  apply sum_bij (s := ë q) (t := ë q)
    (fun χ hchi => χ⁻¹)
  · intro χ hchi
    have a : IsPrimitive χ := by
      simpa [ë] using hchi
    have b : IsPrimitive χ⁻¹ := by
      rw [isPrimitive_def, conductor_inv]
      exact a
    simpa [ë] using b
  · intro χ hchi c d heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro c d
    refine ⟨c⁻¹, ?_, ?_⟩
    · have a : IsPrimitive c := by
        simpa [ë] using d
      have b : IsPrimitive c⁻¹ := by
        rw [isPrimitive_def, conductor_inv]
        exact a
      simpa [ë] using b
    · simp
  · intro χ hchi
    rfl
lemma ĺ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  classical
  let b : (Z q)ˣ → ℂ := î a M N q
  let S : ℝ := ∑ χ ∈ ë q,
    ‖ô a M N q χ‖ ^ 2
  let E : ℝ := ∑ u : (Z q)ˣ, ‖b u‖ ^ 2
  have e : (q : ℝ) * S =
      ∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Ä]
    apply Θ rfl
    intro χ hchi
    have c : IsPrimitive χ := by
      simpa [ë] using hchi
    exact ŗ c a M N
  have h :
      (∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2) =
        ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 := by
    exact bb q (fun χ => ‖ù b χ‖ ^ 2)
  have d :
      ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 ≤
        (φ q : ℝ) * E := by
    simpa [E] using Ŭ b
  have f : (q : ℝ) * S ≤ (φ q : ℝ) * E := by
    rw [e, h]
    exact d
  have g : 0 < (φ q : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  change ((q : ℝ) / (φ q : ℝ)) * S ≤ E
  calc
    ((q : ℝ) / (φ q : ℝ)) * S =
        ((q : ℝ) * S) / (φ q : ℝ) := by ring
    _ ≤ ((φ q : ℝ) * E) / (φ q : ℝ) := by
      exact (div_le_div_iff_of_pos_right g).2 f
    _ = E := by field_simp
lemma Ŏ {R : Type*} [AddCommMonoid R]
    (f : ℤ → R) (M : ℤ) (N : ℕ) :
    ∑ n ∈ Ioc M (M + (N : ℤ)), f n =
      ∑ k ∈ range N, f (M + (k : ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have a : M ≤ M + (N : ℤ) := by omega
      rw [Nat.cast_succ]
      rw [← add_assoc]
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one a]
      rw [sum_insert]
      · rw [Finset.sum_range_succ, ih]
        simp [add_comm, add_assoc]
      · simp
def ÿ (a : ℤ → ℂ) (M : ℤ) (k : ℕ) : ℂ :=
  a (M + (k : ℤ) + 1)
lemma Ī
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    î a M N q u =
      ì (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) *
        Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩ := by
  rw [î, Ŏ]
  unfold Ă ÿ í
  rw [Ä]
  apply Θ rfl
  intro k hk
  rw [← ŧ (M + (k : ℤ) + 1) u]
  rw [show (((M + (k : ℤ) + 1 : ℤ) : ℝ) * (ø u : ℝ)) =
      (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) +
        ((k : ℝ) * (ø u : ℝ)) by
    push_cast
    ring]
  rw [ē]
  ring
lemma Ē
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    ‖î a M N q u‖ =
      ‖Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩‖ := by
  rw [Ī hq a M N u]
  rw [Ã, ŷ, one_mul]
lemma Ũ {Q : ℕ} (f : Ā Q → ℝ) :
    ∑ i ∈ õ Q, f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u : (Z q.1)ˣ, f ⟨q, u⟩ := by
  unfold õ
  rw [sum_sigma]
def đ (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2
lemma ŏ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    đ a M N q =
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  simp [đ, NeZero.ne q]
lemma Ļ
    (Q : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, đ a M N q =
      ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 := by
  rw [Ũ]
  rw [← Finset.sum_attach (Icc 1 Q) (đ a M N)]
  apply Θ rfl
  intro q b
  let _ : NeZero q.1 := ⟨Ò (Ψ.1 q.2).1⟩
  rw [ŏ]
  apply Θ rfl
  intro u hu
  rw [Ē q.2 a M N u]
lemma ai (M : ℤ) (N Q : ℕ) (a : ℤ → ℂ)
    (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
  by_cases b : N = 0
  · subst N
    simp [ô]
  have e : 0 < N := Á b
  have d : 0 < Q := Nat.zero_lt_of_lt hQ
  have c :
      (∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
          ∑ χ ∈ ë q,
            ‖ô a M N q χ‖ ^ 2) ≤
        ∑ q ∈ Icc 1 Q, đ a M N q := by
    apply Ξ
    intro q hq
    let _ : NeZero q := ⟨Ò (Ψ.1 hq).1⟩
    rw [ŏ]
    exact ĺ a M N
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, đ a M N q := c
    _ = ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 :=
      Ļ Q a M N
    _ ≤ 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ k ∈ range N, ‖ÿ a M k‖ ^ 2 :=
      b2 d e (ÿ a M)
    _ = 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
      rw [Ŏ (fun n => ‖a n‖ ^ 2) M N]
      rfl

lemma ų (M N Q : ℕ) (a b : ℕ → ℂ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        ‖ě a b M N q χ‖ ≤
      √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
        √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N) := by
  let S := (Icc 1 Q).sigma ë
  let w (i : Σ q : ℕ, D q) : ℝ := √((i.1 : ℝ) / (φ i.1))
  have d : ∀ (L : ℕ) (c : ℕ → ℂ),
      ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 ≤
        36 * ((L : ℝ) + (Q : ℝ) ^ 2) * ú c L := fun L c => by
    have f : ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 =
        ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖ñ c L q χ‖ ^ 2 := by
      rw [sum_sigma]; refine Θ rfl fun q _ => ?_
      rw [Ä]; refine Θ rfl fun χ _ => ?_
      dsimp [w]; rw [mul_pow, à (by positivity)]
    rw [f]; simpa [ñ, ú] using
      ai 0 L Q (ċ c) hQ
  have g : ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      ‖ě a b M N q χ‖ =
      ∑ i ∈ S, (w i * ‖ñ a M i.1 i.2‖) * (w i * ‖ñ b N i.1 i.2‖) := by
    rw [sum_sigma]; refine Θ rfl fun q _ => ?_
    rw [Ä]; refine Θ rfl fun χ _ => ?_
    change ((q : ℝ) / (φ q)) * ‖ñ a M q χ * ñ b N q χ‖ = _
    rw [Ã]; dsimp [w]
    have e : √((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q)) = (q : ℝ) / (φ q) := é (by positivity)
    calc ((q : ℝ) / (φ q)) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖)
        = (√((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q))) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖) := by rw [e]
      _ = _ := by ring
  rw [g]
  exact (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans (σ (Υ (d M a)) (Υ (d N b)) (Τ _) (Τ _))
end
section
open Set
def ï (a b : ℝ) : ℝ → ℂ :=
  (Icc a b).indicator fun _ => 1
lemma Ģ (a b : ℝ) : Integrable (ï a b) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma av (a b : ℝ) (c : a ≤ b) :
    ∫ x : ℝ, ï a b x = (b - a : ℂ) := by
  rw [ï, Â measurableSet_Icc]
  simp [c]
lemma ņ (a b ξ : ℝ) (c : a ≤ b) :
    𝓕 (ï a b) ξ =
      ∫ x in a..b, Í ((-2 * π * Ì * (ξ : ℂ)) * x) := by
  rw [Real.fourier_eq]
  simp only [ï, Û, Real.fourierChar_apply]
  rw [intervalIntegral.integral_of_le c, ← integral_Icc_eq_integral_Ioc,
    ← Â measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases d : x ∈ Icc a b
  · simp only [indicator_of_mem d, smul_eq_mul, mul_one]
    congr 1
    push_cast
    simp
    ring
  · simp [d]
lemma a3 (a b ξ : ℝ) (c : a ≤ b) (d : Ne ξ 0) :
    𝓕 (ï a b) ξ =
      (Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)) /
        (-2 * π * Ì * (ξ : ℂ)) := by
  rw [ņ a b ξ c]
  have e : Ne (-2 * π * Ì * (ξ : ℂ)) 0 := by
    norm_num [d, pi_ne_zero]
  simpa using
    (integral_exp_mul_complex (a := a) (b := b) e)
lemma ę (a b ξ : ℝ) (e : a ≤ b)
    (f : Ne ξ 0) :
    ‖𝓕 (ï a b) ξ‖ ≤ 1 / (π * |ξ|) := by
  rw [a3 a b ξ e f, norm_div]
  have c :
      ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b) -
          Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ ≤ 2 := by
    calc
      _ ≤ ‖Í ((-2 * π * Ì * (ξ : ℂ)) * b)‖ +
          ‖Í ((-2 * π * Ì * (ξ : ℂ)) * a)‖ :=
        norm_sub_le _ _
      _ = 2 := by
        simp [Complex.norm_exp]
        norm_num
  have d :
      ‖-2 * π * Ì * (ξ : ℂ)‖ = 2 * π * |ξ| := by
    simp [ψ pi_pos.le, norm_eq_abs]
  rw [d]
  calc
    _ ≤ 2 / (2 * π * |ξ|) :=
      Δ c (by positivity)
    _ = 1 / (π * |ξ|) := by
      field_simp
lemma Ĕ (a b ξ : ℝ) (c : a ≤ b) :
    ‖𝓕 (ï a b) ξ‖ ≤ b - a := by
  calc
    ‖𝓕 (ï a b) ξ‖ ≤ ∫ x : ℝ, ‖ï a b x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm
        Β volume (innerₗ ℝ) (ï a b) ξ
    _ = b - a := by
      simp only [ï, norm_indicator_eq_indicator_norm, norm_one]
      rw [Â measurableSet_Icc]
      simp [c]

def ă (ε L : ℝ) : ℝ → ℂ :=
  (ε : ℂ)⁻¹ •
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε))
lemma Ŕ (ε L : ℝ) : Integrable (ă ε L) := by
  have h := (Ģ 0 ε).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ)
    (Ģ (-2 * ε) (L + ε))
  change Integrable (fun x : ℝ => (ε : ℂ)⁻¹ *
    (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
      ï (-2 * ε) (L + ε)) x)
  exact h.const_mul ((ε : ℂ)⁻¹)
lemma Ń (ε L ξ : ℝ) :
    𝓕 (ă ε L) ξ =
      (ε : ℂ)⁻¹ * 𝓕 (ï 0 ε) ξ *
        𝓕 (ï (-2 * ε) (L + ε)) ξ := by
  rw [ă]
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      ((ε : ℂ)⁻¹ •
        (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
          ï (-2 * ε) (L + ε))) ξ = _
  rw [VectorFourier.fourierIntegral_const_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  have a := Real.fourier_mul_convolution_eq
    (Ģ 0 ε)
    (Ģ (-2 * ε) (L + ε)) ξ
  change VectorFourier.fourierIntegral Β volume (innerₗ ℝ)
      (ï 0 ε ⋆[ContinuousLinearMap.mul ℂ ℂ]
        ï (-2 * ε) (L + ε)) ξ = _ at a
  rw [a]
  ring
lemma ő (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) :
    ‖𝓕 (ă ε L) ξ‖ ≤ L + 3 * ε := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d : ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤ L + 3 * ε := by
    convert Ĕ (-2 * ε) (L + ε) ξ b using 1
    ring
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (L + 3 * ε) := by gcongr
    _ = L + 3 * ε := by field_simp [a.ne']
lemma ş (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (f : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := by
  have b : -2 * ε ≤ L + ε := by linarith
  have e : ‖𝓕 (ï 0 ε) ξ‖ ≤ ε := by
    simpa using Ĕ 0 ε ξ a.le
  have d := ę
    (-2 * ε) (L + ε) ξ b f
  have c : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, c]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * ε * (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (π * |ξ|) := by field_simp [a.ne']
lemma Œ (ε L ξ : ℝ)
    (a : 0 < ε) (hL : 0 ≤ L) (b : Ne ξ 0) :
    ‖𝓕 (ă ε L) ξ‖ ≤
      1 / (ε * π ^ 2 * |ξ| ^ 2) := by
  have c : -2 * ε ≤ L + ε := by linarith
  have f := ę 0 ε ξ a.le b
  have e := ę
    (-2 * ε) (L + ε) ξ c b
  have d : ‖(ε : ℂ)⁻¹‖ = ε⁻¹ := by
    simp [abs_of_pos a]
  rw [Ń, Ã, Ã, d]
  calc
    ε⁻¹ * ‖𝓕 (ï 0 ε) ξ‖ *
        ‖𝓕 (ï (-2 * ε) (L + ε)) ξ‖ ≤
      ε⁻¹ * (1 / (π * |ξ|)) *
        (1 / (π * |ξ|)) := by gcongr
    _ = 1 / (ε * π ^ 2 * |ξ| ^ 2) := by
      field_simp [a.ne', pi_ne_zero, abs_ne_zero.2 b]
def Ď (A : ℝ) : ℝ → ℝ :=
  (Icc 0 A⁻¹).indicator fun _ => A
def ď (A ε : ℝ) : ℝ → ℝ :=
  (Ioc A⁻¹ ε⁻¹).indicator fun x => x⁻¹
def Ę (ε : ℝ) : ℝ → ℝ :=
  (Ioi ε⁻¹).indicator fun x => ε⁻¹ * x ^ (-2 : ℝ)
def ü (A ε : ℝ) : ℝ → ℝ :=
  Ď A + ď A ε + Ę ε
def Ĉ (A ε : ℝ) (x : ℝ) : ℝ :=
  ü A ε |x|
lemma Ŋ (A : ℝ) : Integrable (Ď A) := by
  exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
lemma ŋ (A ε : ℝ) (hA : 0 < A) :
    Integrable (ď A ε) := by
  have a : ContinuousOn (fun x : ℝ => x⁻¹) (Icc A⁻¹ ε⁻¹) :=
    continuousOn_inv₀.mono fun x hx => ne_of_gt ((inv_pos.2 hA).trans_le hx.1)
  exact IntegrableOn.integrable_indicator
    (a.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
lemma ŕ (ε : ℝ) (c : 0 < ε) :
    Integrable (Ę ε) := by
  have b := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
    (inv_pos.2 c)
  exact IntegrableOn.integrable_indicator (b.const_mul ε⁻¹) measurableSet_Ioi
lemma œ (A ε : ℝ)
    (hA : 0 < A) (a : 0 < ε) :
    Integrable (ü A ε) := by
  exact ((Ŋ A).add (ŋ A ε hA)).add
    (ŕ ε a)
lemma ac (A : ℝ) (hA : 0 < A) :
    ∫ x : ℝ, Ď A x = 1 := by
  rw [Ď, Â measurableSet_Icc]
  simp only [integral_const, Measure.real, smul_eq_mul]
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp only [sub_zero, ENNReal.toReal_ofReal (inv_nonneg.2 hA.le)]
  field_simp [hA.ne']
lemma ad (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, ď A ε x = log (A / ε) := by
  have b : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ hA a).2 c
  rw [ď, Â measurableSet_Ioc]
  rw [← intervalIntegral.integral_of_le b]
  rw [integral_inv_of_pos (inv_pos.2 hA) (inv_pos.2 a)]
  congr 1
  field_simp [hA.ne', a.ne']
lemma ao (ε : ℝ) (b : 0 < ε) :
    ∫ x : ℝ, Ę ε x = 1 := by
  rw [Ę, Â measurableSet_Ioi]
  rw [integral_const_mul]
  rw [integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (inv_pos.2 b)]
  norm_num [Real.rpow_neg_one, b.ne']
lemma Ř (A ε : ℝ) (hA : 0 < A)
    (a : 0 < ε) (b : ε ≤ A) :
    ∫ x : ℝ, ü A ε x = 2 + log (A / ε) := by
  have d := Ŋ A
  have c := ŋ A ε hA
  have e := ŕ ε a
  change ∫ x : ℝ, (Ď A x + ď A ε x) +
    Ę ε x = _
  calc
    _ = (∫ x : ℝ, Ď A x + ď A ε x) +
        ∫ x : ℝ, Ę ε x := integral_add (d.add c) e
    _ = ((∫ x : ℝ, Ď A x) +
          ∫ x : ℝ, ď A ε x) +
        ∫ x : ℝ, Ę ε x := by rw [integral_add d c]
    _ = 2 + log (A / ε) := by
      rw [ac A hA,
        ad A ε hA a b,
        ao ε a]
      ring
lemma Ĺ (A ε x : ℝ)
    (hA : 0 < A) (g : 0 < ε) (hx : x < 0) :
    ü A ε x = 0 := by
  have f : 0 < A⁻¹ := inv_pos.2 hA
  have e : 0 < ε⁻¹ := inv_pos.2 g
  have b : x ∉ Icc (0 : ℝ) A⁻¹ := fun a =>
    (not_le_of_gt hx) a.1
  have c : x ∉ Ioc A⁻¹ ε⁻¹ := fun a =>
    (not_lt_of_ge f.le) (a.1.trans hx)
  have d : x ∉ Ioi ε⁻¹ := fun a =>
    (not_lt_of_ge e.le) (a.trans hx)
  simp [ü, Ď, ď,
    Ę, b, c, d]
lemma Ľ (A ε : ℝ) (hA : 0 < A)
    (d : 0 < ε) : Integrable (Ĉ A ε) := by
  have b := œ A ε hA d
  have a : IntegrableOn (Ĉ A ε) (Ioi (0 : ℝ)) := by
    refine b.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx
    rw [Ĉ, abs_of_pos (mem_Ioi.1 hx)]
  change IntegrableOn (fun x : ℝ => ü A ε |x|)
    (Ioi (0 : ℝ)) at a
  have c : IntegrableOn (Ĉ A ε) (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simpa only [Function.comp_def, Ĉ, abs_neg, neg_preimage,
      neg_Iic, neg_zero] using
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi a)
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact c.union a
lemma a4 (A ε : ℝ) (hA : 0 < A)
    (b : 0 < ε) (c : ε ≤ A) :
    ∫ x : ℝ, Ĉ A ε x =
      4 + 2 * log (A / ε) := by
  change ∫ x : ℝ, ü A ε |x| = _
  rw [integral_comp_abs]
  have a :
      ∫ x : ℝ in Ioi 0, ü A ε x =
        ∫ x : ℝ, ü A ε x := by
    rw [← Â measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hxzero
    by_cases d : x ∈ Ioi (0 : ℝ)
    · simp [d]
    · simp only [Set.indicator_apply, if_neg d]
      exact (Ĺ A ε x hA b
        (lt_of_le_of_ne (not_lt.1 d) hxzero)).symm
  rw [a, Ř A ε hA b c]
  ring
lemma ae {A ε : ℝ} (hA : 0 ≤ A) (a : 0 ≤ ε) (ξ : ℝ) :
    0 ≤ Ĉ A ε ξ := by
  unfold Ĉ ü Ď ď Ę
  have c : 0 ≤ (Icc (0 : ℝ) A⁻¹).indicator (fun _ => A) |ξ| := indicator_nonneg (fun _ _ => hA) _
  have d : 0 ≤ (Ioc A⁻¹ ε⁻¹).indicator (fun x => x⁻¹) |ξ| := indicator_nonneg (fun x hx => inv_nonneg.2 ((inv_nonneg.2 hA).trans hx.1.le)) _
  have b : 0 ≤ (Ioi ε⁻¹).indicator (fun x => ε⁻¹ * x ^ (-2 : ℝ)) |ξ| := indicator_nonneg (fun x hx => τ (inv_nonneg.2 a) (rpow_nonneg ((inv_nonneg.2 a).trans hx.le) _)) _
  simp only [Pi.add_apply]; linarith

lemma ĕ {A ε L : ℝ} (a : 0 < ε) (hL : 0 ≤ L)
    (p : L + 3 * ε ≤ A) (ξ : ℝ) :
    ‖𝓕 (ă ε L) ξ‖ ≤ Ĉ A ε ξ := by
  have n : 0 < A := by linarith
  have j : ε ≤ A := by linarith
  have m : A⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ n a).2 j
  unfold Ĉ ü Ď ď Ę
  by_cases c : |ξ| ≤ A⁻¹
  · have b : |ξ| ∈ Icc (0 : ℝ) A⁻¹ := ⟨abs_nonneg ξ, c⟩
    have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge c h.1
    have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge (c.trans m) h
    simp only [Pi.add_apply, indicator_of_mem b, indicator_of_notMem e, indicator_of_notMem d, add_zero]
    exact (ő ε L ξ a hL).trans p
  · push Not at c
    have f : ξ ≠ 0 := abs_pos.1 ((inv_pos.2 n).trans c)
    by_cases i : |ξ| ≤ ε⁻¹
    · have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have b : |ξ| ∈ Ioc A⁻¹ ε⁻¹ := ⟨c, i⟩
      have d : |ξ| ∉ Ioi ε⁻¹ := fun h => not_lt_of_ge i h
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_mem b, indicator_of_notMem d, zero_add, add_zero]
      have o : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (π * |ξ|) := ş ε L ξ a hL f
        _ ≤ 1 / (1 * |ξ|) := one_div_le_one_div_of_le (by positivity) (ν o (abs_nonneg ξ))
        _ = |ξ|⁻¹ := by simp
    · push Not at i
      have g : |ξ| ∉ Icc (0 : ℝ) A⁻¹ := fun h => not_lt_of_ge h.2 c
      have e : |ξ| ∉ Ioc A⁻¹ ε⁻¹ := fun h => not_lt_of_ge h.2 i
      have b : |ξ| ∈ Ioi ε⁻¹ := i
      simp only [Pi.add_apply, indicator_of_notMem g, indicator_of_notMem e, indicator_of_mem b, zero_add]
      have k : (1 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
      calc ‖𝓕 (ă ε L) ξ‖ ≤ 1 / (ε * π ^ 2 * |ξ| ^ 2) := Œ ε L ξ a hL f
        _ ≤ 1 / (ε * 1 * |ξ| ^ 2) := one_div_le_one_div_of_le (by positivity)
            (ν (κ k a.le) (Ρ _))
        _ = ε⁻¹ * |ξ| ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (abs_nonneg ξ), rpow_natCast]
            field_simp [a.ne', abs_ne_zero.2 f]

lemma Į (ε L : ℝ) (a : 0 < ε) (hL : 0 ≤ L) :
    Integrable (𝓕 (ă ε L)) :=
  (Ľ (L + 3 * ε) ε (by linarith) a).mono'
    (VectorFourier.fourierIntegral_continuous Ú (innerSL ℝ).continuous₂
      (Ŕ ε L)).aestronglyMeasurable
    (æ volume fun ξ => ĕ a hL le_rfl ξ)

lemma ů (ε L x : ℝ) (a : 0 < ε) (e : -ε ≤ x) (f : x ≤ L + ε) :
    ă ε L x = 1 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = ï 0 ε := by
    funext t; by_cases b : t ∈ Icc (0 : ℝ) ε
    · have d : x - t ∈ Icc (-2 * ε) (L + ε) := ⟨by linarith [b.2], by linarith [b.1]⟩
      simp only [ï, Set.indicator_apply, if_pos b, if_pos d, one_mul]
    · simp only [ï, Set.indicator_apply, if_neg b, zero_mul]
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 1
  rw [c, av 0 ε a.le]; norm_num [a.ne']

lemma Ň (ε L x : ℝ) (hx : L + 2 * ε < x) :
    ă ε L x = 0 := by
  have c : (fun t : ℝ => ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0 := by
    funext t; by_cases a : t ∈ Icc (0 : ℝ) ε
    · have b : x - t ∉ Icc (-2 * ε) (L + ε) := fun h => by linarith [a.2, h.2]
      simp only [ï, Set.indicator_apply, if_pos a, if_neg b, mul_zero]; rfl
    · simp only [ï, Set.indicator_apply, if_neg a, zero_mul]; rfl
  change (ε : ℂ)⁻¹ * (∫ t : ℝ, ï 0 ε t * ï (-2 * ε) (L + ε) (x - t)) = 0
  rw [c]; simp

lemma Ķ (ε L x : ℝ) (b : 0 < ε) (hL : 0 ≤ L)
    (a : ContinuousAt (ă ε L) x) :
    ă ε L x = ∫ ξ : ℝ, Β (ξ * x) • 𝓕 (ă ε L) ξ := by
  have h := (Ŕ ε L).fourierInv_fourier_eq (Į ε L b hL) a
  rw [Real.fourierInv_eq] at h; simpa [mul_comm] using h.symm
end

section
open Finset

lemma Ě (a : ℕ → ℂ) (N q : ℕ) (χ : D q) :
    ñ a N q χ = ∑ n ∈ Icc 1 N, a n * χ (n : Z q) := by
  unfold ñ ô ċ
  simp only [zero_add]
  refine sum_bij (fun n _ => Int.toNat n) ?_ ?_ ?_ ?_
  · intro n hn; have := mem_Ioc.1 hn; exact Ψ.2 ⟨by omega, by omega⟩
  · intro n1 c n2 b h; have := mem_Ioc.1 c; have := mem_Ioc.1 b; omega
  · intro n hn; have := Ψ.1 hn
    exact ⟨(n : ℤ), mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro n hn; have e := (mem_Ioc.1 hn).1
    have d : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [← d]; simp

lemma û (a : ℕ → ℂ) (N : ℕ) :
    ú a N = ą a N := by
  unfold ú ą ċ
  refine sum_bij (fun n _ => Int.toNat n) ?_ ?_ ?_ ?_
  · intro n hn; have := mem_Ioc.1 hn; exact Ψ.2 ⟨by omega, by omega⟩
  · intro n1 c n2 b h; have := mem_Ioc.1 c; have := mem_Ioc.1 b; omega
  · intro n hn; have := Ψ.1 hn
    exact ⟨(n : ℤ), mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

lemma Ÿ (X M N : ℕ) (hX : 2 ≤ X) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    16 + 4 * log ((X : ℝ) + 1) ≤ 40 * log ((X * M * N : ℕ) : ℝ) := by
  have e : X ≤ X * M * N := by simpa [mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul_left X hM) hN
  have f : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have g : (X : ℝ) ≤ ((X * M * N : ℕ) : ℝ) := by exact_mod_cast e
  have a : (1 / 2 : ℝ) ≤ log 2 := by
    have := le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
  have d : (1 / 2 : ℝ) ≤ log ((X * M * N : ℕ) : ℝ) :=
    a.trans (Γ (by norm_num) (by linarith))
  have c : (X : ℝ) + 1 ≤ ((X * M * N : ℕ) : ℝ) ^ 2 := by nlinarith
  have b : log ((X : ℝ) + 1) ≤ 2 * log ((X * M * N : ℕ) : ℝ) := by
    have := Γ (by positivity) c
    simpa [log_pow] using this
  linarith

lemma ğ (X M N Q : ℕ) (a b : ℕ → ℂ)
    (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        Ė a b M N X χ ≤
      (16 + 4 * log ((X : ℝ) + 1)) *
        (√(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
          √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N)) := by
  let ε : ℝ := (log ((X + 1 : ℕ) : ℝ) - log X) / 4
  let A : ℝ := log X + 3 * ε
  have ď : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have f : 0 < ε := by
    dsimp [ε]; have := log_lt_log (by positivity) (show (X : ℝ) < ((X + 1 : ℕ) : ℝ) by push_cast; linarith); linarith
  have ö : 0 < A := by dsimp [A]; linarith [ω X]
  have ò : ε ≤ A := by dsimp [A]; linarith [ω X]
  let t (ξ : ℝ) (c : ℕ → ℂ) (n : ℕ) : ℂ := Β (ξ * log n) • c n
  let P q (χ : D q) (ξ : ℝ) : ℂ := ě (t ξ a) (t ξ b) M N q χ
  let Mf : ℝ → ℝ := Ĉ A ε
  have s : ∀ ξ c L, ú (t ξ c) L = ú c L := fun ξ c L => by
    rw [û, û]
    unfold ą; exact Θ rfl fun n _ => by simp [t]
  have h : ∀ ξ q (χ : D q),
      P q χ ξ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) •
        (a m * b n * χ ((m * n : ℕ) : Z q)) := by
    intro ξ q χ; dsimp [P]; unfold ě
    rw [Ě, Ě, sum_mul_sum]
    refine Θ rfl fun m hm => Θ rfl fun n hn => ?_
    have Ć : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := (Ψ.1 hm).1; omega)
    have Ā : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (Ψ.1 hn).1; omega)
    have ā : Β (ξ * log ((m * n : ℕ) : ℝ)) =
        Β (ξ * log m) * Β (ξ * log n) := by
      rw [Ó, Þ Ć.ne' Ā.ne', mul_add, AddChar.map_add_eq_mul]
    rw [ā]; simp only [t, Û, Circle.coe_mul, Ó, map_mul]; ring
  have i : ∀ q (χ : D q), Continuous (P q χ) := fun q χ => by
    have Ă : P q χ = fun ξ => ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        ((Β (ξ * log ((m * n : ℕ) : ℝ)) : ℂ) * (a m * b n * χ ((m * n : ℕ) : Z q))) := by
      funext ξ; rw [h]; exact Θ rfl fun _ _ => Θ rfl fun _ _ => rfl
    rw [Ă]; refine continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ => ?_
    exact (Continuous.comp continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).mul continuous_const
  have g : Integrable Mf := Ľ A ε ö f
  have e : ∀ ξ, 0 ≤ Mf ξ := ae ö.le f.le
  have d : ∀ q (χ : D q), Integrable fun ξ => Mf ξ * ‖P q χ ξ‖ := fun q χ => by
    let B : ℝ := ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ‖a m * b n * χ ((m * n : ℕ) : Z q)‖
    refine (g.mul_const B).mono'
      (g.aestronglyMeasurable.mul (i q χ).norm.aestronglyMeasurable)
      (æ volume fun ξ => ?_)
    rw [norm_of_nonneg (τ (e ξ) (Ο _))]
    refine κ ?_ (e ξ)
    rw [h]; exact (ς _ _).trans (Ξ fun m _ => (ς _ _).trans (Ξ fun n _ => by simp))
  have w : ∀ q (χ : D q),
      Ė a b M N X χ ≤ ∫ ξ, Mf ξ * ‖P q χ ξ‖ := fun q χ => by
    refine sup'_le _ _ fun Y hY => ?_
    have Ą : Y ≤ X := Õ (υ.1 hY)
    rcases Y with _ | Y
    · have č : ð a b M N 0 q χ = 0 := by
        unfold ð; refine Ç fun m hm => Ç fun n hn => ?_
        have := (Ψ.1 hm).1; have := (Ψ.1 hn).1; have := Ñ (by omega : 0 < m) (by omega : 0 < n); simp [show ¬ m * n ≤ 0 by omega]
      rw [č, norm_zero]; exact integral_nonneg fun ξ => τ (e ξ) (Ο _)
    · set Y' := Y + 1
      let F := 𝓕 (ă ε (log Y'))
      have Ď : 4 * ε ≤ log ((Y' + 1 : ℕ) : ℝ) - log Y' := by
        have õ : (0 : ℝ) < Y' := by exact_mod_cast (show 1 ≤ Y' by omega)
        have ù : (0 : ℝ) < X := by linarith
        have ì : log ((X + 1 : ℕ) : ℝ) - log X = log (1 + 1 / (X : ℝ)) := by
          rw [← log_div (by positivity) ù.ne']; congr 1; push_cast; field_simp
        have ÿ : log ((Y' + 1 : ℕ) : ℝ) - log Y' = log (1 + 1 / (Y' : ℝ)) := by
          rw [← log_div (by positivity) õ.ne']; congr 1; push_cast; field_simp
        have Č : (1 : ℝ) + 1 / (X : ℝ) ≤ 1 + 1 / (Y' : ℝ) := by gcongr
        dsimp [ε]; rw [show 4 * ((log ((X + 1 : ℕ) : ℝ) - log X) / 4) = log ((X + 1 : ℕ) : ℝ) - log X by ring, ì, ÿ]
        exact Γ (by positivity) Č
      have ø : ∀ k : ℕ, 1 ≤ k → (if k ≤ Y' then (1 : ℂ) else 0) = ∫ ξ, Β (ξ * log k) • F ξ := fun k þ => by
        have ċ : 0 ≤ log k := ω k
        by_cases í : k ≤ Y'
        · rw [if_pos í]
          have Ċ : log k ≤ log Y' := Γ (by exact_mod_cast þ) (by exact_mod_cast í)
          have p : ContinuousAt (ă ε (log Y')) (log k) :=
            (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℂ)) (log k)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) fun y hy =>
                ů ε (log Y') y f hy.1.le hy.2.le)
          rw [← ů ε (log Y') (log k) f (by linarith) (by linarith)]
          exact Ķ ε (log Y') (log k) f (ω Y') p
        · rw [if_neg í]
          have ï : log Y' + 2 * ε < log k := by
            have := Γ (by positivity) (by exact_mod_cast (show Y' + 1 ≤ k by omega) : ((Y' + 1 : ℕ) : ℝ) ≤ k); linarith
          have p : ContinuousAt (ă ε (log Y')) (log k) :=
            (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) (log k)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ï) fun y hy => Ň ε (log Y') y hy)
          rw [← Ň ε (log Y') (log k) ï]
          exact Ķ ε (log Y') (log k) f (ω Y') p
      have j : Integrable F := Į ε (log Y') f (ω Y')
      have o : ∀ m n : ℕ, Integrable fun ξ =>
          Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) := fun m n => by
        have ì : Integrable fun ξ => Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ :=
          j.norm.mono'
            ((Continuous.comp continuous_subtype_val (Ú.comp (continuous_id.mul continuous_const))).aestronglyMeasurable.mul j.aestronglyMeasurable)
            (æ volume fun ξ => by simp)
        exact ì.mul_const _
      have ü : ð a b M N Y' q χ = ∫ ξ, F ξ * P q χ ξ := by
        unfold ð
        calc _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, ∫ ξ, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) := by
              refine Θ rfl fun m hm => Θ rfl fun n hn => ?_
              rw [integral_mul_const, ← ø (m * n) (Ñ (Ψ.1 hm).1 (Ψ.1 hn).1)]; split_ifs <;> simp
          _ = ∑ m ∈ Icc 1 M, ∫ ξ, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) :=
              Θ rfl fun m _ => (integral_finsetSum _ fun n _ => o m n).symm
          _ = ∫ ξ, ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, Β (ξ * log ((m * n : ℕ) : ℝ)) • F ξ * (a m * b n * χ ((m * n : ℕ) : Z q)) :=
              (integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => o m n).symm
          _ = _ := integral_congr_ae (æ volume fun ξ => by
              dsimp only; symm; rw [h, Ä]
              refine Θ rfl fun m _ => ?_; rw [Ä]; refine Θ rfl fun n _ => ?_; simp only [Û]; ring)
      have ô : log Y' + 3 * ε ≤ A := by
        dsimp [A]; linarith [Γ (show (0 : ℝ) < Y' by exact_mod_cast (show 1 ≤ Y' by omega)) (show (Y' : ℝ) ≤ X by exact_mod_cast Ą)]
      have î : ∀ ξ, ‖F ξ * P q χ ξ‖ ≤ Mf ξ * ‖P q χ ξ‖ := fun ξ => by
        rw [Ã]; exact ν (ĕ f (ω Y') ô ξ) (Ο _)
      have v : Integrable fun ξ => ‖F ξ * P q χ ξ‖ :=
        (d q χ).mono' ((j.aestronglyMeasurable.mul (i q χ).aestronglyMeasurable).norm)
          (æ volume fun ξ => by rw [norm_of_nonneg (Ο _)]; exact î ξ)
      rw [ü]
      exact (norm_integral_le_integral_norm _).trans (integral_mono v (d q χ) î)
  let K : ℝ := √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
      √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N)
  have r : (fun ξ => Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖) =
      fun ξ => ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) := by
    funext ξ; rw [Ä]; refine Θ rfl fun q _ => ?_
    rw [← mul_assoc, mul_comm (Mf ξ), mul_assoc, Ä]
  have x : Integrable fun ξ => Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖ := by
    rw [r]; exact integrable_finsetSum _ fun q _ => (integrable_finsetSum _ fun χ _ => d q χ).const_mul _
  have u : ∫ ξ, Mf ξ ≤ 16 + 4 * log ((X : ℝ) + 1) := by
    dsimp [Mf]; rw [a4 A ε ö f ò]
    have ý : 1 / ((X : ℝ) + 1) ≤ log ((X + 1 : ℕ) : ℝ) - log X := by
      have ì := è (show (0 : ℝ) < (X : ℝ) / ((X : ℝ) + 1) by positivity)
      rw [log_div (by positivity) (by positivity)] at ì
      have ÿ : (X : ℝ) / ((X : ℝ) + 1) - 1 = -(1 / ((X : ℝ) + 1)) := by field_simp; ring
      push_cast; linarith
    have z : 1 / (4 * ((X : ℝ) + 1)) ≤ ε := by
      have : 1 / (4 * ((X : ℝ) + 1)) = (1 / ((X : ℝ) + 1)) / 4 := by field_simp
      dsimp [ε]; linarith
    have ó : A ≤ 2 * ((X : ℝ) + 1) := by
      have đ : log X ≤ (X : ℝ) - 1 := è (by positivity)
      have Đ : log ((X + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
        have := è (show (0 : ℝ) < ((X + 1 : ℕ) : ℝ) by positivity)
        have : ((X + 1 : ℕ) : ℝ) - 1 = (X : ℝ) := by push_cast; ring
        linarith
      dsimp [A, ε]; linarith [ω X]
    have ñ : A / ε ≤ 8 * ((X : ℝ) + 1) ^ 2 :=
      (div_le_div₀ (by positivity) ó (by positivity) z).trans (by field_simp; ring_nf; rfl)
    have ć : log 8 ≤ 6 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]
      have := è (show (0 : ℝ) < 2 by norm_num); push_cast; linarith
    have ĉ : log (A / ε) ≤ 6 + 2 * log ((X : ℝ) + 1) := by
      calc log (A / ε) ≤ log (8 * ((X : ℝ) + 1) ^ 2) := Γ (by positivity) ñ
        _ = log 8 + 2 * log ((X : ℝ) + 1) := by rw [Þ (by norm_num) (by positivity), log_pow]; ring
        _ ≤ _ := by linarith
    linarith
  calc _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ∫ ξ, Mf ξ * ‖P q χ ξ‖ :=
        Ξ fun q _ => κ (Ξ fun χ _ => w q χ) (by positivity)
    _ = ∑ q ∈ Icc 1 Q, ∫ ξ, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) :=
        Θ rfl fun q _ => by rw [← integral_finsetSum _ fun χ _ => d q χ, ← integral_const_mul]
    _ = ∫ ξ, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, (Mf ξ * ‖P q χ ξ‖) :=
        (integral_finsetSum _ fun q _ => (integrable_finsetSum _ fun χ _ => d q χ).const_mul _).symm
    _ = ∫ ξ, Mf ξ * ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖P q χ ξ‖ := by rw [← r]
    _ ≤ ∫ ξ, Mf ξ * K := integral_mono x (g.mul_const K) fun ξ =>
        κ (by simpa only [K, P, s] using ų M N Q (t ξ a) (t ξ b) hQ) (e ξ)
    _ = (∫ ξ, Mf ξ) * K := integral_mul_const K _
    _ ≤ (16 + 4 * log ((X : ℝ) + 1)) * K := ν u (by dsimp [K]; positivity)
def a5 {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (b : ℕ) : ArithmeticFunction R :=
  ⟨fun n => if n ≤ b then a n else 0, by simp⟩
@[simp]
def Đ (u : ℕ) : ArithmeticFunction ℝ :=
  a5 Λ u
def ň (v : ℕ) : ArithmeticFunction ℝ :=
  a5 μ v
def ģ (v : ℕ) : ArithmeticFunction ℝ :=
  ň v * ArithmeticFunction.log
def Ĥ (u v : ℕ) : ArithmeticFunction ℝ :=
  Đ u * ň v * ζ
def ĥ (u v : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.log - Đ u * ζ) *
    (μ - ň v)
def Ċ (a : ArithmeticFunction ℝ)
    (y : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Icc 1 y, (a n : ℂ) * f n
def ř (y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ Λ y f
def ľ (v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (ģ v) y f
def Ł (u v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (Ĥ u v) y f
def Ĭ (u v y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (ĥ u v) y f
def Ź (u y : ℕ) (f : ℕ → ℂ) : ℂ :=
  Ċ (Đ u) y f

lemma ap (u v : ℕ) :
    Λ =
      ģ v - Ĥ u v + ĥ u v + Đ u := by
  have a :
      ζ *
          μ = 1 :=
    ArithmeticFunction.coe_zeta_mul_coe_moebius
  calc
    Λ =
        ArithmeticFunction.log *
          μ :=
      ArithmeticFunction.log_mul_moebius_eq_vonMangoldt.symm
    _ = ģ v - Ĥ u v + ĥ u v + Đ u := by
      calc
        ArithmeticFunction.log *
            μ =
          ģ v - Ĥ u v + ĥ u v + Đ u +
            Đ u *
              (ζ *
                μ - 1) := by
            unfold ģ Ĥ ĥ
            ring
        _ = _ := by rw [a]; simp
lemma b3 (v n : ℕ) :
    ģ v n =
      ∑ pr ∈ β n,
        (if pr.1 ≤ v then
          (μ pr.1)
        else 0) * log pr.2 := by
  unfold ģ
  rw [θ]
  apply Θ rfl
  intro pr a
  simp [ň, a5, ArithmeticFunction.log_apply]
lemma b4 (u v n : ℕ) :
    Ĥ u v n =
      ∑ pr ∈ β n,
        (∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then Λ fc.1 else 0) *
            (if fc.2 ≤ v then
              (μ fc.2)
            else 0)) *
          (ζ pr.2) := by
  unfold Ĥ
  rw [θ]
  apply Θ rfl
  intro pr b
  apply congrArg (fun value : ℝ =>
    value * (ζ pr.2))
  rw [θ]
  apply Θ rfl
  intro fc a
  simp [Đ, ň, a5]
lemma ź (u : ℕ) :
    ArithmeticFunction.log - Đ u * ζ =
      (Λ - Đ u) * ζ := by
  rw [← Ù]
  ring
lemma b5 (u v n : ℕ) :
    ĥ u v n =
      ∑ pr ∈ β n,
        (∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then 0 else Λ fc.1) *
            (ζ fc.2)) *
          (if pr.2 ≤ v then 0 else
            (μ pr.2)) := by
  rw [ĥ, ź]
  rw [θ]
  apply Θ rfl
  intro pr f
  have c :
      ((Λ - Đ u) *
          ζ) pr.1 =
        ∑ fc ∈ β pr.1,
          (if fc.1 ≤ u then 0 else Λ fc.1) *
            (ζ fc.2) := by
    rw [θ]
    apply Θ rfl
    intro fc e
    have d :
        (Λ - Đ u) fc.1 =
          if fc.1 ≤ u then 0 else Λ fc.1 := by
      change Λ fc.1 -
        (if fc.1 ≤ u then Λ fc.1 else 0) = _
      by_cases a : fc.1 ≤ u <;> simp [a]
    rw [d]
  have b :
      (μ - ň v) pr.2 =
        if pr.2 ≤ v then 0 else
          (μ pr.2) := by
    change (μ pr.2) -
      (if pr.2 ≤ v then
        (μ pr.2) else 0) = _
    by_cases a : pr.2 ≤ v <;> simp [a]
  rw [c, b]

lemma b6 {X u M N Q A B : ℝ} (hX : 0 ≤ X) (hu : 0 < u) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hQ : 0 ≤ Q) (g : M * N ≤ X) (c : u ≤ 2 * M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (e : 4 * M ^ 2 * N * Q ^ 2 ≤ 4 * A ^ 2) (h : X * Q / √u ≤ B) :
    √(((2 * M + Q ^ 2) * (2 * M)) * ((N + Q ^ 2) * N)) ≤ 2 * X + 2 * B + 2 * A + 2 * (√X * Q ^ 2) := by
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have j : 4 * M ^ 2 * N ^ 2 ≤ 4 * X ^ 2 := by nlinarith [τ hM hN]
  have k : 2 * M * N ^ 2 * Q ^ 2 ≤ 4 * B ^ 2 := by
    have b : M * N ^ 2 * u ≤ 2 * X ^ 2 := by
      have := κ c (show 0 ≤ M * N ^ 2 by positivity)
      nlinarith [τ hM hN]
    have a := (le_div_iff₀ hu).2 b
    have f : 2 * M * N ^ 2 * Q ^ 2 ≤ 4 * (X * Q / √u) ^ 2 := by
      rw [div_pow, mul_pow, à hu.le]
      calc 2 * M * N ^ 2 * Q ^ 2 = 2 * (M * N ^ 2) * Q ^ 2 := by ring
        _ ≤ 2 * (2 * X ^ 2 / u) * Q ^ 2 := ν (κ a (by norm_num)) (Ρ _)
        _ = 4 * (X ^ 2 * Q ^ 2 / u) := by ring
    nlinarith [show 0 ≤ X * Q / √u by positivity]
  have i : 2 * M * N * Q ^ 4 ≤ 4 * (√X * Q ^ 2) ^ 2 := by
    rw [mul_pow, à hX]; nlinarith [å hQ 4]
  have d : ((2 * M + Q ^ 2) * (2 * M)) * ((N + Q ^ 2) * N) =
      4 * M ^ 2 * N ^ 2 + 4 * M ^ 2 * N * Q ^ 2 + 2 * M * N ^ 2 * Q ^ 2 + 2 * M * N * Q ^ 4 := by ring
  rw [d]; nlinarith [show 0 ≤ √X * Q ^ 2 by positivity]

lemma ţ (a b : ℕ → ℂ) (X Q : ℕ) (hX : 2 ≤ X) (hQ : 1 ≤ Q)
    (P : ℕ → Prop) [DecidablePred P] (ú : a 1 = 0)
    (ha : ∀ m, 1 ≤ m → ‖a m‖ ≤ log m) (hb : ∀ n, 1 ≤ n → n ≤ X → ‖b n‖ ≤ 1)
    (ì : ∀ k ≤ Nat.log 2 X, ¬ P k →
      ∀ m, 2 ^ k < m → m ≤ 2 * 2 ^ k → ∀ n, 1 ≤ n → n ≤ X / 2 ^ k → a m * b n = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (z : ∀ k ≤ Nat.log 2 X, P k →
      √((((2 * (2 ^ k : ℕ) : ℝ) + (Q : ℝ) ^ 2) * (2 * (2 ^ k : ℕ) : ℝ)) *
        ((((X / 2 ^ k : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((X / 2 ^ k : ℕ) : ℝ))) ≤ C) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) ≤
      11520 * log X ^ 3 * C := by
  let K := (range (Nat.log 2 X + 1)).filter P
  let c (k m : ℕ) : ℂ := if 2 ^ k < m ∧ m ≤ 2 * 2 ^ k then a m else 0
  have v : ∀ Y ≤ X, ∀ q (χ : D q),
      ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) =
        ∑ k ∈ K, ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) Y q χ := by
    intro Y hYX q χ
    have ô : ∀ m ∈ Icc 1 Y, a m = ∑ k ∈ range (Nat.log 2 X + 1), c k m := by
      intro m hm
      have ā := (Ψ.1 hm).1; have Ă : m ≤ X := (Ψ.1 hm).2.trans hYX
      by_cases t : m = 1
      · subst t; rw [ú]; symm; refine Ç fun k _ => ?_
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); simp [c]
      · set r := Nat.log 2 (m - 1)
        have g : 2 ^ r < m := by have := Ü 2 (show m - 1 ≠ 0 by omega); dsimp [r]; omega
        have ù : m ≤ 2 * 2 ^ r := by have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m - 1); rw [pow_succ'] at this; dsimp [r]; omega
        rw [sum_eq_single r]
        · simp [c, g, ù]
        · intro k _ hk; simp only [c, ite_eq_right_iff]; intro ⟨t', ò'⟩; exfalso; apply hk
          exact (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩) |>.2 ⟨by omega, by rw [pow_succ']; omega⟩).symm
        · intro h; exact absurd (υ.2 (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))) h
    have t : ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) =
        ∑ k ∈ range (Nat.log 2 X + 1),
          ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) := by
      calc _ = ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), (∑ k ∈ range (Nat.log 2 X + 1), c k m) * b n * χ ((m * n : ℕ) : Z q) :=
            Θ rfl fun m hm => Θ rfl fun n _ => by rw [← ô m hm]
        _ = ∑ m ∈ Icc 1 Y, ∑ k ∈ range (Nat.log 2 X + 1), ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) :=
            Θ rfl fun m _ => by simp_rw [Å]; exact â
        _ = _ := â
    rw [t]
    have ò : ∀ k ∈ range (Nat.log 2 X + 1),
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), c k m * b n * χ ((m * n : ℕ) : Z q) =
          ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) Y q χ := by
      intro k _; unfold ð
      rw [sum_sigma', sum_sigma']
      refine sum_bij_ne_zero (fun x _ _ => x) ?_ (fun _ _ _ _ _ _ h => h) ?_ ?_
      · rintro ⟨m, n⟩ hx hne; simp only [mem_sigma, Ψ] at hx ⊢
        have g : 2 ^ k < m ∧ m ≤ 2 * 2 ^ k := by by_contra hc; simp [c, hc] at hne
        have d : m * n ≤ Y := by simpa [Ð] using (À (by omega : 0 < m)).1 hx.2.2
        have ó : n ≤ X / 2 ^ k := (À (by positivity)).2 (by
          calc n * 2 ^ k ≤ n * m := Nat.mul_le_mul_left n g.1.le
            _ = m * n := Ð n m
            _ ≤ X := d.trans hYX)
        exact ⟨⟨hx.1.1, g.2⟩, ⟨hx.2.1, ó⟩⟩
      · rintro ⟨m, n⟩ hy hne; simp only [mem_sigma, Ψ] at hy
        have d : m * n ≤ Y := by by_contra hc; simp [hc] at hne
        refine ⟨⟨m, n⟩, mem_sigma.2 ⟨Ψ.2 ⟨hy.1.1, (Ö m (by omega : 0 < n)).trans d⟩,
          Ψ.2 ⟨hy.2.1, (À (by omega : 0 < m)).2 (by simpa [Ð] using d)⟩⟩,
          by simpa [d] using hne, rfl⟩
      · rintro ⟨m, n⟩ hx _; simp only [mem_sigma, Ψ] at hx
        have d : m * n ≤ Y := by simpa [Ð] using (À (by omega : 0 < m)).1 hx.2.2
        simp [d]
    rw [Θ rfl ò]; symm
    refine sum_subset (filter_subset _ _) fun k hk ï => ?_
    unfold ð
    refine Ç fun m _ => Ç fun n hn => ?_
    by_cases e : 2 ^ k < m ∧ m ≤ 2 * 2 ^ k
    · simp [c, e, ì k (Nat.lt_succ_iff.1 (υ.1 hk)) (fun hp => ï (Ω.2 ⟨hk, hp⟩)) m e.1 e.2 n (Ψ.1 hn).1 (Ψ.1 hn).2]
    · simp [c, e]
  have i : ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) ≤
      ∑ k ∈ K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ := by
    calc _ ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
            ∑ k ∈ K, Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ :=
          Ξ fun q _ => κ (Ξ fun χ _ =>
            sup'_le _ _ fun Y hY => by
              rw [v Y (Õ (υ.1 hY)) q χ]
              exact (ς _ _).trans (Ξ fun k _ =>
                ã (f := fun y => ‖ð (c k) b (2 * 2 ^ k) (X / 2 ^ k) y q χ‖) hY)) (by positivity)
      _ = _ := by simp_rw [â (s := ë _), Ä]; exact â
  have ö : 0 ≤ log X := ω X
  have p : ∀ k ∈ K, ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      Ė (c k) b (2 * 2 ^ k) (X / 2 ^ k) X χ ≤ 2880 * log X ^ 2 * C := by
    intro k hk
    have o : k ≤ Nat.log 2 X := Nat.lt_succ_iff.1 (υ.1 (Ω.1 hk).1)
    let M : ℕ := 2 * 2 ^ k; let N : ℕ := X / 2 ^ k
    have j := ğ X M N Q (c k) b hX hQ
    rw [û, û] at j
    have õ : ą (c k) M ≤ (M : ℝ) * log M ^ 2 := by
      calc ∑ m ∈ Icc 1 M, ‖c k m‖ ^ 2 ≤ ∑ _m ∈ Icc 1 M, log M ^ 2 := Ξ fun m hm => by
            have ø : ‖c k m‖ ≤ log M := by
              by_cases î : 2 ^ k < m ∧ m ≤ M
              · dsimp [c]; rw [if_pos î]
                exact (ha m (Ψ.1 hm).1).trans (Γ (by exact_mod_cast (Ψ.1 hm).1) (by exact_mod_cast î.2))
              · rw [show c k m = 0 by simp [c, M, î], norm_zero]; exact ω _
            exact Α (Ο _) ø 2
        _ = _ := by simp
    have ñ : ą b N ≤ N := by
      calc ∑ n ∈ Icc 1 N, ‖b n‖ ^ 2 ≤ ∑ _n ∈ Icc 1 N, (1 : ℝ) := Ξ fun n hn => by
            have := hb n (Ψ.1 hn).1 ((Ψ.1 hn).2.trans (Nat.div_le_self X _))
            nlinarith [Ο (b n)]
        _ = _ := by simp
    have ý : 16 + 4 * log ((X : ℝ) + 1) ≤ 40 * log X := by
      simpa using Ÿ X 1 1 hX (by norm_num) (by norm_num)
    have ü : log M ≤ 2 * log X := by
      have í : 2 ^ k ≤ X := (Nat.pow_le_pow_right (by omega) o).trans (Ü 2 (by omega))
      dsimp [M]; rw [Ó, Nat.cast_ofNat, Þ (by norm_num) (by positivity)]
      linarith [Γ (by norm_num) (show (2 : ℝ) ≤ X by exact_mod_cast hX),
        Γ (by positivity) (show ((2 ^ k : ℕ) : ℝ) ≤ X by exact_mod_cast í)]
    have u : √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ą (c k) M) *
        √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ą b N) ≤ 36 * log M * C := by
      calc _ ≤ √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ((M : ℝ) * log M ^ 2)) *
              √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * N) :=
            σ (Υ (κ õ (by positivity)))
              (Υ (κ ñ (by positivity))) (Τ _) (Τ _)
        _ = 36 * log M * √((((M : ℝ) + (Q : ℝ) ^ 2) * M) * (((N : ℝ) + (Q : ℝ) ^ 2) * N)) := by
            rw [← sqrt_mul (by positivity),
              show 36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ((M : ℝ) * log M ^ 2) * (36 * ((N : ℝ) + (Q : ℝ) ^ 2) * N) =
                (36 * log M) ^ 2 * ((((M : ℝ) + (Q : ℝ) ^ 2) * M) * (((N : ℝ) + (Q : ℝ) ^ 2) * N)) by ring,
              sqrt_mul (Ρ _), sqrt_sq (by have := ω M; positivity)]
        _ ≤ 36 * log M * C := by
            refine κ ?_ (by have := ω M; positivity)
            simpa [M, N, Ó, Nat.cast_ofNat] using z k o (Ω.1 hk).2
    calc _ ≤ (16 + 4 * log ((X : ℝ) + 1)) * (36 * log M * C) :=
          j.trans (κ u (by have := Ý (show (1 : ℝ) ≤ X + 1 by linarith [show (2 : ℝ) ≤ X by exact_mod_cast hX]); positivity))
      _ ≤ (40 * log X) * (36 * (2 * log X) * C) := by gcongr
      _ = 2880 * log X ^ 2 * C := by ring
  have w : (K.card : ℝ) ≤ 4 * log X := by
    have þ : (Nat.log 2 X : ℝ) * log 2 ≤ log X := by
      simpa [log_pow] using Γ (by positivity) (show ((2 : ℝ) ^ Nat.log 2 X) ≤ X by exact_mod_cast Ü 2 (by omega))
    have ÿ : (1 / 2 : ℝ) ≤ log 2 := by have := le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
    have Ā : (K.card : ℝ) ≤ Nat.log 2 X + 1 := by exact_mod_cast (card_filter_le _ _).trans (by simp)
    nlinarith [Γ (by norm_num) (show (2 : ℝ) ≤ X by exact_mod_cast hX)]
  calc _ ≤ ∑ _k ∈ K, (2880 * log X ^ 2 * C) := i.trans (Ξ p)
    _ = (K.card : ℝ) * (2880 * log X ^ 2 * C) := by simp
    _ ≤ (4 * log X) * (2880 * log X ^ 2 * C) := ν w (by positivity)
    _ = 11520 * log X ^ 3 * C := by ring

def Ć (u v X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖Ĭ u v Y (fun n => χ (n : Z q))‖
def ń (u v X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u v X q χ
def Ġ (X u Q : ℕ) : ℝ :=
  2 * (X : ℝ) + 4 * ((X : ℝ) * Q / √u) + 2 * (√X * (Q : ℝ) ^ 2)
lemma Ť (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ń u u X Q ≤ 11520 * log X ^ 3 * Ġ X u Q := by
  let a (m : ℕ) : ℂ := ((∑ p ∈ β m,
    (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 : ℝ) : ℂ)
  let b (n : ℕ) : ℂ := if n ≤ u then 0 else ((μ n : ℝ) : ℂ)
  have s : ∀ Y q (χ : D q),
      Ĭ u u Y (fun n => χ (n : Z q)) =
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q) := by
    intro Y q χ; unfold Ĭ Ċ
    simp_rw [b5, Ê, Ë, Å]
    rw [← č (fun m n => a m * b n * χ ((m * n : ℕ) : Z q)) Y]
    refine Θ rfl fun k _ => Θ rfl fun p hp => ?_
    rw [(γ.1 hp).1]; dsimp [a, b]; by_cases h : p.2 ≤ u <;> simp [h]
  have d : ń u u X Q = ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * b n * χ ((m * n : ℕ) : Z q)‖) := by
    unfold ń Ć; simp_rw [s]
  rw [d]
  have e : ∀ m ≤ u, a m = 0 := fun m hm => by
    dsimp [a]; rw [Complex.ofReal_eq_zero]; refine Ç fun p hp => ?_
    have : p.1 ≤ u := ((Ö p.1 (Á (η hp))).trans_eq (γ.1 hp).1).trans hm
    simp [this]
  refine ţ a b X Q hX hQ (fun k => u < 2 * 2 ^ k ∧ u < X / 2 ^ k)
    (e 1 hu) ?_ ?_ ?_ (Ġ X u Q) (by unfold Ġ; positivity) ?_
  · intro m _
    have v : 0 ≤ ∑ p ∈ β m, (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 :=
      Æ fun p hp => by by_cases h : p.1 ≤ u <;> simp [h, Μ (η hp)]
    have r : ∑ p ∈ β m, (if p.1 ≤ u then (0 : ℝ) else Λ p.1) * ζ p.2 ≤ log m := by
      calc _ ≤ ∑ p ∈ β m, Λ p.1 * ζ p.2 :=
            Ξ fun p hp => by by_cases h : p.1 ≤ u <;> simp [h, Μ (η hp)]
        _ = (Λ * ζ) m := (θ (f := Λ) (g := ζ) (n := m)).symm
        _ = log m := by rw [Ù]; rfl
    simpa only [a, É, norm_eq_abs, ψ v] using r
  · intro n _ _; dsimp [b]; by_cases h : n ≤ u
    · simp [h]
    · rw [if_neg h]; rcases Κ n with h0 | h0 | h0 <;> simp [h0]
  · intro k _ x m _ z n _ y
    by_cases w : u < 2 * 2 ^ k
    · simp [b, show n ≤ u by omega]
    · simp [e m (by omega)]
  · intro k _ ⟨w, h2⟩
    have t : ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ X := by exact_mod_cast (show 2 ^ k * (X / 2 ^ k) ≤ X by simpa [Ð] using Nat.div_mul_le_self X (2 ^ k))
    have c : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    have j : 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * ((X : ℝ) * Q / √u) ^ 2 := by
      have o : ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * u ≤ (X : ℝ) ^ 2 := by
        calc _ ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) :=
              κ (by exact_mod_cast h2.le) (by positivity)
          _ = (((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ)) ^ 2 := by ring
          _ ≤ (X : ℝ) ^ 2 := by nlinarith [show (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) by positivity]
      have i := (le_div_iff₀ c).2 o
      rw [div_pow, mul_pow, à c.le]
      calc 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 =
            4 * (((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ)) * (Q : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((X : ℝ) ^ 2 / u) * (Q : ℝ) ^ 2 := ν (κ i (by norm_num)) (Ρ _)
        _ = 4 * ((X : ℝ) ^ 2 * (Q : ℝ) ^ 2 / u) := by ring
    have ì := b6 (by positivity) c (by positivity) (by positivity) (by positivity)
      t (by exact_mod_cast w.le) (by positivity) (by positivity) j le_rfl
    unfold Ġ; linarith

def ö (_ : ℤ) : ℂ := 1
lemma ĭ
    {q : ℕ} [NeZero q] (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    ‖î ö M N q u‖ =
      ‖ò N (ø u : ℝ)‖ := by
  have a : q ∈ Icc 1 q :=
    Ψ.2 ⟨NeZero.pos q, le_rfl⟩
  rw [Ē a
    ö M N u]
  simp [Ă, ÿ,
    ö, ò, í]
lemma ax {q : ℕ} [NeZero q] (hq : 1 < q) (u : (Z q)ˣ) :
    0 < u.1.val := by
  have a := ł u
  have c : Ne u.1.val 0 := by
    intro b
    have : q = 1 := by simpa [b] using a
    omega
  exact Á c
lemma ŭ (N : ℕ) {q : ℕ} [NeZero q]
    (hq : 1 < q) (u : (Z q)ˣ) :
    ‖ò N (ø u : ℝ)‖ ≤
      ((q : ℝ) / 2) *
        (((u.1.val : ℝ))⁻¹ + ((q - u.1.val : ℕ) : ℝ)⁻¹) := by
  have e : 0 < (q : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have g : 0 < u.1.val := ax hq u
  have i : 0 < (u.1.val : ℝ) := by exact_mod_cast g
  have c : u.1.val < q := ZMod.val_lt u.val
  have n : u.1.val ≤ q := c.le
  have h : 0 < q - u.1.val := Nat.sub_pos_of_lt c
  have j : 0 < ((q - u.1.val : ℕ) : ℝ) := by exact_mod_cast h
  have d : (ø u : ℝ) = (u.1.val : ℝ) / (q : ℝ) := by
    unfold ø
    push_cast
    rfl
  have b : 0 < (ø u : ℝ) := by rw [d]; positivity
  have m : (ø u : ℝ) < 1 := by
    rw [d, div_lt_one e]
    exact_mod_cast c
  have o := Ĵ (N := N)
    b.ne' (by rw [abs_of_pos b]; exact m)
  apply o.trans
  rw [þ, abs_of_pos b]
  by_cases k : (ø u : ℝ) ≤ 1 - (ø u : ℝ)
  · rw [min_eq_left k, d]
    have a : 1 / (2 * ((u.1.val : ℝ) / (q : ℝ))) =
        ((q : ℝ) / 2) * (u.1.val : ℝ)⁻¹ := by
      field_simp [e.ne', i.ne']
    rw [a]
    exact κ
      (le_add_of_nonneg_right (inv_nonneg.2 j.le)) (by positivity)
  · rw [min_eq_right (le_of_not_ge k), d]
    have f : 1 - (u.1.val : ℝ) / (q : ℝ) =
        ((q - u.1.val : ℕ) : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub n]
      field_simp [e.ne']
    rw [f]
    have a : 1 / (2 * (((q - u.1.val : ℕ) : ℝ) / (q : ℝ))) =
        ((q : ℝ) / 2) * ((q - u.1.val : ℕ) : ℝ)⁻¹ := by
      field_simp [e.ne', j.ne']
    rw [a]
    exact κ
      (le_add_of_nonneg_left (inv_nonneg.2 i.le)) (by positivity)
def ĉ (q a : ℕ) : ℝ :=
  ((q : ℝ) / 2) * (((a : ℝ))⁻¹ + ((q - a : ℕ) : ℝ)⁻¹)
def ũ (q : ℕ) : Finset ℕ :=
  univ.image fun u : (Z q)ˣ => u.1.val
lemma aq {q : ℕ} [NeZero q] (hq : 1 < q) :
    ũ q ⊆ Ico 1 q := by
  intro a ha
  rw [ũ] at ha
  rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩
  exact mem_Ico.2 ⟨ax hq u, ZMod.val_lt u.val⟩
lemma Ś {q : ℕ} [NeZero q] :
    ∑ u : (Z q)ˣ, ĉ q u.1.val =
      ∑ a ∈ ũ q, ĉ q a := by
  rw [ũ]
  symm
  apply sum_image
  intro u hu v hv b
  apply Units.ext
  exact ZMod.val_injective q b
lemma Ů (q : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ Ico 1 q, ĉ q a =
      (q : ℝ) * (harmonic (q - 1) : ℝ) := by
  have d :
      (∑ a ∈ Ico 1 q, ((q - a : ℕ) : ℝ)⁻¹) =
        ∑ a ∈ Ico 1 q, (a : ℝ)⁻¹ := by
    simpa using
      (Finset.sum_Ico_reflect (fun a : ℕ => (a : ℝ)⁻¹) 1
        (m := q) (n := q) (by omega))
  have c : Ico 1 q = Icc 1 (q - 1) := by
    ext a
    simp only [mem_Ico, Ψ]
    omega
  have b :
      (∑ a ∈ Ico 1 q, (a : ℝ)⁻¹) =
        (harmonic (q - 1) : ℝ) := by
    rw [c, harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  unfold ĉ
  rw [← Ä]
  rw [È]
  rw [d, b]
  ring
lemma ť (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ ≤
      (q : ℝ) * (harmonic (q - 1) : ℝ) := by
  calc
    (∑ u : (Z q)ˣ,
        ‖î ö M N q u‖) =
        ∑ u : (Z q)ˣ, ‖ò N (ø u : ℝ)‖ := by
      apply Θ rfl
      intro u hu
      exact ĭ M N u
    _ ≤ ∑ u : (Z q)ˣ, ĉ q u.1.val := by
      apply Ξ
      intro u hu
      exact ŭ N hq u
    _ = ∑ a ∈ ũ q, ĉ q a :=
      Ś
    _ ≤ ∑ a ∈ Ico 1 q, ĉ q a := by
      apply Φ (aq hq)
      intro a c b
      unfold ĉ
      positivity
    _ = (q : ℝ) * (harmonic (q - 1) : ℝ) :=
      Ů q hq.le
lemma Ż (q : ℕ) (hq : 1 < q) :
    (harmonic (q - 1) : ℝ) ≤ 2 * log (2 * (q : ℝ)) := by
  have g : 1 ≤ q := hq.le
  have b : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have c : 0 < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast b
  have d : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.sub_le q 1
  have f : log ((q - 1 : ℕ) : ℝ) ≤ log (q : ℝ) :=
    Γ c d
  have i : 0 ≤ log (q : ℝ) := Ý (by exact_mod_cast g)
  have e : (1 / 2 : ℝ) ≤ log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num)
    norm_num at h ⊢
    linarith
  have a : log (2 * (q : ℝ)) =
      log 2 + log (q : ℝ) := by
    rw [Þ (by norm_num : Ne (2 : ℝ) 0)]
    exact_mod_cast (Ò (lt_trans Nat.zero_lt_one hq))
  calc
    (harmonic (q - 1) : ℝ) ≤ 1 + log ((q - 1 : ℕ) : ℝ) :=
      harmonic_le_one_add_log (q - 1)
    _ ≤ 2 * log (2 * (q : ℝ)) := by
      rw [a]
      linarith
lemma aa (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ ≤
      2 * (q : ℝ) * log (2 * (q : ℝ)) := by
  calc
    _ ≤ (q : ℝ) * (harmonic (q - 1) : ℝ) :=
      ť M N hq
    _ ≤ (q : ℝ) * (2 * log (2 * (q : ℝ))) := by
      exact κ (Ż q hq) (by positivity)
    _ = 2 * (q : ℝ) * log (2 * (q : ℝ)) := by ring
lemma Ņ (M : ℤ) (N : ℕ)
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : D q) :
    ‖ù
        (î ö M N q) χ‖ ≤
      2 * (q : ℝ) * log (2 * (q : ℝ)) := by
  unfold ù
  calc
    ‖∑ u : (Z q)ˣ,
        î ö M N q u *
          χ (u : Z q)‖ ≤
        ∑ u : (Z q)ˣ,
          ‖î ö M N q u *
            χ (u : Z q)‖ := ς _ _
    _ = ∑ u : (Z q)ˣ,
        ‖î ö M N q u‖ := by
      apply Θ rfl
      intro u hu
      rw [Ã, DirichletCharacter.unit_norm_eq_one, mul_one]
    _ ≤ _ := aa M N hq
lemma bn {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : D q}
    (g : IsPrimitive χ) (M : ℤ) (N : ℕ) :
    ‖ô ö M N q χ‖ ≤
      2 * √ (q : ℝ) * log (2 * (q : ℝ)) := by
  have d : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact g
  have b : 0 ≤ (q : ℝ) := by positivity
  have c : 0 < √ (q : ℝ) := sqrt_pos.2 (by
    exact_mod_cast (lt_trans Nat.zero_lt_one hq))
  have f : ‖gaussSum χ⁻¹ Ε‖ = √ (q : ℝ) := by
    have i := ļ d
    nlinarith [à b, Ο (gaussSum χ⁻¹ Ε),
      Τ (q : ℝ)]
  have a := congrArg norm
    (ĵ g ö M N)
  rw [Ã, f] at a
  have h := Ņ M N hq χ⁻¹
  have e :
      √ (q : ℝ) *
          ‖ô ö M N q χ‖ ≤
        √ (q : ℝ) *
          (2 * √ (q : ℝ) * log (2 * (q : ℝ))) := by
    calc
      _ = ‖ù
          (î ö M N q) χ⁻¹‖ := a
      _ ≤ 2 * (q : ℝ) * log (2 * (q : ℝ)) := h
      _ = √ (q : ℝ) *
          (2 * √ (q : ℝ) * log (2 * (q : ℝ))) := by
        let L : ℝ := log (2 * (q : ℝ))
        change 2 * (q : ℝ) * L =
          √ (q : ℝ) * (2 * √ (q : ℝ) * L)
        calc
          2 * (q : ℝ) * L =
              2 * (√ (q : ℝ) * √ (q : ℝ)) * L := by
            rw [é b]
          _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left c).1 e

lemma a0 {q : ℕ} (hq : 1 < q) {χ : D q}
    (a : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n : Z q)‖ ≤ 2 * √q * log (2 * q) := by
  have : NeZero q := ⟨by omega⟩
  have h := bn hq a 0 N
  have b : ô ö 0 N q χ = ∑ n ∈ Icc 1 N, χ (n : Z q) := by
    change ñ (fun _ => (1 : ℂ)) N q χ = _
    simpa using Ě (fun _ => (1 : ℂ)) N q χ
  rwa [b] at h

lemma ar {q : ℕ} (hq : 1 < q) {χ : D q}
    (e : χ.IsPrimitive) {L X : ℕ} (o : L ≤ X) :
    ‖∑ n ∈ Icc 1 L, (log n : ℂ) * χ (n : Z q)‖ ≤
      4 * √q * log (2 * q) * log ((X + 1 : ℕ) : ℝ) := by
  let S (k : ℕ) : ℂ := ∑ n ∈ Icc 1 k, χ (n : Z q)
  let PV : ℝ := 2 * √q * log (2 * q)
  have i : 0 ≤ PV := by
    have : (1 : ℝ) ≤ 2 * q := by exact_mod_cast (show 1 ≤ 2 * q by omega)
    dsimp [PV]; have := Ý this; positivity
  have g : ∀ k : ℕ, ‖S k‖ ≤ PV := fun k => a0 hq e k
  have a : ∀ k : ℕ, ∑ n ∈ Icc 1 k, (log n : ℂ) * χ (n : Z q) =
      (log k : ℂ) * S k - ∑ j ∈ Icc 1 (k - 1), ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j := by
    intro k; induction k with
    | zero => simp [S]
    | succ k ih =>
      rcases k with _ | k
      · simp [S]
      · rw [sum_Icc_succ_top (by omega), ih]
        have f : χ ((k + 1 + 1 : ℕ) : Z q) = S (k + 2) - S (k + 1) := by
          dsimp [S]; rw [sum_Icc_succ_top (by omega)]; ring
        rw [f, show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega,
          sum_Icc_succ_top (by omega), show k + 1 - 1 + 1 = k + 1 by omega]
        push_cast; ring
  have c : ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Icc 1 (k - 1), (log ((j + 1 : ℕ) : ℝ) - log j) = log k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [show k + 1 + 1 - 1 = (k + 1 - 1) + 1 by omega, sum_Icc_succ_top (by omega),
          ih (by omega), show k + 1 - 1 + 1 = k + 1 by omega]; ring
  rcases L with _ | L
  · simp only [show Icc 1 0 = ∅ by decide, sum_empty, norm_zero]
    exact τ (by dsimp [PV] at i; linarith) (ω (X + 1))
  · rw [a (L + 1)]
    have b : log ((L + 1 : ℕ) : ℝ) ≤ log ((X + 1 : ℕ) : ℝ) :=
      Γ (by positivity) (by exact_mod_cast (show L + 1 ≤ X + 1 by omega))
    have p : ‖(log ((L + 1 : ℕ) : ℝ) : ℂ) * S (L + 1)‖ ≤ log ((L + 1 : ℕ) : ℝ) * PV := by
      rw [Ã, É, norm_eq_abs, ψ (ω _)]
      exact κ (g _) (ω _)
    have r : ‖∑ j ∈ Icc 1 L, ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ ≤ log ((L + 1 : ℕ) : ℝ) * PV := by
      calc _ ≤ ∑ j ∈ Icc 1 L, ‖((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ := ς _ _
        _ ≤ ∑ j ∈ Icc 1 L, (log ((j + 1 : ℕ) : ℝ) - log j) * PV := by
          refine Ξ fun j hj => ?_
          have d : 0 ≤ log ((j + 1 : ℕ) : ℝ) - log j := by
            have m : 0 < j := by have := (Ψ.1 hj).1; omega
            have := Γ (show (0 : ℝ) < j by exact_mod_cast m) (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ j)
            linarith
          rw [Ã, É, norm_eq_abs, ψ d]
          exact κ (g j) d
        _ = (∑ j ∈ Icc 1 L, (log ((j + 1 : ℕ) : ℝ) - log j)) * PV := (Å ..).symm
        _ = log ((L + 1 : ℕ) : ℝ) * PV := by
          have h := c (L + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h; rw [h]
    calc _ ≤ ‖(log ((L + 1 : ℕ) : ℝ) : ℂ) * S (L + 1)‖ + ‖∑ j ∈ Icc 1 L, ((log ((j + 1 : ℕ) : ℝ) - log j : ℝ) : ℂ) * S j‖ := norm_sub_le _ _
      _ ≤ 2 * PV * log ((L + 1 : ℕ) : ℝ) := by linarith
      _ ≤ 2 * PV * log ((X + 1 : ℕ) : ℝ) := κ b (by positivity)
      _ = 4 * √q * log (2 * q) * log ((X + 1 : ℕ) : ℝ) := by dsimp [PV]; ring

def ó (u v m : ℕ) : ℝ :=
  ∑ p ∈ β m,
    (if p.1 ≤ u then Λ p.1 else 0) * (if p.2 ≤ v then μ p.2 else 0)

lemma Ħ (u v m : ℕ) :
    |ó u v m| ≤ log m := by
  calc |ó u v m|
      ≤ ∑ p ∈ β m, |(if p.1 ≤ u then Λ p.1 else 0) * (if p.2 ≤ v then μ p.2 else 0)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ β m, Λ p.1 * ζ p.2 := by
        refine Ξ fun p hp => ?_
        have a : |if p.1 ≤ u then Λ p.1 else 0| ≤ Λ p.1 := by
          by_cases h : p.1 ≤ u <;> simp [h, ψ Ζ]
        have b : |if p.2 ≤ v then μ p.2 else 0| ≤ 1 := by
          by_cases h : p.2 ≤ v
          · rw [if_pos h]; rcases Κ p.2 with h0 | a' | b'
            · simp [h0]
            · simp [a']
            · simp [b']
          · simp [h]
        have c : ζ p.2 = 1 := by
          simp [Μ (η hp)]
        rw [abs_mul, c, mul_one]
        exact (σ a b (abs_nonneg _) Ζ).trans (by simp)
    _ = (Λ * ζ) m :=
        (θ (f := Λ) (g := ζ) (n := m)).symm
    _ = log m := by rw [Ù]; rfl

def ć (u v Y q : ℕ) (χ : D q) : ℂ :=
  ∑ m ∈ (Icc 1 Y).filter (fun m => u < m), ∑ n ∈ Icc 1 (Y / m),
    (ó u v m : ℂ) * χ ((m * n : ℕ) : Z q)

def ý (u v X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖ć u v Y q χ‖
def ķ (u v X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u v X q χ
def ħ (X u Q : ℕ) : ℝ :=
  2 * (X : ℝ) + 2 * ((X : ℝ) * Q / √u) + 2 * ((u : ℝ) * √X * Q) + 2 * (√X * (Q : ℝ) ^ 2)

lemma Š (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    ķ u u X Q ≤ 11520 * log X ^ 3 * ħ X u Q := by
  let a (m : ℕ) : ℂ := if u < m then (ó u u m : ℂ) else 0
  have i : ∀ Y q (χ : D q),
      ć u u Y q χ =
        ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * 1 * χ ((m * n : ℕ) : Z q) := by
    intro Y q χ; unfold ć; rw [ç]
    exact Θ rfl fun m _ => by by_cases h : u < m <;> simp [a, h]
  have c : ķ u u X Q = ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      (range (X + 1)).sup' (by simp) (fun Y =>
        ‖∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y / m), a m * 1 * χ ((m * n : ℕ) : Z q)‖) := by
    unfold ķ ý; simp_rw [i]
  rw [c]
  refine ţ a (fun _ => 1) X Q hX hQ (fun k => u < 2 * 2 ^ k ∧ 2 ^ k < u * u)
    (by simp [a]; omega) ?_ (fun _ _ _ => by simp) ?_ (ħ X u Q)
    (by unfold ħ; positivity) ?_
  · intro m _; dsimp [a]; by_cases h : u < m
    · rw [if_pos h, É, norm_eq_abs]; exact Ħ u u m
    · simp [h, ω]
  · intro k _ o m t s n _ _
    by_cases b : u < 2 * 2 ^ k
    · have r : ó u u m = 0 := by
        unfold ó; refine Ç fun p hp => ?_
        by_cases d : p.1 ≤ u ∧ p.2 ≤ u
        · exfalso; have := (γ.1 hp).1; have := Nat.mul_le_mul d.1 d.2; omega
        · by_cases b' : p.1 ≤ u <;> by_cases j' : p.2 ≤ u <;> simp_all
      simp [a, r]
    · simp [a, show ¬ u < m by omega]
  · intro k _ ⟨b, j⟩
    have e : ((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ) ≤ X := by exact_mod_cast (show 2 ^ k * (X / 2 ^ k) ≤ X by simpa [Ð] using Nat.div_mul_le_self X (2 ^ k))
    have f : ((2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast (show 2 ^ k ≤ u ^ 2 by simpa [pow_two] using j.le)
    have g : 4 * ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * ((u : ℝ) * √X * Q) ^ 2 := by
      have b' : ((2 ^ k : ℕ) : ℝ) ^ 2 * ((X / 2 ^ k : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 * X := by
        calc _ = ((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ((X / 2 ^ k : ℕ) : ℝ)) := by ring
          _ ≤ (u : ℝ) ^ 2 * X := σ f e (by positivity) (Ρ _)
      rw [mul_pow, mul_pow, à (by positivity)]
      nlinarith [ν b' (Ρ (Q : ℝ))]
    exact b6 (by positivity) (by exact_mod_cast (show 0 < u by omega)) (by positivity) (by positivity) (by positivity)
      e (by exact_mod_cast b.le) (by positivity) (by positivity) g le_rfl

def ġ (X q : ℕ) (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y => ‖ř Y (fun n => χ (n : Z q))‖

def bc (X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ġ X q χ

def Ĩ (X Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ġ X q χ

lemma aw (Q : ℕ) (g : ∀ q, D q → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ q ∈ Icc 2 Q, ∀ χ ∈ ë q, g q χ ≤ C) :
    ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, g q χ ≤ (Q : ℝ) ^ 2 * C := by
  have a : ∀ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, g q χ ≤ (Q : ℝ) * C := by
    intro q hq
    have b : 0 < q := by have := (Ψ.1 hq).1; omega
    have : NeZero q := ⟨by omega⟩
    have c : (ë q).card ≤ (φ q) := by
      simpa only [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using
        card_le_univ (ë q)
    have d : (0 : ℝ) < (φ q) := by exact_mod_cast Nat.totient_pos.2 b
    calc _ ≤ ((q : ℝ) / (φ q)) * ∑ _chi ∈ ë q, C :=
          κ (Ξ fun χ hchi => hg q hq χ hchi) (by positivity)
      _ = ((q : ℝ) / (φ q)) * ((ë q).card * C) := by simp
      _ ≤ ((q : ℝ) / (φ q)) * ((φ q) * C) := by gcongr
      _ = (q : ℝ) * C := by field_simp
      _ ≤ (Q : ℝ) * C := ν (by exact_mod_cast (Ψ.1 hq).2) hC
  calc _ ≤ ∑ _q ∈ Icc 2 Q, (Q : ℝ) * C := Ξ a
    _ = ((Icc 2 Q).card : ℝ) * ((Q : ℝ) * C) := by simp
    _ ≤ (Q : ℝ) * ((Q : ℝ) * C) := ν (by exact_mod_cast (by simp : (Icc 2 Q).card ≤ Q)) (by positivity)
    _ = (Q : ℝ) ^ 2 * C := by ring

lemma Ŵ (u X Q : ℕ) (hu : 1 ≤ u) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    Ĩ X Q ≤
      (4 * (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) +
      (2 * (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) +
        11520 * log X ^ 3 * ħ X u Q) +
      (11520 * log X ^ 3 * Ġ X u Q) +
      ((u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ)) := by
  let B1 : ℝ := 4 * (u : ℝ) * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)
  let B2 : ℝ := 2 * (u : ℝ) * log u * √Q * log (2 * Q)
  let B4 : ℝ := (u : ℝ) * log ((u + 1 : ℕ) : ℝ)
  have x : 0 ≤ log (2 * (Q : ℝ)) := Ý (by exact_mod_cast (show 1 ≤ 2 * Q by omega))
  have ô : 0 ≤ B1 + B2 + B4 := by
    dsimp [B1, B2, B4]; have := ω (X + 1); have := ω u; have := ω (u + 1); positivity
  have í : ∀ q ∈ Icc 2 Q, ∀ χ ∈ ë q,
      ġ X q χ ≤
        (B1 + B2 + B4) + ý u u X q χ + Ć u u X q χ := by
    intro q hq χ hchi
    have s : 1 < q := by have := (Ψ.1 hq).1; omega
    have r : q ≤ Q := (Ψ.1 hq).2
    have c : χ.IsPrimitive := (Ω.1 hchi).2
    let g (n : ℕ) : ℂ := χ (n : Z q)
    have v : 2 * √q * log (2 * q) ≤ 2 * √Q * log (2 * Q) := by
      have := Υ (show (q : ℝ) ≤ Q by exact_mod_cast r)
      have := Γ (by positivity) (show 2 * (q : ℝ) ≤ 2 * Q by exact_mod_cast Nat.mul_le_mul_left 2 r)
      have := Ý (show (1 : ℝ) ≤ 2 * q by exact_mod_cast (show 1 ≤ 2 * q by omega))
      gcongr
    refine sup'_le _ _ fun Y hY => ?_
    have ð : Y ≤ X := Õ (υ.1 hY)
    let Fc := (Icc 1 Y).filter (fun m => m ≤ u)
    have a : (Fc.card : ℝ) ≤ u := by
      exact_mod_cast ((card_le_card fun m b => Ψ.2 ⟨(Ψ.1 (Ω.1 b).1).1, (Ω.1 b).2⟩).trans (by simp : (Icc 1 u).card ≤ u))
    have z : ř Y g = ľ u Y g - Ł u u Y g + Ĭ u u Y g + Ź u Y g := by
      unfold ř ľ Ł Ĭ Ź Ċ
      simp_rw [← sum_sub_distrib, ← È]
      refine Θ rfl fun n _ => ?_
      have h : Λ n = ģ u n - Ĥ u u n + ĥ u u n + Đ u n := by
        simpa [sub_eq_add_neg] using congrFun (congrArg DFunLike.coe (ap u u)) n
      rw [h]; push_cast; ring
    have ú : ‖ľ u Y g‖ ≤ B1 := by
      have i : ľ u Y g = ∑ m ∈ Fc, (μ m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n := by
        unfold ľ Ċ; simp_rw [b3, Ê, Ë, Å]
        have d : ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, ((if p.1 ≤ u then μ p.1 else 0 : ℝ) : ℂ) * (log p.2 : ℂ) * g k =
            ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, ((if p.1 ≤ u then μ p.1 else 0 : ℝ) : ℂ) * (log p.2 : ℂ) * g (p.1 * p.2) :=
          Θ rfl fun k _ => Θ rfl fun p hp => by rw [(γ.1 hp).1]
        rw [d, č (fun m n => ((if m ≤ u then μ m else 0 : ℝ) : ℂ) * (log n : ℂ) * g (m * n)) Y,
          ç]
        refine Θ rfl fun m _ => ?_
        by_cases b : m ≤ u
        · simp only [b, ↓reduceIte, Ä]; refine Θ rfl fun n _ => ?_; dsimp only [g]; rw [Ó, map_mul]; ring
        · simp [b]
      rw [i]
      calc _ ≤ ∑ m ∈ Fc, ‖(μ m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n‖ := ς _ _
        _ ≤ ∑ _m ∈ Fc, (4 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) := Ξ fun m _ => by
          rw [Ã, Ã]
          have ì : ‖(μ m : ℂ)‖ ≤ 1 := by rcases Κ m with h0 | h0 | h0 <;> simp [h0]
          have o : ‖∑ n ∈ Icc 1 (Y / m), (log n : ℂ) * g n‖ ≤ 4 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) := by
            have := ar s c ((Nat.div_le_self Y m).trans ð)
            have := ω (X + 1)
            calc _ ≤ 2 * (2 * √q * log (2 * q)) * log ((X + 1 : ℕ) : ℝ) := by dsimp only [g]; linarith
              _ ≤ 2 * (2 * √Q * log (2 * Q)) * log ((X + 1 : ℕ) : ℝ) := by gcongr
              _ = _ := by ring
          have ñ : ‖(μ m : ℂ)‖ * ‖g m‖ ≤ 1 :=
            (σ ì (Ν χ _) (Ο _) zero_le_one).trans (by norm_num)
          exact (σ ñ o (Ο _) zero_le_one).trans (by linarith)
        _ ≤ B1 := by
          simp only [sum_const, ê]
          exact (ν a (by have := ω (X + 1); positivity)).trans_eq (by dsimp [B1]; ring)
    have ù : ‖Ł u u Y g‖ ≤ B2 + ý u u X q χ := by
      have i : Ł u u Y g = (∑ m ∈ Fc, (ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n) + ć u u Y q χ := by
        unfold Ł Ċ; simp_rw [b4, Ê, Ë, Å]
        have d : ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal,
            ((∑ f ∈ p.1.divisorsAntidiagonal, (if f.1 ≤ u then Λ f.1 else 0) * (if f.2 ≤ u then μ f.2 else 0) : ℝ) : ℂ) *
              (ζ p.2 : ℂ) * g k =
            ∑ k ∈ Icc 1 Y, ∑ p ∈ k.divisorsAntidiagonal, (ó u u p.1 : ℂ) * g (p.1 * p.2) :=
          Θ rfl fun k _ => Θ rfl fun p hp => by
            have õ : ζ p.2 = 1 := by simp [Μ (η hp)]
            rw [(γ.1 hp).1, õ]; simp [ó]
        rw [d, č (fun m n => (ó u u m : ℂ) * g (m * n)) Y,
          ← sum_filter_add_sum_filter_not (Icc 1 Y) (fun m => m ≤ u)]
        congr 1
        · refine Θ rfl fun m _ => ?_; rw [Ä]; refine Θ rfl fun n _ => ?_; dsimp [g]; rw [Ó, map_mul]; ring
        · unfold ć; congr 1; ext m; simp only [Ω, not_le]
      rw [i]
      have î : ‖∑ m ∈ Fc, (ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n‖ ≤ B2 := by
        calc _ ≤ ∑ m ∈ Fc, ‖(ó u u m : ℂ) * g m * ∑ n ∈ Icc 1 (Y / m), g n‖ := ς _ _
          _ ≤ ∑ _m ∈ Fc, (log u * (2 * √Q * log (2 * Q))) := Ξ fun m b => by
            rw [Ã, Ã]
            have ö : ‖(ó u u m : ℂ)‖ ≤ log u := by
              rw [É, norm_eq_abs]
              exact (Ħ u u m).trans (Γ (by exact_mod_cast (Ψ.1 (Ω.1 b).1).1) (by exact_mod_cast (Ω.1 b).2))
            have w : ‖∑ n ∈ Icc 1 (Y / m), g n‖ ≤ 2 * √Q * log (2 * Q) := (a0 s c (Y / m)).trans v
            exact (σ (σ ö (Ν χ _) (Ο _) (ω u)) w (Ο _) (by have := ω u; positivity)).trans_eq (by ring)
          _ ≤ B2 := by
            simp only [sum_const, ê]
            exact (ν a (by have := ω u; positivity)).trans_eq (by dsimp [B2]; ring)
      exact (ä _ _).trans (add_le_add î (ã (f := fun y => ‖ć u u y q χ‖) hY))
    have ø : ‖Ĭ u u Y g‖ ≤ Ć u u X q χ :=
      ã (f := fun y => ‖Ĭ u u y g‖) hY
    have ü : ‖Ź u Y g‖ ≤ B4 := by
      unfold Ź Ċ
      calc _ ≤ ∑ n ∈ Icc 1 Y, ‖(Đ u n : ℂ) * g n‖ := ς _ _
        _ = ∑ n ∈ Fc, ‖(Λ n : ℂ) * g n‖ := by
          rw [ç]; refine Θ rfl fun n _ => ?_
          change ‖((if n ≤ u then Λ n else 0 : ℝ) : ℂ) * _‖ = _; by_cases h : n ≤ u <;> simp [h]
        _ ≤ ∑ _n ∈ Fc, log ((u + 1 : ℕ) : ℝ) := Ξ fun n hn => by
          rw [Ã, É, norm_eq_abs, ψ Ζ]
          have d : Λ n ≤ log ((u + 1 : ℕ) : ℝ) :=
            Η.trans (Γ (by exact_mod_cast (Ψ.1 (Ω.1 hn).1).1) (by exact_mod_cast Nat.le_succ_of_le (Ω.1 hn).2))
          exact (σ d (Ν χ _) (Ο _) (ω _)).trans (by simp)
        _ ≤ B4 := by simp only [sum_const, ê]; exact ν a (ω _)
    rw [z]
    have := ä (ľ u Y g - Ł u u Y g + Ĭ u u Y g) (Ź u Y g)
    have := ä (ľ u Y g - Ł u u Y g) (Ĭ u u Y g)
    have := norm_sub_le (ľ u Y g) (Ł u u Y g)
    linarith
  have ò := aw Q (fun _ _ => B1 + B2 + B4) (B1 + B2 + B4) ô (fun _ _ _ _ => le_refl _)
  have e : Icc 2 Q ⊆ Icc 1 Q := fun q hq => Ψ.2 ⟨by have := (Ψ.1 hq).1; omega, (Ψ.1 hq).2⟩
  have t : ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u u X q χ ≤ ķ u u X Q :=
    Φ e fun q _ _ => τ (by positivity) (Æ fun χ _ =>
      (Ο _).trans (ã (f := fun y => ‖ć u u y q χ‖) (υ.2 (Nat.succ_pos X))))
  have j : ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u u X q χ ≤ ń u u X Q :=
    Φ e fun q _ _ => τ (by positivity) (Æ fun χ _ =>
      (Ο _).trans (ã (f := fun y => ‖Ĭ u u y (fun n => χ (n : Z q))‖) (υ.2 (Nat.succ_pos X))))
  have ï : Ĩ X Q ≤
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ _chi ∈ ë q, (B1 + B2 + B4)) +
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ý u u X q χ) +
      (∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, Ć u u X q χ) := by
    unfold Ĩ
    calc _ ≤ ∑ q ∈ Icc 2 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
            ((B1 + B2 + B4) + ý u u X q χ + Ć u u X q χ) :=
          Ξ fun q hq => κ (Ξ fun χ hchi => í q hq χ hchi) (by positivity)
      _ = _ := by simp only [È, mul_add]
  have þ := t.trans (Š u X Q hu hX hQ)
  have û := j.trans (Ť u X Q hu hX hQ)
  have ÿ : (Q : ℝ) ^ 2 * (B1 + B2 + B4) =
      4 * (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) +
      2 * (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) +
      (u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ) := by dsimp [B1, B2, B4]; ring
  linarith

set_option maxHeartbeats 800000 in
lemma Ū (X Q : ℕ) (hX : 2 ≤ X) (hQ : 1 ≤ Q) :
    Ĩ X Q ≤
      (400000 * log ((X : ℝ) * Q) ^ 3) *
        ((X : ℝ) + (X : ℝ) ^ (5 / 6 : ℝ) * Q + (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2) := by
  let L : ℝ := log ((X : ℝ) * Q)
  let S : ℝ := (X : ℝ) + (X : ℝ) ^ (5 / 6 : ℝ) * Q + (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2
  have Ā : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have o : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have a : (0 : ℝ) < X := by linarith
  have j : (0 : ℝ) < Q := by linarith
  have i : 0 ≤ S := by dsimp [S]; positivity
  have ö : (1 / 2 : ℝ) ≤ L := by
    have ú : (1 / 2 : ℝ) ≤ log 2 := by have := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num); norm_num at this; linarith
    exact ú.trans (Γ (by norm_num) (by nlinarith))
  have m : 0 ≤ L := by linarith
  have k : log X ≤ L := Γ a (by nlinarith)
  have p : log (2 * Q) ≤ L := Γ (by positivity) (by nlinarith)
  have e : log ((X + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have ù : log 2 ≤ L := Γ (by norm_num) (by nlinarith)
    calc log ((X + 1 : ℕ) : ℝ) ≤ log (2 * X) := Γ (by positivity) (by push_cast; linarith)
      _ = log 2 + log X := Þ (by norm_num) a.ne'
      _ ≤ 2 * L := by linarith
  have d : √X = (X : ℝ) ^ (1 / 2 : ℝ) := ß X
  have t : (X : ℝ) ≤ S := by dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (5 / 6 : ℝ) * Q by positivity, show 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2 by positivity]
  have b : √X * (Q : ℝ) ^ 2 ≤ S := by rw [d]; dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (5 / 6 : ℝ) * Q by positivity]
  have c : (X : ℝ) ^ (5 / 6 : ℝ) * Q ≤ S := by dsimp [S]; linarith [show 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ 2 by positivity]
  have ì : L ^ 2 ≤ 2 * L ^ 3 := by nlinarith [Ρ L]
  by_cases ă : X ≤ Q ^ 2
  · have ę : (X : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast ă
    have s := ğ X 1 X Q (fun _ => 1) (fun n => (Λ n : ℂ)) hX hQ
    rw [û, û] at s
    have ø : ą (fun _ => (1 : ℂ)) 1 = 1 := by simp [ą]
    have ó : ą (fun n => (Λ n : ℂ)) X ≤ X * log X ^ 2 := by
      calc ∑ n ∈ Icc 1 X, ‖(Λ n : ℂ)‖ ^ 2 ≤ ∑ _n ∈ Icc 1 X, log X ^ 2 := Ξ fun n hn => by
            have ú : ‖(Λ n : ℂ)‖ ≤ log X := by
              rw [É, norm_eq_abs, ψ Ζ]
              exact Η.trans (Γ (by exact_mod_cast (Ψ.1 hn).1) (by exact_mod_cast (Ψ.1 hn).2))
            nlinarith [Ο (Λ n : ℂ)]
        _ = _ := by simp
    have Č : ∑ q' ∈ Icc 1 Q, ((q' : ℝ) / q'.totient) * ∑ χ ∈ ë q',
        Ė (fun _ => 1) (fun n => (Λ n : ℂ)) 1 X X χ = bc X Q :=
      Θ rfl fun q' _ => congrArg _ (Θ rfl fun χ _ =>
        sup'_congr (H := by simp) rfl fun Y hY => congrArg norm (by
          have Ě := Õ (υ.1 hY)
          simp only [ð, ř, one_mul, Icc_self, sum_singleton]
          rw [← ç]; congr 1; ext n; simp only [Ω, Ψ]; omega))
    rw [Č, ø, Nat.cast_one, mul_one] at s
    have ú : √(36 * (1 + (Q : ℝ) ^ 2)) ≤ 9 * Q := sqrt_le_iff.2 ⟨by positivity, by nlinarith [Ρ ((Q : ℝ) - 1)]⟩
    have ù : √(36 * ((X : ℝ) + (Q : ℝ) ^ 2) * ą (fun n => (Λ n : ℂ)) X) ≤ 9 * Q * √X * log X := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc _ ≤ 36 * (2 * (Q : ℝ) ^ 2) * ((X : ℝ) * log X ^ 2) := σ (by linarith) ó (by unfold ą; positivity) (by positivity)
        _ ≤ 81 * (Q : ℝ) ^ 2 * X * log X ^ 2 := by nlinarith [τ (Ρ (Q : ℝ)) (τ a.le (Ρ (log X)))]
        _ = _ := by rw [mul_pow, mul_pow, mul_pow, à a.le]; ring
    have Ĉ : 16 + 4 * log ((X : ℝ) + 1) ≤ 40 * L := by have : log ((X : ℝ) + 1) ≤ 2 * L := (by simpa [Nat.cast_add, Nat.cast_one] using e); linarith
    have ü : √(36 * (1 + (Q : ℝ) ^ 2)) * √(36 * ((X : ℝ) + (Q : ℝ) ^ 2) * ą (fun n => (Λ n : ℂ)) X) ≤ 81 * S * L := by
      calc _ ≤ (9 * Q) * (9 * Q * √X * log X) := σ ú ù (Τ _) (by positivity)
        _ = 81 * (√X * (Q : ℝ) ^ 2) * log X := by ring
        _ ≤ _ := by nlinarith [σ b k (ω X) i]
    have ď : Ĩ X Q ≤ bc X Q :=
      Φ (fun q hq => Ψ.2 ⟨by have := (Ψ.1 hq).1; omega, (Ψ.1 hq).2⟩)
        (fun q _ _ => τ (by positivity) (Æ fun χ _ =>
          (Ο _).trans (ã (f := fun y => ‖ř y (fun n => χ (n : Z q))‖) (υ.2 (Nat.succ_pos X)))))
    calc Ĩ X Q ≤ (40 * L) * (81 * S * L) := ď.trans (s.trans (σ Ĉ ü (by positivity) (by positivity)))
      _ = 3240 * S * L ^ 2 := by ring
      _ ≤ 3240 * S * (2 * L ^ 3) := κ ì (by positivity)
      _ ≤ _ := by nlinarith [τ i (å m 3)]
  have g : ∀ r : ℝ, 1 ≤ r → r ≤ X →
      r * (Q : ℝ) ^ 2 * √Q ≤ S → (X : ℝ) * Q / √r ≤ 2 * S → r * √X * Q ≤ S →
      Ĩ X Q ≤ (400000 * L ^ 3) * S := by
    intro r ô Ċ ċ Ď ĉ
    let u : ℕ := Nat.ceil r
    have ā : 0 < r := by linarith only [ô]
    have w : r ≤ u := Nat.le_ceil r
    have ï : (u : ℝ) ≤ 2 * r := by have := Nat.ceil_lt_add_one ā.le; linarith only [this, ô]
    have Ē : 1 ≤ u := Ô.2 fun h => by have : (u : ℝ) = 0 := (by simp [h]); linarith only [this, ô, w]
    have ÿ : u ≤ X := Nat.ceil_le.2 Ċ
    have Ă : (u : ℝ) * (Q : ℝ) ^ 2 * √Q ≤ 2 * S :=
      (ν (ν ï (Ρ _)) (Τ _)).trans (by linarith only [ċ])
    have č : (X : ℝ) * Q / √u ≤ 2 * S :=
      (div_le_div_of_nonneg_left (by positivity) (sqrt_pos.2 ā) (Υ w)).trans Ď
    have Ę : (u : ℝ) * √X * Q ≤ 2 * S :=
      (ν (ν ï (Τ _)) j.le).trans (by linarith only [ĉ])
    have ñ := Ŵ u X Q Ē hX hQ
    dsimp [ħ, Ġ] at ñ
    have ý : log u ≤ L := (Γ (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast ÿ)).trans k
    have z : log ((u + 1 : ℕ) : ℝ) ≤ 2 * L := (Γ (by positivity) (by exact_mod_cast Nat.add_le_add_right ÿ 1)).trans e
    have õ : (u : ℝ) * (Q : ℝ) ^ 2 ≤ 2 * S :=
      le_trans (by simpa using κ (by simpa using Υ o : (1 : ℝ) ≤ √Q) (by positivity : (0 : ℝ) ≤ (u : ℝ) * (Q : ℝ) ^ 2)) Ă
    have v : S * L ^ 2 ≤ 2 * (S * L ^ 3) := by have := κ ì i; linarith only [this]
    have þ : S * L ≤ 4 * (S * L ^ 3) := by have := κ (show L ≤ 4 * L ^ 3 by nlinarith only [ö, Ρ L]) i; linarith only [this]
    have ù : (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) ≤ 8 * (S * L ^ 3) := by
      have ć : log (2 * Q) * log ((X + 1 : ℕ) : ℝ) ≤ 2 * L ^ 2 := by
        have := σ p e (ω (X + 1)) m; linarith only [this, show L * (2 * L) = 2 * L ^ 2 by ring]
      have î := σ Ă ć (τ (Ý (by linarith only [o])) (ω (X + 1))) (by positivity)
      linarith only [î, show (u : ℝ) * (Q : ℝ) ^ 2 * √Q * log (2 * Q) * log ((X + 1 : ℕ) : ℝ) = ((u : ℝ) * (Q : ℝ) ^ 2 * √Q) * (log (2 * Q) * log ((X + 1 : ℕ) : ℝ)) by ring, v]
    have ē : (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) ≤ 4 * (S * L ^ 3) := by
      have ć : log u * log (2 * Q) ≤ L ^ 2 := by simpa [sq] using σ ý p (Ý (by linarith only [o])) m
      have î := σ Ă ć (τ (ω u) (Ý (by linarith only [o]))) (by positivity)
      linarith only [î, show (u : ℝ) * log u * (Q : ℝ) ^ 2 * √Q * log (2 * Q) = (u : ℝ) * (Q : ℝ) ^ 2 * √Q * (log u * log (2 * Q)) by ring, v]
    have Đ : log X ^ 3 ≤ L ^ 3 := Α (ω X) k 3
    have ė : (u : ℝ) * (Q : ℝ) ^ 2 * log ((u + 1 : ℕ) : ℝ) ≤ 16 * (S * L ^ 3) := by
      have î := σ õ z (ω (u + 1)) (by positivity); linarith only [î, þ]
    have ø := σ Đ (show 2 * (X : ℝ) + 2 * ((X : ℝ) * Q / √u) + 2 * ((u : ℝ) * √X * Q) + 2 * (√X * (Q : ℝ) ^ 2) ≤ 12 * S by linarith only [t, č, Ę, b]) (by positivity) (å m 3)
    have ó := σ Đ (show 2 * (X : ℝ) + 4 * ((X : ℝ) * Q / √u) + 2 * (√X * (Q : ℝ) ^ 2) ≤ 12 * S by linarith only [t, č, b]) (by positivity) (å m 3)
    linarith only [ñ, ù, ē, ė, ø, ó, show 0 ≤ S * L ^ 3 by positivity]
  have ò : (Q : ℝ) ^ 2 ≤ X := by exact_mod_cast (show Q ^ 2 ≤ X by omega)
  by_cases Ą : Q ^ 3 ≤ X
  · have Ć : (Q : ℝ) ^ 3 ≤ X := by exact_mod_cast Ą
    let r : ℝ := (X : ℝ) ^ (1 / 3 : ℝ)
    have đ : (Q : ℝ) ≤ r := by
      have : (Q : ℝ) ^ (3 : ℝ) ≤ X := by simpa [rpow_natCast] using Ć
      calc (Q : ℝ) = ((Q : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← á j.le]; norm_num
        _ ≤ r := rpow_le_rpow (by positivity) this (by norm_num)
    refine g r (one_le_rpow (by linarith only [Ā]) (by norm_num))
      ((rpow_le_rpow_of_exponent_le (by linarith only [Ā]) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (rpow_one X)) ?_ ?_ ?_
    · calc r * (Q : ℝ) ^ 2 * √Q ≤ r * (Q : ℝ) ^ 2 * √r := κ (Υ đ) (by positivity)
        _ = (r * √r) * (Q : ℝ) ^ 2 := by ring
        _ = √X * (Q : ℝ) ^ 2 := by rw [d, ß]; dsimp [r]; rw [← á a.le, ← rpow_add a]; norm_num
        _ ≤ S := b
    · calc (X : ℝ) * Q / √r = ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 / 6 : ℝ)) * Q := by
            rw [ß]; dsimp [r]; rw [← á a.le, rpow_one]; norm_num; ring
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [← rpow_sub a]; norm_num
        _ ≤ 2 * S := by linarith only [c, i]
    · calc r * √X * Q = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [d]; dsimp [r]; rw [← rpow_add a]; norm_num
        _ ≤ S := c
  · have í : (X : ℝ) ≤ (Q : ℝ) ^ (3 : ℝ) := by simpa [rpow_natCast] using (show (X : ℝ) ≤ (Q : ℝ) ^ 3 by exact_mod_cast (show X ≤ Q ^ 3 by omega))
    have ĕ : (X : ℝ) ^ (1 / 6 : ℝ) ≤ √Q := by
      rw [ß]; exact (rpow_le_rpow a.le í (by norm_num)).trans_eq (by rw [← á j.le]; norm_num)
    have Ĕ : (X : ℝ) ^ (2 / 3 : ℝ) ≤ (Q : ℝ) ^ 2 :=
      (rpow_le_rpow a.le í (by norm_num)).trans_eq (by rw [← á j.le]; norm_num)
    refine g ((X : ℝ) / (Q : ℝ) ^ 2) ((one_le_div (by positivity)).2 ò) (div_le_self a.le (by nlinarith only [o])) ?_ ?_ ?_
    · calc (X : ℝ) / (Q : ℝ) ^ 2 * (Q : ℝ) ^ 2 * √Q = (X : ℝ) * √Q := by field_simp
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * (X : ℝ) ^ (1 / 6 : ℝ) * √Q := by rw [← rpow_add a]; norm_num
        _ ≤ (X : ℝ) ^ (5 / 6 : ℝ) * √Q * √Q := by gcongr
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by rw [mul_assoc, é j.le]
        _ ≤ S := c
    · calc (X : ℝ) * Q / √((X : ℝ) / (Q : ℝ) ^ 2) = (X : ℝ) * Q / (√X / Q) := by rw [sqrt_div a.le, sqrt_sq j.le]
        _ = √X * (Q : ℝ) ^ 2 := by have : √X ≠ 0 := (sqrt_pos.2 a).ne'; field_simp; rw [à a.le]
        _ ≤ 2 * S := by linarith only [b, i]
    · calc (X : ℝ) / (Q : ℝ) ^ 2 * √X * Q = (X : ℝ) ^ (5 / 6 : ℝ) * (X : ℝ) ^ (2 / 3 : ℝ) / Q := by
            rw [d, ← rpow_add a, show (5 / 6 + 2 / 3 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one a.ne']; field_simp
        _ ≤ (X : ℝ) ^ (5 / 6 : ℝ) * (Q : ℝ) ^ 2 / Q := by gcongr
        _ = (X : ℝ) ^ (5 / 6 : ℝ) * Q := by field_simp
        _ ≤ S := c
end
end V

open scoped Classical in
theorem OMA_LS8_H2.sol :
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x+1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0:ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Finset.Icc 1 k, (d:ℝ) * P x d ≤ (C * Real.log ((x:ℝ)*k)^3) *
      (x + (x:ℝ)^(5/6:ℝ)*k + (x:ℝ)^(1/2:ℝ)*(k:ℝ)^2) := by
  refine ⟨400000, by norm_num, fun x k hx hk => ?_⟩
  refine le_trans ?_ (V.Ū x k hx hk)
  dsimp only
  have h1 : ∀ χ : DirichletCharacter ℂ 1, χ = 1 := fun χ => by ext a; simp [Subsingleton.elim a 1]
  rw [← Finset.insert_Icc_succ_left_eq_Icc hk, Finset.sum_insert (by simp)]
  unfold V.Ĩ
  change _ + ∑ d ∈ Finset.Icc 2 k, _ ≤ _
  refine (add_le_add ?_ (Finset.sum_le_sum fun d _ => ?_)).trans (by rw [zero_add])
  · exact le_of_eq (mul_eq_zero_of_right _ (div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun χ hχ => absurd (h1 χ) (by simp only [Finset.mem_erase] at hχ; exact hχ.1)))))
  · rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun χ hχ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_of_mem_erase hχ)).2⟩)
      fun χ _ _ => (norm_nonneg _).trans (Finset.le_sup' (f := fun y => ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖) (Finset.mem_range.2 (Nat.succ_pos x)))) (by positivity)

theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_case2Proof : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA_LS8_H2.sol


theorem ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_case2Proof : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1.H2 :=
  OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.main Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_case1Proof Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_case2Proof



/- Adapted from Bombieri–Vinogradov in Lean, by Jonas Whidden (@kimihiro64),
commit 7a1748306e026825ed6a5555516cc2f28989b2ac, used under Apache-2.0.
The character lifting bound and the maximal endpoint estimate come from the
CharacterReduction and CenteredPsiMax modules. -/
section
noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.LargeSieve


def primitiveCharacters (q : Nat) : Finset (DirichletCharacter Complex q) := by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive


end BombieriVinogradov.LargeSieve
end

section
noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.VaughanMeanValue

open BombieriVinogradov.LargeSieve


def psiCharacterSum (y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 y,
    (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)


def maximalPsiNorm (x : Real) {q : Nat}
    (chi : DirichletCharacter Complex q) : Real :=
  (range (⌊x⌋₊ + 1)).sup' (by simp) fun y => ‖psiCharacterSum y q chi‖


end BombieriVinogradov.VaughanMeanValue
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def nonprincipalPrimitiveMaximalSum (X : Real) (q : Nat) : Real :=
  Finset.sum ((LargeSieve.primitiveCharacters q).erase 1)
    (fun chi => VaughanMeanValue.maximalPsiNorm X chi)


noncomputable def primitiveConductorMean (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q)
    (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real))

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def psiGlobal (x : Nat) : Real :=
  Finset.sum (Finset.Icc 1 x) ArithmeticFunction.vonMangoldt


noncomputable def psiProgression (x N : Nat) (a : ZMod N) : Real :=
  Finset.sum (Finset.Icc 1 x)
    (fun n => if a = (n : ZMod N) then ArithmeticFunction.vonMangoldt n else 0)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def maximalWeightedDiscrepancy (X : Real) (q : Nat) : Real :=
  iSup (fun a : Units (ZMod q) => iSup (fun y : Fin (Nat.floor X + 1) =>
    abs (psiProgression y.val q (a : ZMod q) - psiGlobal y.val / (q.totient : Real))))


noncomputable def averageWeightedDiscrepancy (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_le_maximalPsiNorm {X : Real} {y q : Nat}
    (chi : _root_.DirichletCharacter Complex q) (hy : y <= Nat.floor X) :
    norm (psiCharacterSum y q chi) <= maximalPsiNorm X chi := by
  unfold maximalPsiNorm
  exact Finset.le_sup' (fun n => norm (psiCharacterSum n q chi))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hy))

theorem maximalPsiNorm_nonneg (X : Real) {q : Nat}
    (chi : _root_.DirichletCharacter Complex q) : 0 <= maximalPsiNorm X chi :=
  (norm_nonneg (psiCharacterSum 0 q chi)).trans
    (norm_psiCharacterSum_le_maximalPsiNorm chi (Nat.zero_le _))

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem nonprincipalPrimitiveMaximalSum_nonneg (X : Real) (q : Nat) :
    0 <= nonprincipalPrimitiveMaximalSum X q := by
  unfold nonprincipalPrimitiveMaximalSum
  exact Finset.sum_nonneg (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi)


end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov

theorem divisorSigma_pair_inj (Q : Nat) :
    Set.InjOn (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (Finset.sigma (Finset.Icc 1 Q) Nat.divisors : Set (Sigma (fun _ : Nat => Nat))) := by
  intro p hp q hq h
  have hDivisor : p.2 = q.2 := congrArg Prod.fst h
  have hQuotient : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd h
  have hpDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
  have hqDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hq).2
  have hLevel : p.1 = q.1 := by
    calc
      p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hpDvd).symm
      _ = q.2 * (q.1 / q.2) := by rw [hQuotient, hDivisor]
      _ = q.1 := Nat.mul_div_cancel' hqDvd
  exact Sigma.ext hLevel (heq_of_eq hDivisor)

theorem divisorSigma_pair_mem_product {Q : Nat} (p : Sigma (fun _ : Nat => Nat))
    (hp : (Finset.sigma (Finset.Icc 1 Q) Nat.divisors :
      Set (Sigma (fun _ : Nat => Nat))) p) :
    ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)) := by
  have hData := Finset.mem_sigma.mp hp
  have hRange := Finset.mem_Icc.mp hData.1
  have hLevelPos := Nat.lt_of_lt_of_le Nat.zero_lt_one hRange.1
  have hDvd := Nat.dvd_of_mem_divisors hData.2
  have hDivisorPos := Nat.pos_of_mem_divisors hData.2
  have hDivisorLe := Nat.le_of_dvd hLevelPos hDvd
  exact Finset.mem_product.mpr (And.intro
    (Finset.mem_Icc.mpr (And.intro (Nat.succ_le_iff.mpr hDivisorPos)
      (hDivisorLe.trans hRange.2)))
    (Finset.mem_Icc.mpr (And.intro
      (Nat.succ_le_iff.mpr (Nat.div_pos hDivisorLe hDivisorPos))
      ((Nat.div_le_self p.1 p.2).trans hRange.2))))

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_divisors_le_sum_product (Q : Nat) (h g : Nat -> Nat -> Real)
    (hBound : forall n d : Nat, (Finset.Icc 1 Q : Set Nat) n ->
      (n.divisors : Set Nat) d -> h n d <= g d (n / d))
    (hNonneg : forall a b : Nat, (Finset.Icc 1 Q : Set Nat) a ->
      (Finset.Icc 1 Q : Set Nat) b -> 0 <= g a b) :
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) <=
      Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2) :=
      (Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
        (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2)).symm
    _ <= Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
        (fun p : Sigma (fun _ : Nat => Nat) => g p.2 (p.1 / p.2)) :=
      Finset.sum_le_sum (fun p hp =>
        hBound p.1 p.2 (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2)
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => g z.1 z.2) :=
      (Finset.sum_image (f := fun z : Prod Nat Nat => g z.1 z.2) (divisorSigma_pair_inj Q)).symm
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => g z.1 z.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr (fun p hp => divisorSigma_pair_mem_product p hp))
        (fun z hz _ => hNonneg z.1 z.2 (Finset.mem_product.mp hz).1
          (Finset.mem_product.mp hz).2)
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q) (fun z : Prod Nat Nat => g z.1 z.2)

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_nat_eq_divisor_reciprocal_product {n d : Nat} (hd : Dvd.dvd d n) :
    1 / (n : Real) = 1 / (d : Real) * (1 / ((n / d : Nat) : Real)) := by
  rw [one_div_mul_one_div, <- Nat.cast_mul, Nat.mul_div_cancel' hd]

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_divisor_card_div_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  have hExpand :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := by
    rw [Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
      (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real))]
    apply Finset.sum_congr rfl
    intro n _hn
    change (n.divisors.card : Real) / (n : Real) =
      Finset.sum n.divisors (fun _ => 1 / (n : Real))
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hSubset : forall z : Prod Nat Nat,
      ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)) :
          Set (Prod Nat Nat)) z ->
      ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat)) z := by
    intro z hz
    have hData := Finset.mem_image.mp hz
    rw [<- hData.choose_spec.2]
    exact divisorSigma_pair_mem_product hData.choose hData.choose_spec.1
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := hExpand
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
          (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) := by
      rw [Finset.sum_image (divisorSigma_pair_inj Q)]
      apply Finset.sum_congr rfl
      intro p hp
      exact one_div_nat_eq_divisor_reciprocal_product
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ =>
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg z.1))
          (one_div_nonneg.mpr (Nat.cast_nonneg z.2)))
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q)
        (fun b => 1 / (a : Real) * (1 / (b : Real)))) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q)
        (fun z : Prod Nat Nat => 1 / (z.1 : Real) * (1 / (z.2 : Real)))
    _ = (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
      rw [<- Finset.sum_mul_sum]
      ring

end BombieriVinogradov
end


section
namespace BombieriVinogradov

theorem le_totient_mul_card_divisors {n : Nat} (hn : 0 < n) :
    n <= n.totient * n.divisors.card := by
  calc
    n = Finset.sum n.divisors Nat.totient := (Nat.sum_totient n).symm
    _ <= Finset.sum n.divisors (fun _ => n.totient) :=
      Finset.sum_le_sum (fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = n.totient * n.divisors.card := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_totient_le_divisor_card_div {n : Nat} (hn : 0 < n) :
    1 / (n.totient : Real) <= (n.divisors.card : Real) / (n : Real) := by
  have hnReal : (0 : Real) < (n : Real) := Nat.cast_pos.mpr hn
  have hPhi : (0 : Real) < (n.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hCast : (n : Real) <= ((n.totient * n.divisors.card : Nat) : Real) :=
    Nat.cast_le.mpr (le_totient_mul_card_divisors hn)
  rw [Nat.cast_mul] at hCast
  have hFirst := div_le_div_of_nonneg_right hCast hPhi.le
  have hCancel :
      ((n.totient : Real) * (n.divisors.card : Real)) / (n.totient : Real) =
        (n.divisors.card : Real) := by field_simp
  rw [hCancel] at hFirst
  have hSecond := div_le_div_of_nonneg_right hFirst hnReal.le
  have hNormalize :
      (n : Real) / (n.totient : Real) / (n : Real) = 1 / (n.totient : Real) := by field_simp
  rw [hNormalize] at hSecond
  exact hSecond

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem sum_one_div_totient_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) :=
      Finset.sum_le_sum (fun n hn => one_div_totient_le_divisor_card_div
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1))
    _ <= (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_divisor_card_div_le_sum_one_div_sq Q

theorem sum_one_div_totient_le_one_add_log_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (1 + Real.log (Q : Real)) ^ 2 := by
  have hUpper := RealAnalysis.sum_one_div_Icc_le_one_add_log Q
  have hNonneg : 0 <= Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) :=
    Finset.sum_nonneg (fun n _ => one_div_nonneg.mpr (Nat.cast_nonneg n))
  have hSquare :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) :=
    (mul_le_mul_of_nonneg_right hUpper hNonneg).trans
      (mul_le_mul_of_nonneg_left hUpper (hNonneg.trans hUpper))
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_one_div_totient_le_sum_one_div_sq Q
    _ = Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) := by ring
    _ <= (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) := hSquare
    _ = (1 + Real.log (Q : Real)) ^ 2 := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem one_div_totient_mul_le_product {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    1 / ((a * b).totient : Real) <=
      1 / (a.totient : Real) * (1 / (b.totient : Real)) := by
  have hPositive : (0 : Real) < (a.totient : Real) * (b.totient : Real) :=
    mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr ha))
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr hb))
  have hCast : ((a.totient * b.totient : Nat) : Real) <= ((a * b).totient : Real) :=
    Nat.cast_le.mpr (Nat.totient_super_multiplicative a b)
  rw [Nat.cast_mul] at hCast
  calc
    1 / ((a * b).totient : Real) <= 1 / ((a.totient : Real) * (b.totient : Real)) :=
      one_div_le_one_div_of_le hPositive hCast
    _ = 1 / (a.totient : Real) * (1 / (b.totient : Real)) :=
      (one_div_mul_one_div (a := (a.totient : Real)) (b := (b.totient : Real))).symm

theorem div_totient_le_divisor_quotient_weight {n d : Nat}
    (hn : 0 < n) (hd : Dvd.dvd d n) (hdPos : 0 < d) (w : Real) (hw : 0 <= w) :
    w / (n.totient : Real) <=
      w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by
  have hQuotientPos := Nat.div_pos (Nat.le_of_dvd hn hd) hdPos
  have hWeight := one_div_totient_mul_le_product hdPos hQuotientPos
  rw [Nat.mul_div_cancel' hd] at hWeight
  calc
    w / (n.totient : Real) = w * (1 / (n.totient : Real)) := by ring
    _ <= w * (1 / (d.totient : Real) * (1 / ((n / d).totient : Real))) :=
      mul_le_mul_of_nonneg_left hWeight hw
    _ = w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov


theorem sum_weighted_divisors_div_totient_le_product (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) := by
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) =
        Finset.sum (Finset.Icc 1 Q)
          (fun n => Finset.sum n.divisors (fun d => F d / (n.totient : Real))) :=
      Finset.sum_congr rfl (fun n _ => Finset.sum_div n.divisors F (n.totient : Real))
    _ <= Finset.sum (Finset.Icc 1 Q) (fun d => Finset.sum (Finset.Icc 1 Q)
        (fun k => F d / (d.totient : Real) * (1 / (k.totient : Real)))) :=
      sum_divisors_le_sum_product Q
        (fun n d => F d / (n.totient : Real))
        (fun d k => F d / (d.totient : Real) * (1 / (k.totient : Real)))
        (fun n d hn hd => div_totient_le_divisor_quotient_weight
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1)
          (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd) (F d) (hF d))
        (fun a b _ _ => mul_nonneg (div_nonneg (hF a) (Nat.cast_nonneg a.totient))
          (one_div_nonneg.mpr (Nat.cast_nonneg b.totient)))
    _ = (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) :=
      (Finset.sum_mul_sum (Finset.Icc 1 Q) (Finset.Icc 1 Q)
        (fun d => F d / (d.totient : Real)) (fun k => 1 / (k.totient : Real))).symm


theorem sum_weighted_divisors_div_totient_le_log_sq (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
      (1 + Real.log Q) ^ 2 *
        Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) := by
  have hNonneg : 0 <=
      Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) :=
    Finset.sum_nonneg (fun d _ => div_nonneg (hF d) (Nat.cast_nonneg d.totient))
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
        (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
          Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) :=
      sum_weighted_divisors_div_totient_le_product Q F hF
    _ <= (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        (1 + Real.log Q) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_one_div_totient_le_one_add_log_sq Q) hNonneg
    _ = (1 + Real.log Q) ^ 2 *
        Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) :=
      mul_comm _ _

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis


theorem sum_log_mul_log_div_log_two_le (Q : Nat) {X : Real} (hX : 1 <= X) :
    Finset.sum (Finset.Icc 1 Q)
        (fun q => Real.log q * Real.log X / Real.log (2 : Real)) <=
      (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by
  have hLogX : 0 <= Real.log X := Real.log_nonneg hX
  have hLogTwo : 0 <= Real.log (2 : Real) := Real.log_nonneg (by norm_num)
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun q => Real.log q * Real.log X / Real.log (2 : Real)) <=
        Finset.sum (Finset.Icc 1 Q)
          (fun _ => Real.log Q * Real.log X / Real.log (2 : Real)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : 0 < q :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hq).1
      have hCast : (q : Real) <= (Q : Real) :=
        Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2
      have hLog : Real.log q <= Real.log Q :=
        Real.log_le_log (Nat.cast_pos.mpr hqPos) hCast
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLog hLogX) hLogTwo
    _ = (Q : Real) * (Real.log Q * Real.log X / Real.log (2 : Real)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp
    _ = (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by ring

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem psiGlobal_zero : psiGlobal 0 = 0 := by
  simp [psiGlobal]

theorem psiProgression_zero (N : Nat) (a : ZMod N) : psiProgression 0 N a = 0 := by
  simp [psiProgression]

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem log_mul_log_nat_le_of_le_floor {N y : Nat} {X : Real}
    (hX : 0 <= X) (hy : 0 < y) (hyX : y <= Nat.floor X) :
    Real.log N * Real.log y / Real.log (2 : Real) <=
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hLog := Real.log_le_log (Nat.cast_pos.mpr hy)
    ((Nat.cast_le.mpr hyX).trans (Nat.floor_le hX))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLog (Real.log_natCast_nonneg N))
    (Real.log_pos (by norm_num : (1 : Real) < 2)).le

theorem log_mul_log_div_log_two_nonneg (N : Nat) {X : Real} (hX : 1 <= X) :
    0 <= Real.log N * Real.log X / Real.log (2 : Real) :=
  div_nonneg (mul_nonneg (Real.log_natCast_nonneg N) (Real.log_nonneg hX))
    (Real.log_pos (by norm_num : (1 : Real) < 2)).le

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.DirichletCharacter


theorem primitiveCharacter_ne_one_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem primitive_sigma_eq_of_lift_eq {d e N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (he : Dvd.dvd e N)
    (chi : _root_.DirichletCharacter Complex d) (psi : _root_.DirichletCharacter Complex e)
    (hchi : chi.IsPrimitive) (hpsi : psi.IsPrimitive)
    (h : _root_.DirichletCharacter.changeLevel hd chi =
      _root_.DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) =
      Sigma.mk e psi := by
  have hConductor := congrArg
    (fun eta : _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl

theorem primitiveCharacter_sigma_changeLevel_eq {d N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (chi : _root_.DirichletCharacter Complex d)
    (hchi : chi.IsPrimitive) :
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter :
        Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) = Sigma.mk d chi := by
  exact primitive_sigma_eq_of_lift_eq
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem sum_nonprincipal_eq_sum_primitive_conductors {N : Nat} [NeZero N]
    (F : (q : Nat) -> _root_.DirichletCharacter Complex q -> Real) :
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter) =
    Finset.sum N.divisors (fun q =>
      Finset.sum ((LargeSieve.primitiveCharacters q).erase 1) (F q)) := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    apply Finset.mem_erase.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (Finset.mem_univ _)
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (Finset.mem_sigma.mpr (And.intro
        (Nat.mem_divisors.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (Finset.mem_erase.mpr (And.intro
          (primitiveCharacter_ne_one_of_ne_one chi (Finset.mem_erase.mp hchi).1)
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (primitiveCharacter_sigma_changeLevel_eq
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2)).symm

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem card_nonprincipal_add_one_eq_totient {N : Nat} [NeZero N] :
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient := by
  have hCard := Finset.card_erase_add_one
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [Finset.card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov

theorem exists_primeFactor_pow_with_log_bound
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    exists p k : Nat, And ((N.primeFactors : Set Nat) p)
      (And (0 < k) (And (k <= Nat.log 2 x) (n = p ^ k))) := by
  have hWitness := (isPrimePow_nat_iff_bounded_log n).mp hPrimePow
  let k : Nat := hWitness.choose
  have hkBound : k <= Nat.log 2 n := hWitness.choose_spec.1
  have hkPos : 0 < k := hWitness.choose_spec.2.1
  have hPrimeWitness : exists p : Nat,
      And (p <= n) (And (n = p ^ k) (Nat.Prime p)) := hWitness.choose_spec.2.2
  let p : Nat := hPrimeWitness.choose
  have hPower : n = p ^ k := hPrimeWitness.choose_spec.2.1
  have hPrime : Nat.Prime p := hPrimeWitness.choose_spec.2.2
  have hDiv : Dvd.dvd p N := by
    by_cases h : Dvd.dvd p N
    case pos => exact h
    case neg =>
      have hCoprime : Nat.Coprime p N := hPrime.coprime_iff_not_dvd.mpr h
      have hPowerCoprime : Nat.Coprime (p ^ k) N := hCoprime.pow_left k
      have hNCoprime : Nat.Coprime n N := by
        rw [hPower]
        exact hPowerCoprime
      exact False.elim (hBad hNCoprime)
  have hpMem : (N.primeFactors : Set Nat) p :=
    Nat.mem_primeFactors.mpr (And.intro hPrime (And.intro hDiv hN))
  have hLogMono : Nat.log 2 n <= Nat.log 2 x := Nat.log_mono_right hn
  exact Exists.intro p (Exists.intro k
    (And.intro hpMem (And.intro hkPos (And.intro (hkBound.trans hLogMono) hPower))))

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem badPrimePower_dvd_level_pow_log
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    Dvd.dvd n (N ^ Nat.log 2 x) := by
  have hWitness := exists_primeFactor_pow_with_log_bound hN hn hBad hPrimePow
  let p : Nat := hWitness.choose
  let k : Nat := hWitness.choose_spec.choose
  have hData := hWitness.choose_spec.choose_spec
  have hDiv : Dvd.dvd p N := (Nat.mem_primeFactors.mp hData.1).2.1
  have hExponent : k <= Nat.log 2 x := hData.2.2.1
  have hPower : n = p ^ k := hData.2.2.2
  have hPowerDiv : Dvd.dvd (p ^ k) (N ^ Nat.log 2 x) :=
    pow_dvd_pow_of_dvd_of_le hDiv hExponent
  rw [hPower]
  exact hPowerDiv

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem nonCoprimeMangoldtSum_le_natLog_mul_log
    {N : Nat} (hN : Ne N 0) (x : Nat) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        (Nat.log 2 x : Real) * Real.log N := by
  classical
  let s : Finset Nat := (Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N))
  have hPowerNe : Ne (N ^ Nat.log 2 x) 0 := pow_ne_zero _ hN
  have hCover : forall n : Nat,
      (s.filter (fun m => Ne (ArithmeticFunction.vonMangoldt m) 0) : Set Nat) n ->
        ((N ^ Nat.log 2 x).divisors : Set Nat) n := by
    intro n hn
    have hNonzeroData :
        And ((s : Set Nat) n) (Ne (ArithmeticFunction.vonMangoldt n) 0) :=
      (Finset.mem_filter (s := s) (a := n)
        (p := fun m : Nat => Ne (ArithmeticFunction.vonMangoldt m) 0)).mp hn
    have hBadData :
        And ((Finset.Icc 1 x : Set Nat) n) (Not (Nat.Coprime n N)) :=
      (Finset.mem_filter (s := Finset.Icc 1 x) (a := n)
        (p := fun m : Nat => Not (Nat.Coprime m N))).mp hNonzeroData.1
    have hnLe : n <= x := (Finset.mem_Icc.mp hBadData.1).2
    have hDiv := badPrimePower_dvd_level_pow_log hN hnLe hBadData.2
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hNonzeroData.2)
    exact Nat.mem_divisors.mpr (And.intro hDiv hPowerNe)
  change Finset.sum s ArithmeticFunction.vonMangoldt <= _
  calc
    Finset.sum s ArithmeticFunction.vonMangoldt =
        Finset.sum (s.filter (fun n => Ne (ArithmeticFunction.vonMangoldt n) 0))
          ArithmeticFunction.vonMangoldt :=
      (Finset.sum_filter_ne_zero s).symm
    _ <= Finset.sum (N ^ Nat.log 2 x).divisors ArithmeticFunction.vonMangoldt :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((N ^ Nat.log 2 x : Nat) : Real) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 x : Real) * Real.log N := by
      rw [Nat.cast_pow, Real.log_pow]

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem natLog_two_le_real_log_div {x : Nat} (hx : 0 < x) :
    (Nat.log 2 x : Real) <= Real.log x / Real.log (2 : Real) := by
  have hxNe : Ne x 0 := by omega
  have hPower : 2 ^ Nat.log 2 x <= x := Nat.pow_log_le_self 2 hxNe
  have hRaw : ((2 ^ Nat.log 2 x : Nat) : Real) <= (x : Real) :=
    Nat.cast_le.mpr hPower
  norm_num only [Nat.cast_pow] at hRaw
  have hLogPower : Real.log ((2 : Real) ^ Nat.log 2 x) <= Real.log x :=
    Real.log_le_log (by positivity) hRaw
  rw [Real.log_pow] at hLogPower
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hLogTwoNe : Ne (Real.log (2 : Real)) 0 := by linarith
  have hCancel :
      (Real.log x / Real.log (2 : Real)) * Real.log (2 : Real) = Real.log x := by
    field_simp [hLogTwoNe]
  nlinarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov

theorem nonCoprimeMangoldtSum_le_log_mul_log
    {N x : Nat} (hN : Ne N 0) (hx : 0 < x) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  calc
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt <=
          (Nat.log 2 x : Real) * Real.log N :=
      nonCoprimeMangoldtSum_le_natLog_mul_log hN x
    _ <= (Real.log x / Real.log (2 : Real)) * Real.log N :=
      mul_le_mul_of_nonneg_right (RealAnalysis.natLog_two_le_real_log_div hx)
        (Real.log_natCast_nonneg N)
    _ = Real.log N * Real.log x / Real.log (2 : Real) := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem natCast_sub_primitiveCharacter_eq {N : Nat}
    (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor) =
      if Nat.Coprime n N then 0
      else -chi.primitiveCharacter (n : ZMod chi.conductor) := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    have hInt := chi.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr h)
    have hNat :
        chi.primitiveCharacter (n : ZMod chi.conductor) = chi (n : ZMod N) := by
      simpa only [Int.cast_natCast] using hInt
    rw [hNat]
    ring
  case neg =>
    rw [if_neg h]
    have hZero : chi (n : ZMod N) = 0 :=
      chi.map_nonunit (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
    rw [hZero]
    ring

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem norm_mangoldt_mul_natCast_sub_primitive_le
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    norm ((ArithmeticFunction.vonMangoldt n : Complex) *
      (chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n := by
  rw [natCast_sub_primitiveCharacter_eq]
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h, if_pos h]
    simp only [mul_zero, norm_zero, le_refl]
  case neg =>
    simp only [h, if_false]
    rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (chi.primitiveCharacter.norm_le_one n)

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_sub_primitive_le_mangoldt
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi -
      psiCharacterSum x chi.conductor chi.primitiveCharacter) <=
        Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
          ArithmeticFunction.vonMangoldt := by
  classical
  unfold psiCharacterSum
  rw [<- Finset.sum_sub_distrib]
  calc
    norm (Finset.sum (Finset.Icc 1 x) (fun n =>
        (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
          (ArithmeticFunction.vonMangoldt n : Complex) *
            chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        Finset.sum (Finset.Icc 1 x) (fun n => norm
          ((ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
            (ArithmeticFunction.vonMangoldt n : Complex) *
              chi.primitiveCharacter (n : ZMod chi.conductor))) := norm_sum_le _ _
    _ <= Finset.sum (Finset.Icc 1 x) (fun n =>
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [<- mul_sub]
      exact DirichletCharacter.norm_mangoldt_mul_natCast_sub_primitive_le chi n
    _ = Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : Nat.Coprime n N
      case pos =>
        have hh : Not (Not (Nat.Coprime n N)) := fun hn => hn h
        rw [if_pos h, if_neg hh]
      case neg => rw [if_neg h, if_pos h]

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_le_primitive_add_log_mul_log
    {N x : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N) (hx : 0 < x) :
    norm (psiCharacterSum x N chi) <=
      norm (psiCharacterSum x chi.conductor chi.primitiveCharacter) +
        Real.log N * Real.log x / Real.log (2 : Real) := by
  exact (norm_le_norm_add_norm_sub' (psiCharacterSum x N chi)
    (psiCharacterSum x chi.conductor chi.primitiveCharacter)).trans
    (add_le_add (le_refl _) ((norm_psiCharacterSum_sub_primitive_le_mangoldt chi x).trans
      (nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx)))

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_div_add_error_div_le_sum_div_add_error
    {I : Type} (s : Finset I) (f g : I -> Real) {B t : Real}
    (ht : 0 < t) (hCard : (s.card : Real) + 1 = t)
    (hfg : forall i : I, (s : Set I) i -> f i <= g i + B) :
    Finset.sum s f / t + B / t <= Finset.sum s g / t + B := by
  have hSum := Finset.sum_le_sum hfg
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hSum
  have hDiv := div_le_div_of_nonneg_right hSum ht.le
  have hCancel : t * B / t = B := by field_simp
  calc
    Finset.sum s f / t + B / t <=
        (Finset.sum s g + (s.card : Real) * B) / t + B / t :=
      add_le_add hDiv (le_refl _)
    _ = Finset.sum s g / t + ((s.card : Real) + 1) * B / t := by ring
    _ = Finset.sum s g / t + B := by rw [hCard, hCancel]

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem ofReal_psiGlobal (x : Nat) :
    (psiGlobal x : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) := by
  rw [psiGlobal, Complex.ofReal_sum]

theorem ofReal_psiProgression (x N : Nat) (a : ZMod N) :
    (psiProgression x N a : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n =>
        if a = (n : ZMod N) then (ArithmeticFunction.vonMangoldt n : Complex) else 0) := by
  rw [psiProgression, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _hn
  by_cases h : a = (n : ZMod N)
  case pos => simp only [if_pos h]
  case neg => simp only [if_neg h, Complex.ofReal_zero]

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem sum_characters_weighted_eq_totient_mul_residue
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
      chi (Inv.inv (a : ZMod N)) *
        Finset.sum s (fun n => f n * chi (n : ZMod N))) =
      (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _hn
  calc
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
        chi (Inv.inv (a : ZMod N)) * (f n * chi (n : ZMod N))) =
        f n * Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
          chi (Inv.inv (a : ZMod N)) * chi (n : ZMod N)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro chi _hchi
      ring
    _ = f n * (if (a : ZMod N) = (n : ZMod N) then (N.totient : Complex) else 0) := by
      rw [_root_.DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex) a.isUnit]
    _ = (N.totient : Complex) *
        (if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
      by_cases h : (a : ZMod N) = (n : ZMod N)
      case pos => rw [if_pos h, if_pos h]; ring
      case neg => rw [if_neg h, if_neg h]; ring

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem totient_mul_residue_eq_nonprincipal_add_principal
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) =
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) +
        Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) := by
  have hOne : (1 : _root_.DirichletCharacter Complex N)
      (Inv.inv (a : ZMod N)) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (Inv.inv a)
  have hSplit := Finset.sum_erase_add
    (Finset.univ : Finset (_root_.DirichletCharacter Complex N))
    (fun chi => chi (Inv.inv (a : ZMod N)) *
      Finset.sum s (fun n => f n * chi (n : ZMod N)))
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [hOne, one_mul, sum_characters_weighted_eq_totient_mul_residue] at hSplit
  exact hSplit.symm

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem norm_totient_mul_residue_sub_sum_le
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
      norm (Finset.sum s f - Finset.sum s (fun n => f n *
        (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := by
  have hRest :
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro chi _hchi
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (chi.norm_le_one (Inv.inv (a : ZMod N)))
  calc
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) =
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) -
        (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)))) := by
      rw [totient_mul_residue_eq_nonprincipal_add_principal]
      congr 1
      ring
    _ <= norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := norm_sub_le _ _
    _ <= Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) :=
      add_le_add hRest (le_refl _)

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem principal_natCast_eq_indicator (N n : Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n : ZMod N) =
      if Nat.Coprime n N then 1 else 0 := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem sum_sub_principal_eq_sum_filter (N : Nat)
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum s f - Finset.sum s (fun n =>
      f n * (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) =
      Finset.sum (s.filter (fun n => Not (Nat.Coprime n N))) f := by
  rw [<- Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [principal_natCast_eq_indicator]
  by_cases h : Nat.Coprime n N
  case pos =>
    have hNot : Not (Not (Nat.Coprime n N)) := fun hBad => hBad h
    rw [if_pos h, if_neg hNot, mul_one, sub_self]
  case neg =>
    rw [if_neg h, if_pos h, mul_zero, sub_zero]

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem norm_psiGlobal_sub_principal_le_log_mul_log
    {N x : Nat} [NeZero N] (hx : 0 < x) :
    norm ((WeightedBombieriVinogradov.psiGlobal x : Complex) -
      VaughanMeanValue.psiCharacterSum x N (1 : _root_.DirichletCharacter Complex N)) <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  rw [WeightedBombieriVinogradov.ofReal_psiGlobal, VaughanMeanValue.psiCharacterSum,
    sum_sub_principal_eq_sum_filter, <- Complex.ofReal_sum]
  rw [Complex.norm_of_nonneg
    (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
  exact nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.RealAnalysis

theorem abs_sub_div_le_of_abs_mul_sub_le {t p q B : Real}
    (ht : 0 < t) (h : abs (t * p - q) <= B) :
    abs (p - q / t) <= B / t := by
  have hId : t * (p - q / t) = t * p - q := by field_simp
  have hQuotient : t * (B / t) = B := by field_simp
  have hAbs : abs (t * p - q) = t * abs (p - q / t) := by
    rw [<- hId, abs_mul, abs_of_pos ht]
  have hScaled : t * abs (p - q / t) <= t * (B / t) := by
    rw [<- hAbs, hQuotient]
    exact h
  exact le_of_mul_le_mul_left hScaled ht

end BombieriVinogradov.RealAnalysis
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) / (N.totient : Real) +
      Real.log N * Real.log x / ((N.totient : Real) * Real.log (2 : Real)) := by
  have hFinite := DirichletCharacter.norm_totient_mul_residue_sub_sum_le a
    (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex))
  rw [<- ofReal_psiProgression, <- ofReal_psiGlobal] at hFinite
  change norm ((N.totient : Complex) * (psiProgression x N (a : ZMod N) : Complex) -
      (psiGlobal x : Complex)) <=
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) +
    norm ((psiGlobal x : Complex) - VaughanMeanValue.psiCharacterSum x N
      (1 : _root_.DirichletCharacter Complex N)) at hFinite
  have hBound := hFinite.trans (add_le_add (le_refl _)
    (DirichletCharacter.norm_psiGlobal_sub_principal_le_log_mul_log hx))
  rw [<- Complex.ofReal_natCast N.totient, <- Complex.ofReal_mul,
    <- Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hBound
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hNormalized := RealAnalysis.abs_sub_div_le_of_abs_mul_sub_le hTotient hBound
  simpa only [add_div, div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)]
    using hNormalized

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le_primitive
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => norm (VaughanMeanValue.psiCharacterSum x d chi))) / (N.totient : Real) +
      Real.log N * Real.log x / Real.log (2 : Real) := by
  have hCard :
      ((Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card : Real) + 1 =
        (N.totient : Real) := by
    have hCast := congrArg (fun m : Nat => (m : Real))
      (DirichletCharacter.card_nonprincipal_add_one_eq_totient (N := N))
    simpa only [Nat.cast_add, Nat.cast_one] using hCast
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hAverage := RealAnalysis.sum_div_add_error_div_le_sum_div_add_error
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x chi.conductor chi.primitiveCharacter))
    hTotient hCard
    (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_primitive_add_log_mul_log chi hx)
  simp only [div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)] at hAverage
  have hCombined := (abs_psiProgression_sub_psiGlobal_div_totient_le a hx).trans hAverage
  rw [DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors (N := N)
    (fun d chi => norm (VaughanMeanValue.psiCharacterSum x d chi))] at hCombined
  exact hCombined

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
    {X : Real} {N y : Nat} [NeZero N] (a : Units (ZMod N))
    (hX : 2 <= X) (hy : y <= Nat.floor X) :
    abs (psiProgression y N (a : ZMod N) - psiGlobal y / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => VaughanMeanValue.maximalPsiNorm X chi)) / (N.totient : Real) +
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hX0 : 0 <= X := by linarith
  have hX1 : 1 <= X := by linarith
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  by_cases hZero : y = 0
  case pos =>
    subst y
    rw [psiProgression_zero, psiGlobal_zero, zero_div, sub_zero, abs_zero]
    exact add_nonneg (div_nonneg
      (Finset.sum_nonneg (fun d _ => Finset.sum_nonneg
        (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi))) hTotient.le)
      (RealAnalysis.log_mul_log_div_log_two_nonneg N hX1)
  case neg =>
    apply (abs_psiProgression_sub_psiGlobal_div_totient_le_primitive a
      (Nat.pos_of_ne_zero hZero)).trans
    exact add_le_add (div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun d _ => Finset.sum_le_sum
        (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_maximalPsiNorm chi hy)))
      hTotient.le) (RealAnalysis.log_mul_log_nat_le_of_le_floor hX0
        (Nat.pos_of_ne_zero hZero) hy)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem maximalWeightedDiscrepancy_le_primitive
    {X : Real} {N : Nat} [NeZero N] (hX : 2 <= X) :
    maximalWeightedDiscrepancy X N <=
      Finset.sum N.divisors (nonprincipalPrimitiveMaximalSum X) / (N.totient : Real) +
        Real.log N * Real.log X / Real.log (2 : Real) := by
  unfold maximalWeightedDiscrepancy
  exact ciSup_le (fun a => ciSup_le (fun y =>
    abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
      a hX (Nat.le_of_lt_succ y.isLt)))

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


theorem averageWeightedDiscrepancy_le_primitiveConductorMean
    (Q : Nat) {X : Real} (hX : 2 <= X) :
    averageWeightedDiscrepancy X Q <=
      (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by
  have hX1 : 1 <= X := by linarith
  unfold averageWeightedDiscrepancy
  calc
    Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X) <=
        Finset.sum (Finset.Icc 1 Q) (fun q =>
          Finset.sum q.divisors (nonprincipalPrimitiveMaximalSum X) / (q.totient : Real) +
            Real.log q * Real.log X / Real.log (2 : Real)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : 0 < q :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hq).1
      let : NeZero q := NeZero.mk (Nat.ne_of_gt hqPos)
      exact maximalWeightedDiscrepancy_le_primitive hX
    _ = Finset.sum (Finset.Icc 1 Q)
          (fun q => Finset.sum q.divisors (nonprincipalPrimitiveMaximalSum X) /
            (q.totient : Real)) +
        Finset.sum (Finset.Icc 1 Q)
          (fun q => Real.log q * Real.log X / Real.log (2 : Real)) :=
      Finset.sum_add_distrib
    _ <= (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) :=
      add_le_add
        (sum_weighted_divisors_div_totient_le_log_sq Q
          (nonprincipalPrimitiveMaximalSum X) (nonprincipalPrimitiveMaximalSum_nonneg X))
        (RealAnalysis.sum_log_mul_log_div_log_two_le Q (X := X) hX1)

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.PrimeCountingConversion


noncomputable def centeredPsiCoefficient (n q : Nat) (a : ZMod q) : Real :=
  (if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
    ArithmeticFunction.vonMangoldt n / (q.totient : Real)


end BombieriVinogradov.PrimeCountingConversion
end

section
namespace BombieriVinogradov.PrimeCountingConversion


theorem sum_centeredPsiCoefficient (N q : Nat) (a : ZMod q) :
    Finset.sum (Finset.Icc 1 N) (fun n => centeredPsiCoefficient n q a) =
      WeightedBombieriVinogradov.psiProgression N q a -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real) := by
  unfold centeredPsiCoefficient WeightedBombieriVinogradov.psiProgression
    WeightedBombieriVinogradov.psiGlobal
  rw [Finset.sum_sub_distrib, Finset.sum_div]


end BombieriVinogradov.PrimeCountingConversion
end

section
namespace BombieriVinogradov.PrimeCountingConversion


theorem abs_sum_centeredPsiCoefficient_le_maximal {X : Real} {q k : Nat}
    (a : Units (ZMod q)) (hk : k <= Nat.floor X) :
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q := by
  let F : Units (ZMod q) -> Real := fun u =>
    iSup (fun y : Fin (Nat.floor X + 1) =>
      abs (WeightedBombieriVinogradov.psiProgression y.val q (u : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real)))
  let H : Fin (Nat.floor X + 1) -> Real := fun y =>
    abs (WeightedBombieriVinogradov.psiProgression y.val q (a : ZMod q) -
      WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real))
  let y : Fin (Nat.floor X + 1) :=
    { val := k, isLt := Nat.lt_succ_of_le hk }
  unfold WeightedBombieriVinogradov.maximalWeightedDiscrepancy
  change abs (Finset.sum (Finset.Icc 1 k)
    (fun n => centeredPsiCoefficient n q (a : ZMod q))) <= iSup F
  calc
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) = H y := by
        dsimp [H, y]
        rw [sum_centeredPsiCoefficient]
    _ <= iSup H := le_ciSup (Set.finite_range H).bddAbove y
    _ = F a := by rfl
    _ <= iSup F := le_ciSup (Set.finite_range F).bddAbove a

end BombieriVinogradov.PrimeCountingConversion
end

open Finset ArithmeticFunction BombieriVinogradov BombieriVinogradov.WeightedBombieriVinogradov

theorem ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_case1Proof : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1.H1 := by
  classical
  intro x Q hx
  refine ⟨maximalWeightedDiscrepancy x, ?_, ?_⟩
  · intro q _ a t ht
    have he := PrimeCountingConversion.abs_sum_centeredPsiCoefficient_le_maximal (X := (x:ℝ)) a
      (show t ≤ ⌊(x:ℝ)⌋₊ by simpa using ht)
    have ee : (∑ n ∈ Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)
        - 1/q.totient) * (Λ n : ℝ)) =
        ∑ n ∈ Icc 1 t, PrimeCountingConversion.centeredPsiCoefficient n q a := by
      apply sum_congr rfl
      intro n hn
      unfold PrimeCountingConversion.centeredPsiCoefficient
      by_cases h : (n : ZMod q) = (a : ZMod q)
      · simp [h,sub_mul,div_eq_mul_inv,mul_comm]
      · simp [h,Ne.symm h,div_eq_mul_inv,mul_comm]
    simpa only [ee] using he
  · have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx.le
    simpa only [averageWeightedDiscrepancy,primitiveConductorMean,nonprincipalPrimitiveMaximalSum,
      LargeSieve.primitiveCharacters,VaughanMeanValue.maximalPsiNorm,VaughanMeanValue.psiCharacterSum,
      Nat.floor_natCast] using averageWeightedDiscrepancy_le_primitiveConductorMean Q hx'



theorem ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_case1Proof : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1.H1 :=
  OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_R1.main ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_case1Proof ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1_H1_case2Proof

end
end
end
end OMACombCase1


namespace OMACombCase2

-- Credit: @LordMike. Shortened from the proof by @marcusbuffett.
open Finset Nat Real


/-! The three finite Abel summation lemmas below are from Jonas Whidden (@kimihiro64), kimihiro64/bombieri-vinogradov, commit 7a1748306e026825ed6a5555516cc2f28989b2ac. Used under Apache-2.0. The partialBound estimate removes the nonprime prime powers using Chebyshev’s exact remainder. -/
namespace BombieriVinogradov.RealAnalysis

/-- Finite summation by parts, including an empty interval and signed coefficients. -/
theorem sum_Ioc_mul_eq_abel (F g : Nat -> Real) {R Q : Nat} (hRQ : R <= Q) :
    Finset.sum (Ioc R Q) (fun n => F n * g n) =
      Finset.sum (Icc 1 Q) F * g Q -
        Finset.sum (Icc 1 R) F * g R +
          Finset.sum (Ico R Q)
            (fun k => Finset.sum (Icc 1 k) F * (g k - g (k + 1))) := by
  induction Q, hRQ using le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [sum_Ioc_succ_top hRQ, sum_Ico_succ_top hRQ,
      sum_Icc_succ_top (succ_pos Q), ih]
    ring

end BombieriVinogradov.RealAnalysis

namespace BombieriVinogradov.RealAnalysis

/-- Exact partial summation for coefficients vanishing at one. -/
theorem sum_Icc_div_log_eq_abel (F : Nat -> Real) {N : Nat}
    (hN : 2 <= N) (hOne : F 1 = 0) :
    Finset.sum (Icc 2 N) (fun n => F n / Real.log (n : Real)) =
      Finset.sum (Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Ico 2 N) (fun k =>
          Finset.sum (Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
  have hAbel := sum_Ioc_mul_eq_abel F (fun n => 1 / Real.log (n : Real)) hN
  have hInitial : Finset.sum (Icc 1 2) F = F 2 := by
    norm_num [sum_Icc_succ_top, hOne]
  have hIntervals : Icc 2 N = insert 2 (Ioc 2 N) :=
    (Ioc_insert_left hN).symm
  calc
    Finset.sum (Icc 2 N) (fun n => F n / Real.log (n : Real)) =
        F 2 / Real.log ((2 : Nat) : Real) +
          Finset.sum (Ioc 2 N) (fun n => F n / Real.log (n : Real)) := by
      rw [hIntervals, sum_insert]
      simp
    _ = F 2 / Real.log ((2 : Nat) : Real) +
        Finset.sum (Ioc 2 N) (fun n => F n * (1 / Real.log (n : Real))) := by
      apply congrArg (fun z : Real => F 2 / Real.log ((2 : Nat) : Real) + z)
      apply sum_congr rfl
      intro n hn
      ring
    _ = F 2 / Real.log ((2 : Nat) : Real) +
        (Finset.sum (Icc 1 N) F * (1 / Real.log (N : Real)) -
          Finset.sum (Icc 1 2) F * (1 / Real.log ((2 : Nat) : Real)) +
            Finset.sum (Ico 2 N) (fun k =>
              Finset.sum (Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) := by
      congr 1
      simpa only [cast_add, cast_one] using hAbel
    _ = Finset.sum (Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Ico 2 N) (fun k =>
          Finset.sum (Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
      rw [hInitial]
      ring

end BombieriVinogradov.RealAnalysis

namespace BombieriVinogradov.RealAnalysis

/-- Reciprocal logarithms decrease on natural arguments at least two. -/
theorem log_reciprocal_difference_nonneg {k : Nat} (hk : 2 <= k) :
    0 <= 1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1) := by
  have hkPos : (0 : Real) < (k : Real) := by positivity
  have hLogPos : 0 < Real.log (k : Real) := log_pos (by
    have hkCast : (2 : Real) <= (k : Real) := cast_le.mpr hk
    linarith)
  have hLogLe : Real.log (k : Real) <= Real.log ((k : Real) + 1) :=
    log_le_log hkPos (by linarith)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hLogPos hLogLe)

/-- The positive reciprocal-log differences telescope. -/
theorem sum_log_reciprocal_differences {N : Nat} (hN : 2 <= N) :
    Finset.sum (Ico 2 N) (fun k =>
      1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)) =
        1 / Real.log (2 : Real) - 1 / Real.log (N : Real) := by
  induction N, hN using le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ico_succ_top hN, ih]
    simp only [cast_add, cast_one]
    ring

/-- A uniform cumulative bound controls the reciprocal-log weighted sum. -/
theorem abs_sum_Icc_div_log_le (F : Nat -> Real) {N : Nat} {D : Real}
    (hN : 2 <= N) (hOne : F 1 = 0)
    (hBound : forall k : Nat, 1 <= k -> k <= N ->
      abs (Finset.sum (Icc 1 k) F) <= D) :
    abs (Finset.sum (Icc 2 N) (fun n => F n / Real.log (n : Real))) <=
      D / Real.log (2 : Real) := by
  have hLogN : 0 < Real.log (N : Real) := log_pos (by
    have hNCast : (2 : Real) <= (N : Real) := cast_le.mpr hN
    linarith)
  rw [sum_Icc_div_log_eq_abel F hN hOne]
  calc
    abs (Finset.sum (Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Ico 2 N) (fun k =>
          Finset.sum (Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) <=
      abs (Finset.sum (Icc 1 N) F / Real.log (N : Real)) +
        abs (Finset.sum (Ico 2 N) (fun k =>
          Finset.sum (Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) :=
      abs_add_le _ _
    _ <= D / Real.log (N : Real) +
        Finset.sum (Ico 2 N) (fun k =>
          D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
      exact add_le_add (by
        rw [abs_div, abs_of_pos hLogN]
        exact div_le_div_of_nonneg_right
          (hBound N (by linarith) (le_refl N)) hLogN.le) (by
        calc
          abs (Finset.sum (Ico 2 N) (fun k =>
              Finset.sum (Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) <=
            Finset.sum (Ico 2 N) (fun k =>
              abs (Finset.sum (Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) :=
              abs_sum_le_sum_abs _ _
          _ <= Finset.sum (Ico 2 N) (fun k =>
              D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
            apply sum_le_sum
            intro k hk
            have hkData := mem_Ico.mp hk
            have hDiff := log_reciprocal_difference_nonneg hkData.1
            rw [abs_mul, abs_of_nonneg hDiff]
            exact mul_le_mul_of_nonneg_right
              (hBound k (by linarith) hkData.2.le) hDiff)
    _ = D / Real.log (2 : Real) := by
      rw [show Finset.sum (Ico 2 N) (fun k =>
        D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) =
          D * Finset.sum (Ico 2 N) (fun k =>
            1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)) by
              exact (mul_sum _ _ _).symm,
        sum_log_reciprocal_differences hN]
      ring

end BombieriVinogradov.RealAnalysis

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction

theorem ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_case2Proof : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1.H2 := by
  classical
  intro x f M hx hf hM
  let F (n : ℕ) := if n.Prime then f n * (Λ n : ℝ) else 0
  have partialBound (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ x) :
      |∑ n ∈ Icc 1 k, F n| ≤ M + (Chebyshev.psi x - Chebyshev.theta x) := by
    let S := (Icc 1 k).filter (fun n => ¬ n.Prime)
    let G (n : ℕ) := f n * (Λ n : ℝ)
    have split : (∑ n ∈ Icc 1 k, F n) = (∑ n ∈ Icc 1 k, G n) - ∑ n ∈ S, G n := by
      rw [eq_sub_iff_add_eq,← sum_filter (s := Icc 1 k) Nat.Prime G]
      exact sum_filter_add_sum_filter_not ..
    have rem : |∑ n ∈ S,G n| ≤ Chebyshev.psi x - Chebyshev.theta x := calc
      _ ≤ ∑ n ∈ S, |G n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S, (Λ n : ℝ) := by
        apply sum_le_sum; intro n hn
        dsimp [G]; rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_left vonMangoldt_nonneg (hf n ((mem_Icc.mp (mem_filter.mp hn).1).2.trans hk))
      _ ≤ _ := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,floor_natCast]
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
        intro n hn
        obtain ⟨h,hn⟩ := mem_filter.mp hn
        obtain ⟨hn1,hnk⟩ := mem_Icc.mp h
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hnk.trans hk⟩,hn⟩
    rw [split]
    exact (abs_sub ..).trans (add_le_add (hM k hk) rem)
  have transfer := BombieriVinogradov.RealAnalysis.abs_sum_Icc_div_log_le F hx
    (by simp [F]) partialBound
  have eq : (∑ n ∈ Icc 2 x, F n / Real.log n) = ∑ p ∈ primesLE x, f p := by
    rw [primesLE_eq_filter_Icc_two,sum_filter]
    apply sum_congr rfl; intro n _
    by_cases hn : n.Prime
    · simp [F,hn,vonMangoldt_apply_prime hn,(log_pos (by exact_mod_cast hn.one_lt : 1 < (n:ℝ))).ne']
    · simp [F,hn]
  rwa [eq] at transfer

end OMACombCase2


theorem ProgressionEstimate.bv : ProgressionEstimate.Estimate :=
  OMA.R_ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_R1.main OMACombCase1.ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_case1Proof OMACombCase2.ElliottHalberstamConjecture_elliott_halberstam_variants_bombieri_vinogradov_case2Proof

open Filter Finset ProgressionEstimate

theorem UniquenessProof.case2 : OMA.R_Erdos456_erdos_456_parts_iii_R3.H1 := by
  have hb := ProgressionEstimate.bv
  intro k
  let t : ℝ := 49995 / 100000
  obtain ⟨C,hc,hh⟩ := hb t (by norm_num [t]) (↑(k+1:ℕ)) (by positivity)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (2:ℕ),hlog.eventually (eventually_ge_atTop (2*C))]
    with N hN hlarge
  let f (q : ℕ) := if q = 0 then 0 else E (N+1) q
  have bound (q : ℕ) (hq : 0 < q) (a:ℕ) (ha:a.Coprime q) :
      |(((range (N+2)).filter fun p => p.Prime ∧ p ≡ a [MOD q]).card:ℝ) -
        (Nat.primeCounting (N+1):ℝ) / q.totient| ≤ f q := by
    let : NeZero q := ⟨hq.ne'⟩
    rw [show f q = E (N+1) q by simp [f,hq.ne']]
    have eq : ((range (N+2)).filter fun p => p.Prime ∧ p ≡ a [MOD q]).card =
        (N+1).primeCountingMod q (ZMod.unitOfCoprime a ha) := by
      unfold Nat.primeCountingMod
      congr 1
      ext p
      simp only [Finset.mem_filter, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff]
    rw [eq]
    unfold E
    let F := fun u : (ZMod q)ˣ =>
      |((N+1).primeCountingMod q u : ℝ) - ((N+1).primeCounting : ℝ) / (q.totient : ℝ)|
    exact le_ciSup (Set.finite_range F).bddAbove (ZMod.unitOfCoprime a ha)
  have nn : ∀ q, 0 ≤ f q := by
    intro q
    by_cases h : q = 0
    · simp [f,h]
    · exact (abs_nonneg _).trans (bound q (Nat.pos_of_ne_zero h) 1 (Nat.coprime_one_left _))
  refine ⟨f,nn,fun q h => bound q (mem_Icc.mp h).1,?_⟩
  have ht : 0 ≤ t := by norm_num [t]
  have inc : (N:ℝ) ≤ (↑(N+1:ℕ) : ℝ) := by simp
  have sub : Icc 1 ⌊(N:ℝ)^t⌋₊ ⊆ Icc 1 ⌊(↑(N+1:ℕ):ℝ)^t⌋₊ :=
    Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow (by positivity) inc ht))
  have hh' := hh (N+1) (by omega)
  rw [Real.rpow_natCast] at hh'
  have hsum : (∑ q ∈ Icc 1 ⌊(N:ℝ)^t⌋₊, f q) ≤ C * ↑(N+1:ℕ) / Real.log ↑(N+1:ℕ) ^ (k+1) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => nn q)) ?_
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hh'
    intro q hq
    simp [f, show q ≠ 0 from ne_of_gt (mem_Icc.mp hq).1]
  have x : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have l := Real.log_pos x
  have ll := Real.log_le_log (by positivity) inc
  have l' := l.trans_le ll
  have comp := (le_div_iff₀ (pow_pos l' (k+1))).mp hsum
  have cmp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le ll (k+1))
    (sum_nonneg (s := Icc 1 ⌊(N:ℝ)^t⌋₊) (fun q _ => nn q))
  apply le_of_mul_le_mul_right _ l
  rw [mul_comm (Real.log N ^ k), mul_assoc, ← pow_succ]
  refine le_trans (cmp.trans comp) ?_
  change 2*C ≤ Real.log N at hlarge
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α := ℝ) N)]
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404462 (@kent234535)
section
-- Adapted from lefttosolve2/open-math-agents, proofs/mo-59653.R1.H1.lean (Apache-2.0).
/-! The interval estimate below is by @RGerhardt-Pressmind. It uses the previously checked prime number theorem of @hoodbroskillson, as distributed by @julianibarz in proofs/oeis-a106628.lean of lefttosolve2/open-math-agents (Apache-2.0). The kit is reproduced through the end of kitPNT. -/
-- PNT kit reused from the local HardyLittlewood R2.H1 submission.
-- Credit: hoodbroskillson; Newman analytic proof via rectangular contours.

section kitPNT
/-!
 Prime Number Theorem kit (namespace `OMAPNT`), self-contained, pinned Mathlib

Route: Newman's analytic theorem (Zagier's version) in Mellin form, with the contour replaced by
rectangles, so only Mathlib's Cauchy-Goursat for rectangles is needed.

* `RI_pole`: rectangle Cauchy formula `∮ H(z)/z dz = 2πi H(0)` for `[-a,c]×[-b,b]`, `0<a≤c`.
* `newman` / `newman_real`: if `a` is bounded measurable on `[1,∞)` and `∫_1^∞ a(x)x^{-z-1}dx`
  extends holomorphically to an open set containing `Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges.
* `taub`: monotone `S` with convergent `∫_1^X (S(x)/x - c)/x dx` has `S(x)/x → c`.
* `tendsto_psiAP`: PNT in arithmetic progressions, `ψ(x;q,b)/x → 1/φ(q)` for `b` a unit
  (input: Mathlib's `LFunctionResidueClassAux` and non-vanishing of Dirichlet L-functions).
* `tendsto_psi_div`, `tendsto_theta_div`, `tendsto_primeCounting_div`,
  `primeCounting_isEquivalent`, `tendsto_primeCounting_nat`: the PNT.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

/-!  Rectangle integrals -/

/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

/-!  Newman's analytic theorem, Mellin form -/

/-- Truncated Mellin transform `∫_1^X a(x) x^{-z-1} dx`. -/
noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

/-- Mellin transform `∫_1^∞ a(x) x^{-z-1} dx`. -/
noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

/-!  Kernel estimates -/

/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

/-!  Newman's contour estimate -/

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  -- integrability
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)
  -- decomposition
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  -- pointwise bounds
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  -- integral bounds
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

/-- **Newman's analytic theorem** (Mellin form): if `a` is bounded and measurable on `[1,∞)` and
its Mellin transform `∫_1^∞ a(x) x^{-z-1} dx` extends holomorphically to an open set containing
`Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges to the value at `0`. -/
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

/-- Real form of Newman's theorem. -/
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

/-!  Tauberian step: convergence of `∫ (S(x)/x - c)/x` forces `S(x)/x → c` -/

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  -- upper bound
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  -- lower bound
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

/-!  Primes in arithmetic progressions and the Prime Number Theorem -/

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

/-- The open set on which the auxiliary function is holomorphic (shifted by one). -/
def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- The shifted auxiliary function `(Aux(z+1) - 1/φ(q)) / (z+1)`. -/
noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

/-- **Prime number theorem in arithmetic progressions**: `ψ(x; q, b) / x → 1/φ(q)`. -/
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

/-!  The Prime Number Theorem -/

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

/-- `ψ(x) / x → 1`. -/
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

/-- `θ(x) / x → 1`. -/
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring

/-- **Prime Number Theorem**: `π(x) / (x / log x) → 1`. -/
theorem tendsto_primeCounting_div : Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
  have hE : Tendsto (fun x => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) *
      (Real.log x / x)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => |C| / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hC, eventually_gt_atTop 1] with x hx hx1
    have hl : 0 < Real.log x := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    rw [norm_mul, Real.norm_eq_abs (Real.log x / x), abs_of_pos (by positivity)]
    rw [Real.norm_eq_abs (x / Real.log x ^ 2), abs_of_pos (by positivity)] at hx
    calc _ ≤ C * (x / Real.log x ^ 2) * (Real.log x / x) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = C / Real.log x := by field_simp
      _ ≤ |C| / Real.log x := div_le_div_of_nonneg_right (le_abs_self C) hl.le
  have := tendsto_theta_div.add hE
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  field_simp
  ring

/-- **Prime Number Theorem**, asymptotic-equivalence form: `π(x) ~ x / log x`. -/
theorem primeCounting_isEquivalent : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x : ℝ => x / Real.log x) :=
  isEquivalent_of_tendsto_one tendsto_primeCounting_div

/-- **Prime Number Theorem** for natural numbers: `π(n) / (n / log n) → 1`. -/
theorem tendsto_primeCounting_nat : Tendsto
    (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 1) := by
  have := tendsto_primeCounting_div.comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp [Function.comp, Nat.floor_natCast]

end pnt

end OMAPNT

end kitPNT
open Filter Finset Topology
namespace PrimeInterval59653

private theorem scaled (pnt : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1))
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊a*x⌋₊ : ℝ) * (Real.log x / x)) atTop (𝓝 a) := by
  have large : Tendsto (fun x : ℝ => a*x) atTop atTop := tendsto_id.const_mul_atTop ha
  have small : Tendsto (fun x : ℝ => Real.log a / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have corr : Tendsto (fun x : ℝ => 1 + Real.log a / Real.log x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add small
  have combined := ((pnt.comp large).mul_const a).div corr (show (1:ℝ) ≠ 0 by norm_num)
  simp only [one_mul,div_one] at combined
  apply combined.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), large.eventually (eventually_gt_atTop 1)] with x hx hax
  have hx0 : 0 < x := by linarith
  have lx := (Real.log_pos hx).ne'
  have lprod : Real.log a + Real.log x ≠ 0 := by
    rw [←Real.log_mul ha.ne' hx0.ne']; exact (Real.log_pos hax).ne'
  change _ / (a*x/Real.log (a*x)) * a / (1 + Real.log a / Real.log x) = _
  rw [Real.log_mul ha.ne' hx0.ne']
  have hd : 1 + Real.log a / Real.log x = (Real.log a + Real.log x) / Real.log x := by field_simp; ring
  rw [hd]
  field_simp [lprod, lx, hx0.ne', ha.ne']


end PrimeInterval59653

theorem UniquenessProof.case3 : OMA.R_Erdos456_erdos_456_parts_iii_R3.H2 := by
  have h := (PrimeInterval59653.scaled OMAPNT.tendsto_primeCounting_div 2 (by norm_num)).sub
    (PrimeInterval59653.scaled OMAPNT.tendsto_primeCounting_div
      (10000001/10000000) (by norm_num))
  have hh := (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (lt_mem_nhds (show (999999:ℝ)/1000000 < 2 - 10000001/10000000 by norm_num))
  filter_upwards [hh, eventually_ge_atTop (10000000 : ℕ)] with n hn hbig
  have hn' : (10000000 : ℝ) ≤ n := by exact_mod_cast hbig
  have hp : 1 < (n:ℝ) := by linarith
  have hl := Real.log_pos hp
  have lo : n+1 ≤ ⌊(10000001/10000000:ℝ)*n⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have hi : ⌊(2:ℝ)*n⌋₊ ≤ 2*n+1 := by
    apply Nat.floor_le_of_le
    push_cast
    linarith
  refine le_trans ?_ (sub_le_sub
    (Nat.cast_le.mpr (Nat.monotone_primeCounting hi))
    (Nat.cast_le.mpr (Nat.monotone_primeCounting lo)))
  change (999999:ℝ)/1000000 < _ * (Real.log n / n) - _ * (Real.log n / n) at hn
  rw [← sub_mul] at hn
  have hp0 := lt_trans zero_lt_one hp
  have ht := mul_le_mul_of_nonneg_right hn.le
    (show 0 ≤ (n:ℝ) / Real.log n from by positivity)
  rw [mul_assoc _ (Real.log n / n), div_mul_div_cancel₀ hp0.ne', div_self hl.ne', mul_one] at ht
  exact ht
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406867 (@kent234535)
section
open Finset

-- 三个关于约数配对的引理改编自 open-math-agents 的 Bombieri–Vinogradov 证明。
namespace PrimeFactorMoment
theorem divisorSigma_pair_inj (Q : Nat) :
    Set.InjOn (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (Finset.sigma (Finset.Icc 1 Q) Nat.divisors : Set (Sigma (fun _ : Nat => Nat))) := by
  intro p hp q hq h
  have hDivisor : p.2 = q.2 := congrArg Prod.fst h
  have hQuotient : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd h
  have hpDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
  have hqDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hq).2
  have hLevel : p.1 = q.1 := by
    calc
      p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hpDvd).symm
      _ = q.2 * (q.1 / q.2) := by rw [hQuotient, hDivisor]
      _ = q.1 := Nat.mul_div_cancel' hqDvd
  exact Sigma.ext hLevel (heq_of_eq hDivisor)

theorem divisorSigma_pair_mem_product {Q : Nat} (p : Sigma (fun _ : Nat => Nat))
    (hp : (Finset.sigma (Finset.Icc 1 Q) Nat.divisors :
      Set (Sigma (fun _ : Nat => Nat))) p) :
    ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)) := by
  have hData := Finset.mem_sigma.mp hp
  have hRange := Finset.mem_Icc.mp hData.1
  have hLevelPos := Nat.lt_of_lt_of_le Nat.zero_lt_one hRange.1
  have hDvd := Nat.dvd_of_mem_divisors hData.2
  have hDivisorPos := Nat.pos_of_mem_divisors hData.2
  have hDivisorLe := Nat.le_of_dvd hLevelPos hDvd
  exact Finset.mem_product.mpr (And.intro
    (Finset.mem_Icc.mpr (And.intro (Nat.succ_le_iff.mpr hDivisorPos)
      (hDivisorLe.trans hRange.2)))
    (Finset.mem_Icc.mpr (And.intro
      (Nat.succ_le_iff.mpr (Nat.div_pos hDivisorLe hDivisorPos))
      ((Nat.div_le_self p.1 p.2).trans hRange.2))))

theorem sum_divisors_le_sum_product (Q : Nat) (h g : Nat -> Nat -> Real)
    (hBound : forall n d : Nat, (Finset.Icc 1 Q : Set Nat) n ->
      (n.divisors : Set Nat) d -> h n d <= g d (n / d))
    (hNonneg : forall a b : Nat, (Finset.Icc 1 Q : Set Nat) a ->
      (Finset.Icc 1 Q : Set Nat) b -> 0 <= g a b) :
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) <=
      Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2) :=
      (Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
        (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2)).symm
    _ <= Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
        (fun p : Sigma (fun _ : Nat => Nat) => g p.2 (p.1 / p.2)) :=
      Finset.sum_le_sum (fun p hp =>
        hBound p.1 p.2 (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2)
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => g z.1 z.2) :=
      (Finset.sum_image (f := fun z : Prod Nat Nat => g z.1 z.2) (divisorSigma_pair_inj Q)).symm
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => g z.1 z.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr (fun p hp => divisorSigma_pair_mem_product p hp))
        (fun z hz _ => hNonneg z.1 z.2 (Finset.mem_product.mp hz).1
          (Finset.mem_product.mp hz).2)
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q) (fun z : Prod Nat Nat => g z.1 z.2)


lemma point (k n : ℕ) (hn : n ≠ 0) :
    ((k:ℝ)+1)^n.primeFactors.card ≤ ∑ d ∈ n.divisors, (k:ℝ)^d.primeFactors.card := by
  let P (s : Finset ℕ) := ∏ p ∈ s, p
  have he (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) : (P s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => (Nat.mem_primeFactors.mp (mem_powerset.mp hs hp)).1
  have hi : Set.InjOn P (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro s hs t ht h
    rw [← he s hs, h, he t ht]
  have hsub : n.primeFactors.powerset.image P ⊆ n.divisors := by
    apply image_subset_iff.mpr
    intro s hs
    refine Nat.mem_divisors.mpr ⟨?_,hn⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs))
      (Nat.prod_primeFactors_dvd n)
  rw [← prod_const, prod_add_one (f := fun _ => (k:ℝ))]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (f := fun d => (k:ℝ)^d.primeFactors.card)
    (fun _ _ _ => by positivity))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl (fun s hs => by rw [he s hs, prod_const]))

end PrimeFactorMoment

open PrimeFactorMoment

theorem UniquenessProof.case4 : OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H1 := by
  intro k N
  have hu : (∑ n ∈ Icc 1 N, 1 / (n:ℝ)) ≤ 1 + Real.log N := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      using harmonic_le_one_add_log N
  induction k with
  | zero =>
    refine le_trans (b := ∑ n ∈ Icc 1 N, if n = 1 then (1:ℝ) else 0) (sum_le_sum ?_) ?_
    · intro n hn
      by_cases h : n = 1
      · simp [h]
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
      have hp' : 0 < n.primeFactors.card := card_pos.mpr ⟨p,
        Nat.mem_primeFactors.mpr ⟨hp,hd,ne_of_gt (mem_Icc.mp hn).1⟩⟩
      simp [h,zero_pow hp'.ne']
    · simp only [sum_ite_eq', pow_zero]
      split <;> norm_num
  | succ k ih =>
    push_cast
    have he := sum_divisors_le_sum_product N (fun n d => (k:ℝ)^d.primeFactors.card / n)
      (fun d b => ((k:ℝ)^d.primeFactors.card / d) * (1 / (b:ℝ))) (by
        intro n d _ hd
        rw [div_mul_div_comm, mul_one, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)])
      (fun _ _ _ _ => by positivity)
    simp_rw [← mul_sum] at he
    rw [← sum_mul] at he
    rw [pow_succ]
    refine le_trans (sum_le_sum ?_) (he.trans (mul_le_mul ih hu (by positivity)
      (pow_nonneg (le_trans (by positivity) hu) _)))
    intro n hn
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (point k n (ne_of_gt (mem_Icc.mp hn).1)) (by positivity)
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406872 (@kent234535)
section
open Finset

lemma mod_count_error (X d b : ℕ) (hd : 0 < d) :
    |(((Ioc X (2*X)).filter fun n => n ≡ b [MOD d]).card : ℝ) - (X:ℝ)/d| ≤ 1 := by
  suffices h : |(((Ioc X (2*X)).filter fun n => n ≡ b [MOD d]).card : ℚ) - (X:ℚ)/d| ≤ 1 by
    have hc := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hc
    exact hc
  let a := ((X:ℚ) - b) / d
  let z := (2*(X:ℚ) - b) / d
  have hab : a ≤ z := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hh : (X:ℚ)/d = z - a := by unfold z a; rw [← sub_div]; ring
  have he := Nat.Ioc_filter_modEq_card X (2*X) hd b
  push_cast at he
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hab))] at he
  rw [← Int.cast_natCast (R := ℚ), he, Int.cast_sub, hh, abs_le]
  change -1 ≤ (⌊z⌋:ℚ) - ⌊a⌋ - (z-a) ∧ (⌊z⌋:ℚ) - ⌊a⌋ - (z-a) ≤ 1
  constructor <;> linarith [Int.floor_le a, Int.floor_le z, Int.lt_floor_add_one a, Int.lt_floor_add_one z]

theorem UniquenessProof.case5 : OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H2 := by
  intro X D v
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_right (mod_count_error X d b (mem_Icc.mp hd).1)
    (abs_nonneg (v d b))
  rw [← abs_mul, one_mul] at h
  linarith only [(abs_le.mp h).2, show (X:ℝ) * (v d b / d) = X / (d:ℝ) * v d b by ring]
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406875 (@kent234535)
section
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem UniquenessProof.case6 : OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H3 := by
  let p : List (ℕ × ℕ × ℤ) :=
    [(10,6,-126094576613635407872), (2,6,-2223413597778), (16,6,-3153920830417031198146560),
     (2,5,79114577735), (6,5,2838219422735630), (2,4,-702206720), (6,6,-126482474021176608),
     (0,6,-258183925), (0,5,10179488), (0,4,-100000), (18,1,-11101616355940332),
     (6,4,-12476248339461)]
  refine ⟨[1, 208, 45344, 10358400, 2479436544, 621913344000, 163502746767360, 45074911052021760, 13040192296300216320, 3963497946537236889600, 1267924969103825829888000, 428073096561554353029120000, 153181221834075212234096640000],
    [1, 210, 46200, 10646160, 2569472640, 649565763840, 172039896806400, 47758733442201600, 13906217329385472000, 4251952625998204108800, 1367542144912926611865600, 463889676547369097625600000, 166647276444707412325171200000], ?_, ?_, p, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406877 (@kent234535)
section
/-!
Step Erdos456.erdos_456.parts.iii.R3.H3.R1.H4:
Combines discrete discretization of the 105-dimensional certificate (`CertDiscrete`),
generalized log-box Maynard-Tao sieve core (`MaynardCore`, adapted from
lefttosolve2/open-math-agents `proofs/Erdos6.erdos_6.variants.decreasing.R1.H2.lean`,
Apache-2.0), and Brun pure sieve / CRT weighting (`MaynardBrun`) to prove `H4`.
-/


/-
Section 1: Converting the H3 105-dimensional certificate to discrete box weights.
-/

namespace CertDiscrete

open Finset Filter Topology

lemma list_sum_range (n : ℕ) (u : ℕ → ℕ) :
    ((List.range n).map u).sum = ∑ i ∈ range n, u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, sum_range_succ]

def pTerm (i : ℕ) : ℚ := ((2 * i).factorial : ℚ) / (i.factorial : ℚ)

def coeffP : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ x ∈ antidiagonal n, coeffP k x.1 * pTerm x.2

def HVal (k n : ℕ) : ℚ := (n.factorial : ℚ) * coeffP k n

lemma coeffP_zero_right (k : ℕ) : coeffP k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [coeffP, pTerm, ih]

lemma HVal_zero (k : ℕ) : HVal k 0 = 1 := by
  simp [HVal, coeffP_zero_right]

lemma coeffP_eq_multinomial (k n : ℕ) :
    coeffP k n =
      ∑ α ∈ (Fintype.piFinset (fun _ : Fin k => range (n + 1))).filter
        (fun α => ∑ i : Fin k, α i = n),
        ∏ i : Fin k, pTerm (α i) := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn; simp [coeffP]
    · simp only [coeffP, if_neg hn]
      symm
      apply Finset.sum_eq_zero
      intro α hα
      have := (mem_filter.mp hα).2
      simp at this
      exact (hn this.symm).elim
  | succ k ih =>
    rw [coeffP]
    let S (m : ℕ) := (Fintype.piFinset (fun _ : Fin k => range (m + 1))).filter
      (fun α => ∑ i : Fin k, α i = m)
    have hsplit : (∑ x ∈ antidiagonal n, coeffP k x.1 * pTerm x.2) =
        ∑ x ∈ antidiagonal n, ∑ α ∈ S x.1,
          (∏ i : Fin k, pTerm (α i)) * pTerm x.2 := by
      refine sum_congr rfl fun x _ => ?_
      rw [ih x.1, sum_mul]
    rw [hsplit, ← sum_sigma (antidiagonal n) (fun x => S x.1)
      (fun p => (∏ i : Fin k, pTerm (p.2 i)) * pTerm p.1.2)]
    refine sum_nbij'
      (fun p => Fin.snoc p.2 p.1.2)
      (fun β => ⟨(∑ i : Fin k, β i.castSucc, β (Fin.last k)), fun i => β i.castSucc⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hx, hα⟩ := mem_sigma.mp hp
      have hadd : p.1.1 + p.1.2 = n := mem_antidiagonal.mp hx
      obtain ⟨hαr, hαs⟩ := mem_filter.mp hα
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]; omega
        · simp only [Fin.snoc_castSucc, mem_range]
          have := mem_range.mp (Fintype.mem_piFinset.mp hαr j)
          omega
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hαs, hadd]
    · intro β hβ
      obtain ⟨hβr, hβs⟩ := mem_filter.mp hβ
      rw [Fin.sum_univ_castSucc] at hβs
      refine mem_sigma.mpr ⟨mem_antidiagonal.mpr hβs, mem_filter.mpr ⟨?_, rfl⟩⟩
      refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_
      have hle : β i.castSucc ≤ ∑ j : Fin k, β j.castSucc :=
        Finset.single_le_sum (f := fun j : Fin k => β j.castSucc) (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp only; omega
    · intro p hp
      obtain ⟨hx, hα⟩ := mem_sigma.mp hp
      have hαs := (mem_filter.mp hα).2
      apply Sigma.ext
      · ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last, hαs]
      · refine heq_of_eq (funext fun i => ?_)
        simp [Fin.snoc_castSucc]
    · intro β _
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
    · intro p _
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

noncomputable def QPoly : Polynomial ℚ :=
  ∑ i ∈ range 13, Polynomial.C (pTerm i) * Polynomial.X ^ i

lemma QPoly_coeff (i : ℕ) (hi : i ≤ 12) : QPoly.coeff i = pTerm i := by
  unfold QPoly
  rw [Polynomial.finsetSum_coeff, sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hji]
  · intro h; exact (h (mem_range.mpr (by omega))).elim

lemma QPoly_pow_coeff (k n : ℕ) (hn : n ≤ 12) : (QPoly ^ k).coeff n = coeffP k n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one, coeffP]
  | succ k ih =>
    rw [pow_succ, Polynomial.coeff_mul, coeffP]
    refine sum_congr rfl fun x hx => ?_
    have hadd := mem_antidiagonal.mp hx
    rw [ih x.1 (by omega), QPoly_coeff x.2 (by omega)]

lemma HVal_recurrence {k n : ℕ} (hk : 12 ≤ k) (hn1 : 1 ≤ n) (hn2 : n ≤ 12) :
    (n : ℚ) * HVal k n =
      ∑ i ∈ range (n + 1),
        ((((k + 1) * i - n : ℕ) * (n.factorial / (i.factorial * (n - i).factorial)) *
          (2 * i).factorial : ℕ) : ℚ) * HVal k (n - i) := by
  have hderiv : QPoly * Polynomial.derivative (QPoly ^ k) =
      (k : Polynomial ℚ) * Polynomial.derivative QPoly * QPoly ^ k := by
    rw [Polynomial.derivative_pow]
    have hpow : QPoly * (QPoly ^ (k - 1)) = QPoly ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    calc
      QPoly * ((k : Polynomial ℚ) * QPoly ^ (k - 1) * Polynomial.derivative QPoly)
          = (k : Polynomial ℚ) * Polynomial.derivative QPoly * (QPoly * QPoly ^ (k - 1)) := by ring
      _ = _ := by rw [hpow]
  have hcoeff := congrArg (fun P : Polynomial ℚ => P.coeff (n - 1)) hderiv
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul] at hcoeff
  have hL : (∑ x ∈ antidiagonal (n - 1),
      QPoly.coeff x.1 * (Polynomial.derivative (QPoly ^ k)).coeff x.2) =
      (n : ℚ) * coeffP k n +
        ∑ i ∈ Icc 1 n, pTerm i * ((n - i : ℕ) : ℚ) * coeffP k (n - i) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => QPoly.coeff a * (Polynomial.derivative (QPoly ^ k)).coeff b)]
    rw [Nat.succ_eq_add_one, show n - 1 + 1 = n by omega]
    have hpt : ∀ i ∈ range n,
        QPoly.coeff i * (Polynomial.derivative (QPoly ^ k)).coeff (n - 1 - i) =
          pTerm i * ((n - i : ℕ) : ℚ) * coeffP k (n - i) := by
      intro i hi
      have hil : i < n := mem_range.mp hi
      rw [QPoly_coeff i (by omega), Polynomial.coeff_derivative]
      have heq : n - 1 - i + 1 = n - i := by omega
      rw [heq, QPoly_pow_coeff k (n - i) (by omega)]
      have hsub : ((n - 1 - i : ℕ) : ℚ) + 1 = ((n - i : ℕ) : ℚ) := by exact_mod_cast heq
      linear_combination pTerm i * coeffP k (n - i) * hsub
    rw [sum_congr rfl hpt]
    have hsplit : range n = insert 0 (Icc 1 (n - 1)) := by
      ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp)]
    have h0 : pTerm 0 * ((n - 0 : ℕ) : ℚ) * coeffP k (n - 0) = (n : ℚ) * coeffP k n := by
      simp [pTerm]
    rw [h0]
    congr 1
    have hsub : Icc 1 (n - 1) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (by omega)
    rw [← sum_subset hsub]
    intro i hi hni
    have hin : i = n := by simp only [mem_Icc] at hi hni; omega
    subst hin; simp
  have hR : (∑ x ∈ antidiagonal (n - 1),
      ((k : Polynomial ℚ) * Polynomial.derivative QPoly).coeff x.1 * (QPoly ^ k).coeff x.2) =
      ∑ i ∈ Icc 1 n, (k : ℚ) * (i : ℚ) * pTerm i * coeffP k (n - i) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((k : Polynomial ℚ) * Polynomial.derivative QPoly).coeff a * (QPoly ^ k).coeff b)]
    rw [Nat.succ_eq_add_one, show n - 1 + 1 = n by omega]
    refine sum_nbij' (fun a => a + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [mem_range] at ha; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi; simp only [mem_Icc] at hi; exact mem_range.mpr (by omega)
    · intro a _; omega
    · intro i hi; simp only [mem_Icc] at hi; omega
    · intro a ha
      have hal : a < n := mem_range.mp ha
      rw [show (k : Polynomial ℚ) = Polynomial.C (k : ℚ) by simp,
        Polynomial.coeff_C_mul, Polynomial.coeff_derivative, QPoly_coeff (a + 1) (by omega),
        QPoly_pow_coeff k (n - 1 - a) (by omega), show n - 1 - a = n - (a + 1) by omega]
      push_cast; ring
  rw [hL, hR] at hcoeff
  have hdiff : (n : ℚ) * coeffP k n =
      ∑ i ∈ Icc 1 n, (((k + 1) * i - n : ℕ) : ℚ) * pTerm i * coeffP k (n - i) := by
    have hsub : (n : ℚ) * coeffP k n =
        (∑ i ∈ Icc 1 n, (k : ℚ) * (i : ℚ) * pTerm i * coeffP k (n - i)) -
        (∑ i ∈ Icc 1 n, pTerm i * ((n - i : ℕ) : ℚ) * coeffP k (n - i)) := by linarith
    rw [hsub, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi1 := (mem_Icc.mp hi).1
    have hi2 := (mem_Icc.mp hi).2
    have hge : n ≤ (k + 1) * i := by nlinarith
    rw [Nat.cast_sub hge, Nat.cast_sub hi2]
    push_cast; ring
  have hmul := congrArg (fun x : ℚ => (n.factorial : ℚ) * x) hdiff
  rw [mul_left_comm, ← HVal, mul_sum] at hmul
  rw [hmul]
  have hsplit : range (n + 1) = insert 0 (Icc 1 n) := by
    ext i; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, sum_insert (by simp)]
  have hzero : ((((k + 1) * 0 - n : ℕ) * (n.factorial / ((0 : ℕ).factorial * (n - 0).factorial)) *
      (2 * 0).factorial : ℕ) : ℚ) * HVal k (n - 0) = 0 := by simp
  rw [hzero, zero_add]
  refine sum_congr rfl fun i hi => ?_
  have hi2 := (mem_Icc.mp hi).2
  rw [← Nat.choose_eq_factorial_div_factorial hi2]
  have hchoose : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi2
  have hfi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hfni : ((n - i).factorial : ℚ) ≠ 0 := by positivity
  unfold pTerm HVal
  push_cast
  rw [← hchoose]
  field_simp

lemma eq_HVal_of_ok {k : ℕ} (hk : 12 ≤ k) {g : ℕ → ℕ}
    (hok : g 0 = 1 ∧ ∀ j ∈ List.range 12,
      let n := j + 1
      n * g n = ((List.range (n + 1)).map fun i =>
        ((k + 1) * i - n) * (n.factorial / (i.factorial * (n - i).factorial)) *
          (2 * i).factorial * g (n - i)).sum) :
    ∀ n ≤ 12, (g n : ℚ) = HVal k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => rw [hok.1, HVal_zero]; norm_num
    | succ m =>
      have hm12 : m < 12 := by omega
      have hrec := hok.2 m (List.mem_range.mpr hm12)
      dsimp only at hrec
      have hrecQ : ((m + 1 : ℕ) : ℚ) * (g (m + 1) : ℚ) =
          ∑ i ∈ range (m + 1 + 1),
            ((((k + 1) * i - (m + 1) : ℕ) *
              ((m + 1).factorial / (i.factorial * (m + 1 - i).factorial)) *
              (2 * i).factorial : ℕ) : ℚ) * (g (m + 1 - i) : ℚ) := by
        have hcast := congrArg (fun x : ℕ => (x : ℚ)) hrec
        rw [Nat.cast_mul] at hcast
        rw [hcast, list_sum_range, Nat.cast_sum]
        refine sum_congr rfl fun i _ => by push_cast; rfl
      have hH := HVal_recurrence hk (by omega : 1 ≤ m + 1) hn
      have hsum : (∑ i ∈ range (m + 1 + 1),
          ((((k + 1) * i - (m + 1) : ℕ) *
            ((m + 1).factorial / (i.factorial * (m + 1 - i).factorial)) *
            (2 * i).factorial : ℕ) : ℚ) * (g (m + 1 - i) : ℚ)) =
          (∑ i ∈ range (m + 1 + 1),
          ((((k + 1) * i - (m + 1) : ℕ) *
            ((m + 1).factorial / (i.factorial * (m + 1 - i).factorial)) *
            (2 * i).factorial : ℕ) : ℚ) * HVal k (m + 1 - i)) := by
        refine sum_congr rfl fun i _ => ?_
        cases i with
        | zero => simp
        | succ j => rw [ih (m + 1 - (j + 1)) (by omega) (by omega)]
      have hmul_eq : ((m + 1 : ℕ) : ℚ) * (g (m + 1) : ℚ) = ((m + 1 : ℕ) : ℚ) * HVal k (m + 1) := by
        rw [hrecQ, hsum, ← hH]
      exact mul_left_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0) hmul_eq

/- Part 2: Elementary discrete simplex monomial limits -/

lemma sum_range_choose_eq (b N : ℕ) :
    ∑ j ∈ range (N + 1), j.choose b = (N + 1).choose (b + 1) := by
  induction N with
  | zero =>
    cases b with
    | zero => simp
    | succ b => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (N + 1), add_comm]

lemma sum_choose_conv (a b N : ℕ) :
    ∑ j ∈ range (N + 1), (N - j).choose a * j.choose b = (N + 1).choose (a + b + 1) := by
  induction N generalizing a b with
  | zero =>
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
    | succ a =>
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < a + 1 + b + 1)]
  | succ N ih =>
    cases a with
    | zero =>
      simp only [Nat.choose_zero_right, one_mul, zero_add]
      exact sum_range_choose_eq b (N + 1)
    | succ a =>
      rw [sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, zero_mul, add_zero]
      have hstep : ∀ j ∈ range (N + 1),
          (N + 1 - j).choose (a + 1) * j.choose b =
            (N - j).choose (a + 1) * j.choose b + (N - j).choose a * j.choose b := by
        intro j hj
        have hjl : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [show N + 1 - j = (N - j) + 1 by omega, Nat.choose_succ_succ, add_mul, add_comm]
      rw [sum_congr rfl hstep, sum_add_distrib, ih (a + 1) b, ih a b]
      rw [show a + 1 + b + 1 = (a + b + 1) + 1 by omega]
      rw [Nat.choose_succ_succ (N + 1), add_comm]

lemma abs_pow_sub_descFactorial_le (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M m : ℕ}, 1 ≤ M → m ≤ M →
      |(m : ℝ) ^ a - (m.descFactorial a : ℝ)| ≤ C * (M : ℝ) ^ a / (M : ℝ) := by
  induction a with
  | zero =>
    exact ⟨0, le_rfl, fun _ _ => by simp⟩
  | succ a ih =>
    obtain ⟨C, hC, hbound⟩ := ih
    refine ⟨C + (a : ℝ), by positivity, fun {M m} hM hmM => ?_⟩
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hmle : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
    by_cases hma : a ≤ m
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hma, pow_succ]
      have heq : (m : ℝ) ^ a * (m : ℝ) - ((m : ℝ) - (a : ℝ)) * (m.descFactorial a : ℝ) =
          (m : ℝ) * ((m : ℝ) ^ a - (m.descFactorial a : ℝ)) + (a : ℝ) * (m.descFactorial a : ℝ) := by
        ring
      rw [heq]
      have h1 : |(m : ℝ) * ((m : ℝ) ^ a - (m.descFactorial a : ℝ))| ≤ C * (M : ℝ) ^ (a + 1) / (M : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        calc
          (m : ℝ) * |(m : ℝ) ^ a - (m.descFactorial a : ℝ)|
              ≤ (M : ℝ) * (C * (M : ℝ) ^ a / (M : ℝ)) :=
                mul_le_mul hmle (hbound hM hmM) (abs_nonneg _) hMpos.le
          _ = C * (M : ℝ) ^ (a + 1) / (M : ℝ) := by
                rw [pow_succ]; field_simp
      have h2 : |(a : ℝ) * (m.descFactorial a : ℝ)| ≤ (a : ℝ) * (M : ℝ) ^ (a + 1) / (M : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        have hdf : (m.descFactorial a : ℝ) ≤ (m : ℝ) ^ a := by exact_mod_cast Nat.descFactorial_le_pow m a
        calc
          (a : ℝ) * (m.descFactorial a : ℝ) ≤ (a : ℝ) * (M : ℝ) ^ a :=
            mul_le_mul_of_nonneg_left (hdf.trans (pow_le_pow_left₀ (Nat.cast_nonneg m) hmle a)) (by positivity)
          _ = (a : ℝ) * (M : ℝ) ^ (a + 1) / (M : ℝ) := by rw [pow_succ]; field_simp
      calc
        _ ≤ |(m : ℝ) * ((m : ℝ) ^ a - (m.descFactorial a : ℝ))| +
              |(a : ℝ) * (m.descFactorial a : ℝ)| := abs_add_le _ _
        _ ≤ C * (M : ℝ) ^ (a + 1) / (M : ℝ) + (a : ℝ) * (M : ℝ) ^ (a + 1) / (M : ℝ) := add_le_add h1 h2
        _ = (C + (a : ℝ)) * (M : ℝ) ^ (a + 1) / (M : ℝ) := by ring
    · have hmlt : m < a := lt_of_not_ge hma
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m < a + 1), Nat.cast_zero, sub_zero,
        abs_of_nonneg (by positivity)]
      have hma' : (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmlt.le
      calc
        (m : ℝ) ^ (a + 1) = (m : ℝ) * (m : ℝ) ^ a := by rw [pow_succ']
        _ ≤ (a : ℝ) * (M : ℝ) ^ a :=
            mul_le_mul hma' (pow_le_pow_left₀ (Nat.cast_nonneg m) hmle a) (by positivity) (by positivity)
        _ ≤ (C + (a : ℝ)) * (M : ℝ) ^ a := by gcongr; linarith
        _ = (C + (a : ℝ)) * (M : ℝ) ^ (a + 1) / (M : ℝ) := by rw [pow_succ]; field_simp

lemma tendsto_choose_div_pow (d : ℕ) :
    Tendsto (fun N : ℕ => (((N + 1).choose d : ℕ) : ℝ) / (N : ℝ) ^ d)
      atTop (𝓝 (1 / (d.factorial : ℝ))) := by
  have hprod : Tendsto (fun N : ℕ => ∏ i ∈ range d, (((N + 1 - i : ℕ) : ℝ) / (N : ℝ)))
      atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∏ _i ∈ range d, (1 : ℝ) := by simp
    rw [h1]
    refine tendsto_finsetProd _ fun i _ => ?_
    have hi : Tendsto (fun N : ℕ => ((1 : ℝ) - (i : ℝ)) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ha := (tendsto_const_nhds (x := (1 : ℝ))).add hi
    rw [add_zero] at ha
    refine ha.congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega : i ≤ N + 1)]
    push_cast; field_simp; ring
  have hdesc : Tendsto (fun N : ℕ => (((N + 1).descFactorial d : ℕ) : ℝ) / (N : ℝ) ^ d)
      atTop (𝓝 1) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop d] with N _
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, prod_div_distrib, prod_const, card_range]
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  refine (hdesc.div_const (d.factorial : ℝ)).congr' ?_
  filter_upwards with N
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

lemma tendsto_beta_sum_1d (a b : ℕ) :
    Tendsto (fun N : ℕ =>
        (∑ j ∈ range (N + 1), ((N - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ b) / (N : ℝ) ^ (a + b + 1))
      atTop (𝓝 ((a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ))) := by
  obtain ⟨Ca, hCa, hba⟩ := abs_pow_sub_descFactorial_le a
  obtain ⟨Cb, hCb, hbb⟩ := abs_pow_sub_descFactorial_le b
  have hmain : Tendsto (fun N : ℕ =>
      (a.factorial : ℝ) * (b.factorial : ℝ) *
        ((((N + 1).choose (a + b + 1) : ℕ) : ℝ) / (N : ℝ) ^ (a + b + 1)))
      atTop (𝓝 ((a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ))) := by
    have h := (tendsto_choose_div_pow (a + b + 1)).const_mul ((a.factorial : ℝ) * (b.factorial : ℝ))
    simpa [div_eq_mul_inv] using h
  have herr : Tendsto (fun N : ℕ =>
      (∑ j ∈ range (N + 1), ((N - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ b) / (N : ℝ) ^ (a + b + 1) -
      (a.factorial : ℝ) * (b.factorial : ℝ) *
        ((((N + 1).choose (a + b + 1) : ℕ) : ℝ) / (N : ℝ) ^ (a + b + 1)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun N : ℕ => (Ca + Cb) * ((N + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2)
        atTop (𝓝 0) by
      have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        have hi : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have ha := (tendsto_const_nhds (x := (1 : ℝ))).add hi
        rw [add_zero] at ha
        refine ha.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h3 := (h1.mul h2).const_mul (Ca + Cb)
      rw [mul_zero, mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      field_simp)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hconv : (a.factorial : ℝ) * (b.factorial : ℝ) * (((N + 1).choose (a + b + 1) : ℕ) : ℝ) =
        ∑ j ∈ range (N + 1), (((N - j).descFactorial a : ℕ) : ℝ) * ((j.descFactorial b : ℕ) : ℝ) := by
      rw [← sum_choose_conv a b N, Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
    rw [Real.norm_eq_abs, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos (pow_pos hNpos _),
      hconv, ← sum_sub_distrib]
    have hsum_le : |∑ j ∈ range (N + 1),
        (((N - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ b -
          (((N - j).descFactorial a : ℕ) : ℝ) * ((j.descFactorial b : ℕ) : ℝ))| ≤
        ((N + 1 : ℕ) : ℝ) * ((Ca + Cb) * (N : ℝ) ^ (a + b) / (N : ℝ)) := by
      calc
        _ ≤ ∑ j ∈ range (N + 1),
            |((N - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ b -
              (((N - j).descFactorial a : ℕ) : ℝ) * ((j.descFactorial b : ℕ) : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ range (N + 1), ((Ca + Cb) * (N : ℝ) ^ (a + b) / (N : ℝ)) := by
            refine sum_le_sum fun j hj => ?_
            have hjl : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
            have heq : ((N - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ b -
                (((N - j).descFactorial a : ℕ) : ℝ) * ((j.descFactorial b : ℕ) : ℝ) =
                (((N - j : ℕ) : ℝ) ^ a - (((N - j).descFactorial a : ℕ) : ℝ)) * (j : ℝ) ^ b +
                (((N - j).descFactorial a : ℕ) : ℝ) * ((j : ℝ) ^ b - ((j.descFactorial b : ℕ) : ℝ)) := by
              ring
            rw [heq]
            have h1 : |(((N - j : ℕ) : ℝ) ^ a - (((N - j).descFactorial a : ℕ) : ℝ)) * (j : ℝ) ^ b| ≤
                Ca * (N : ℝ) ^ (a + b) / (N : ℝ) := by
              rw [abs_mul]
              rw [abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) ^ b by positivity)]
              calc
                _ ≤ (Ca * (N : ℝ) ^ a / (N : ℝ)) * (N : ℝ) ^ b :=
                  mul_le_mul (hba hN (Nat.sub_le N j))
                    (pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hjl) b) (by positivity) (by positivity)
                _ = Ca * (N : ℝ) ^ (a + b) / (N : ℝ) := by rw [pow_add]; ring
            have h2 : |(((N - j).descFactorial a : ℕ) : ℝ) * ((j : ℝ) ^ b - ((j.descFactorial b : ℕ) : ℝ))| ≤
                Cb * (N : ℝ) ^ (a + b) / (N : ℝ) := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have hdf : (((N - j).descFactorial a : ℕ) : ℝ) ≤ (N : ℝ) ^ a := by
                exact_mod_cast (Nat.descFactorial_le_pow (N - j) a).trans
                  (Nat.pow_le_pow_left (Nat.sub_le N j) a)
              calc
                _ ≤ (N : ℝ) ^ a * (Cb * (N : ℝ) ^ b / (N : ℝ)) :=
                  mul_le_mul hdf (hbb hN hjl) (abs_nonneg _) (by positivity)
                _ = Cb * (N : ℝ) ^ (a + b) / (N : ℝ) := by rw [pow_add]; ring
            calc
              _ ≤ |(((N - j : ℕ) : ℝ) ^ a - (((N - j).descFactorial a : ℕ) : ℝ)) * (j : ℝ) ^ b| +
                    |(((N - j).descFactorial a : ℕ) : ℝ) * ((j : ℝ) ^ b - ((j.descFactorial b : ℕ) : ℝ))| :=
                  abs_add_le _ _
              _ ≤ Ca * (N : ℝ) ^ (a + b) / (N : ℝ) + Cb * (N : ℝ) ^ (a + b) / (N : ℝ) := add_le_add h1 h2
              _ = _ := by ring
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    calc
      _ ≤ (((N + 1 : ℕ) : ℝ) * ((Ca + Cb) * (N : ℝ) ^ (a + b) / (N : ℝ))) / (N : ℝ) ^ (a + b + 1) :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (Ca + Cb) * ((N + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2 := by
        rw [pow_succ]; field_simp
  have hsum := herr.add hmain
  simpa only [zero_add, sub_add_cancel] using hsum

lemma tendsto_beta_weighted_1d {f : ℕ → ℝ} {c : ℝ} {d b : ℕ}
    (hf : Tendsto (fun M : ℕ => f M / (M : ℝ) ^ d) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ =>
        (∑ j ∈ range (N + 1), f (N - j) * (j : ℝ) ^ b) / (N : ℝ) ^ (d + b + 1))
      atTop (𝓝 (c * ((d.factorial : ℝ) * (b.factorial : ℝ) / ((d + b + 1).factorial : ℝ)))) := by
  have hmain := (tendsto_beta_sum_1d d b).const_mul c
  have hzero : Tendsto (fun N : ℕ =>
      (∑ j ∈ range (N + 1), (f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d) * (j : ℝ) ^ b) /
        (N : ℝ) ^ (d + b + 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hf (ε / 4) (by linarith)
    let B : ℝ := ∑ m ∈ range (M₀ + 1), |f m - c * (m : ℝ) ^ d|
    have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
    have htail : Tendsto (fun N : ℕ => B * (N : ℝ) ^ b / (N : ℝ) ^ (d + b + 1)) atTop (𝓝 0) := by
      have hi : Tendsto (fun N : ℕ => B / (N : ℝ) ^ (d + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by omega : d + 1 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      refine hi.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      rw [show d + b + 1 = (d + 1) + b by omega, pow_add]
      field_simp
      ring
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (by linarith)
    refine ⟨max (max M₀ N₁) 1, fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hNpos _)]
    have hsum_le : |∑ j ∈ range (N + 1), (f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d) * (j : ℝ) ^ b| ≤
        B * (N : ℝ) ^ b + (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) := by
      calc
        _ ≤ ∑ j ∈ range (N + 1), |(f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d) * (j : ℝ) ^ b| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ range (N + 1), |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| * (j : ℝ) ^ b := by
            refine sum_congr rfl fun j _ => ?_
            rw [abs_mul]
            rw [abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) ^ b by positivity)]
        _ = (∑ j ∈ (range (N + 1)).filter (fun j => N - j ≤ M₀),
              |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| * (j : ℝ) ^ b) +
            (∑ j ∈ (range (N + 1)).filter (fun j => ¬ N - j ≤ M₀),
              |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| * (j : ℝ) ^ b) :=
            (sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ B * (N : ℝ) ^ b + (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) := by
            apply add_le_add
            · calc
                _ ≤ ∑ j ∈ (range (N + 1)).filter (fun j => N - j ≤ M₀),
                      |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| * (N : ℝ) ^ b := by
                    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                    have hjl : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)
                    exact pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast hjl) b
                _ = (∑ j ∈ (range (N + 1)).filter (fun j => N - j ≤ M₀),
                      |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d|) * (N : ℝ) ^ b := (sum_mul ..).symm
                _ ≤ B * (N : ℝ) ^ b := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    have hinj : Set.InjOn (fun j => N - j)
                        (((range (N + 1)).filter (fun j => N - j ≤ M₀)) : Set ℕ) := by
                      intro j₁ hj₁ j₂ hj₂ he
                      dsimp only at he
                      have h1 : j₁ ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj₁).1)
                      have h2 : j₂ ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj₂).1)
                      omega
                    rw [← sum_image hinj (f := fun m => |f m - c * (m : ℝ) ^ d|)]
                    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
                    intro m hm
                    obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
                    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
            · calc
                _ ≤ ∑ _j ∈ (range (N + 1)).filter (fun j => ¬ N - j ≤ M₀),
                      (ε / 4) * (N : ℝ) ^ (d + b) := by
                    refine sum_le_sum fun j hj => ?_
                    have hjl : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)
                    have hmgt : M₀ < N - j := lt_of_not_ge (mem_filter.mp hj).2
                    have hmpos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - j)
                    have hdist : |f (N - j) / ((N - j : ℕ) : ℝ) ^ d - c| < ε / 4 := by
                      simpa [Real.dist_eq] using hM₀ (N - j) hmgt.le
                    have hdiff : |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| ≤
                        (ε / 4) * ((N - j : ℕ) : ℝ) ^ d := by
                      have heq := (abs_div (f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d)
                        (((N - j : ℕ) : ℝ) ^ d)).symm
                      rw [abs_of_pos (pow_pos hmpos d), sub_div,
                        mul_div_cancel_right₀ _ (pow_pos hmpos d).ne'] at heq
                      rw [← div_le_iff₀ (pow_pos hmpos d), heq]
                      exact hdist.le
                    calc
                      |f (N - j) - c * ((N - j : ℕ) : ℝ) ^ d| * (j : ℝ) ^ b
                          ≤ ((ε / 4) * ((N - j : ℕ) : ℝ) ^ d) * (j : ℝ) ^ b :=
                            mul_le_mul_of_nonneg_right hdiff (by positivity)
                      _ ≤ ((ε / 4) * (N : ℝ) ^ d) * (N : ℝ) ^ b := by
                            gcongr
                            exact_mod_cast Nat.sub_le N j
                      _ = (ε / 4) * (N : ℝ) ^ (d + b) := by rw [pow_add]; ring
                _ ≤ ∑ _j ∈ range (N + 1), (ε / 4) * (N : ℝ) ^ (d + b) :=
                    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
                _ = (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) := by
                    rw [sum_const, card_range, nsmul_eq_mul]; ring
    have hpart1 : B * (N : ℝ) ^ b / (N : ℝ) ^ (d + b + 1) < ε / 2 := by
      have h := hN₁ N hN1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hpart2 : (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) / (N : ℝ) ^ (d + b + 1) ≤ ε / 2 := by
      have hN1le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have h1 : 1 ≤ N := le_trans (le_max_right _ _) hN
        exact_mod_cast (by omega : N + 1 ≤ 2 * N)
      have heq : (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) / (N : ℝ) ^ (d + b + 1) =
          (ε / 4) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        rw [pow_succ]; field_simp
      rw [heq]
      have : ((N + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 := (div_le_iff₀ hNpos).mpr hN1le
      nlinarith
    calc
      _ ≤ (B * (N : ℝ) ^ b + (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b)) / (N : ℝ) ^ (d + b + 1) :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = B * (N : ℝ) ^ b / (N : ℝ) ^ (d + b + 1) +
          (ε / 4) * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (d + b) / (N : ℝ) ^ (d + b + 1) := add_div _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hpart1 hpart2
      _ = ε := by ring
  have hcomb := hzero.add hmain
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N _
  rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => by ring

def simplex (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => range (N + 1))).filter (fun x => ∑ i : Fin k, x i ≤ N)

lemma tendsto_simplex_monomial (k a : ℕ) (e : Fin k → ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ x ∈ simplex k N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a * ∏ i : Fin k, (x i : ℝ) ^ (e i)) /
        (N : ℝ) ^ (k + a + ∑ i, e i))
      atTop (𝓝 ((a.factorial : ℝ) * (∏ i : Fin k, ((e i).factorial : ℝ)) /
        (((k + a + ∑ i, e i).factorial : ℕ) : ℝ))) := by
  induction k generalizing a with
  | zero =>
    simp only [simplex, Finset.univ_eq_empty, sum_empty, prod_empty, Nat.sub_zero,
      mul_one, zero_add, add_zero]
    have hcard : ∀ N, (Fintype.piFinset (fun _ : Fin 0 => range (N + 1))).filter
        (fun _ => 0 ≤ N) = {Fin.elim0} := by
      intro N; ext x
      simp only [mem_filter, Fintype.mem_piFinset, mem_singleton, Nat.zero_le, and_true]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => Fin.elim0 i⟩
    simp_rw [hcard, sum_singleton]
    have hfac : (a.factorial : ℝ) / (a.factorial : ℝ) = 1 :=
      div_self (by positivity)
    rw [hfac]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (div_self (pow_pos (by exact_mod_cast hN : (0 : ℝ) < N) a).ne').symm
  | succ k ih =>
    let e' : Fin k → ℕ := fun i => e i.castSucc
    let b : ℕ := e (Fin.last k)
    let d : ℕ := k + a + ∑ i : Fin k, e' i
    let f : ℕ → ℝ := fun M =>
      ∑ x ∈ simplex k M, ((M - ∑ i, x i : ℕ) : ℝ) ^ a * ∏ i : Fin k, (x i : ℝ) ^ (e' i)
    have hih := ih a e'
    have hstep := tendsto_beta_weighted_1d (b := b) hih
    have hsum_eq : ∀ N : ℕ,
        (∑ x ∈ simplex (k + 1) N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a * ∏ i : Fin (k + 1), (x i : ℝ) ^ (e i)) =
          ∑ j ∈ range (N + 1), f (N - j) * (j : ℝ) ^ b := by
      intro N
      dsimp only [f]
      simp_rw [sum_mul]
      rw [← sum_sigma (range (N + 1)) (fun j => simplex k (N - j))
        (fun p => (((N - p.1 - ∑ i, p.2 i : ℕ) : ℝ) ^ a * ∏ i : Fin k, (p.2 i : ℝ) ^ (e' i)) * (p.1 : ℝ) ^ b)]
      symm
      refine sum_nbij'
        (fun p => Fin.snoc p.2 p.1)
        (fun x => ⟨x (Fin.last k), fun i => x i.castSucc⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hj, hx⟩ := mem_sigma.mp hp
        have hjl : p.1 ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
        obtain ⟨hxr, hxs⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun r => ?_) i
          · simp [Fin.snoc_last]; omega
          · simp only [Fin.snoc_castSucc, mem_range]
            have := mem_range.mp (Fintype.mem_piFinset.mp hxr r)
            omega
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          omega
      · intro x hx
        obtain ⟨hxr, hxs⟩ := mem_filter.mp hx
        rw [Fin.sum_univ_castSucc] at hxs
        refine mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_filter.mpr ⟨?_, by dsimp only; omega⟩⟩
        refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_
        have hle : x i.castSucc ≤ ∑ r : Fin k, x r.castSucc :=
          Finset.single_le_sum (f := fun r : Fin k => x r.castSucc) (fun _ _ => Nat.zero_le _) (mem_univ i)
        dsimp only; omega
      · intro p _
        apply Sigma.ext
        · simp [Fin.snoc_last]
        · refine heq_of_eq (funext fun i => ?_)
          simp [Fin.snoc_castSucc]
      · intro x _
        funext i
        refine Fin.lastCases ?_ (fun r => ?_) i
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      · intro p _
        rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.sub_add_eq, e', b]
        rw [Nat.sub_right_comm]
        ring
    have hdeg : d + b + 1 = k + 1 + a + ∑ i : Fin (k + 1), e i := by
      rw [Fin.sum_univ_castSucc]
      dsimp only [d, e', b]; omega
    have hlim : ((a.factorial : ℝ) * (∏ i : Fin k, ((e' i).factorial : ℝ)) / (d.factorial : ℝ)) *
        ((d.factorial : ℝ) * (b.factorial : ℝ) / ((d + b + 1).factorial : ℝ)) =
        (a.factorial : ℝ) * (∏ i : Fin (k + 1), ((e i).factorial : ℝ)) /
          (((k + 1 + a + ∑ i : Fin (k + 1), e i).factorial : ℕ) : ℝ) := by
      rw [Fin.prod_univ_castSucc, ← hdeg]
      have hdpos : (d.factorial : ℝ) ≠ 0 := by positivity
      dsimp only [e', b]
      field_simp
    rw [← hlim]
    refine hstep.congr' ?_
    filter_upwards with N
    rw [hsum_eq N, hdeg]

lemma sum_pow_eq_multinomial (k c : ℕ) (x : Fin k → ℝ) :
    (∑ i : Fin k, x i) ^ c =
      ∑ α ∈ (Fintype.piFinset (fun _ : Fin k => range (c + 1))).filter
        (fun α => ∑ i : Fin k, α i = c),
        ((c.factorial : ℝ) / ∏ i : Fin k, ((α i).factorial : ℝ)) * ∏ i : Fin k, (x i) ^ (α i) := by
  induction k generalizing c with
  | zero =>
    cases c with
    | zero => simp
    | succ c =>
      rw [Finset.univ_eq_empty, sum_empty, zero_pow (Nat.succ_ne_zero c)]
      symm
      apply Finset.sum_eq_zero
      intro α hα
      have := (mem_filter.mp hα).2
      simp at this
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, add_pow]
    have hsplit : (∑ m ∈ range (c + 1),
        (∑ i : Fin k, x i.castSucc) ^ m * (x (Fin.last k)) ^ (c - m) * (c.choose m : ℝ)) =
        ∑ m ∈ range (c + 1),
          ∑ α ∈ (Fintype.piFinset (fun _ : Fin k => range (m + 1))).filter
            (fun α => ∑ i : Fin k, α i = m),
            ((c.factorial : ℝ) / ((∏ i : Fin k, ((α i).factorial : ℝ)) * ((c - m).factorial : ℝ))) *
              ((∏ i : Fin k, (x i.castSucc) ^ (α i)) * (x (Fin.last k)) ^ (c - m)) := by
      refine sum_congr rfl fun m hm => ?_
      have hmc : m ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [ih m (fun i => x i.castSucc), sum_mul, sum_mul]
      refine sum_congr rfl fun α _ => ?_
      have hch : (c.choose m : ℝ) * (m.factorial : ℝ) * ((c - m).factorial : ℝ) = (c.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmc
      have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
      have hfcm : ((c - m).factorial : ℝ) ≠ 0 := by positivity
      have hfp : (∏ i : Fin k, ((α i).factorial : ℝ)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun i _ => by positivity
      rw [← hch]
      field_simp
    rw [hsplit, ← sum_sigma (range (c + 1)) (fun m =>
      (Fintype.piFinset (fun _ : Fin k => range (m + 1))).filter (fun α => ∑ i : Fin k, α i = m))
      (fun p => ((c.factorial : ℝ) / ((∏ i : Fin k, ((p.2 i).factorial : ℝ)) * ((c - p.1).factorial : ℝ))) *
        ((∏ i : Fin k, (x i.castSucc) ^ (p.2 i)) * (x (Fin.last k)) ^ (c - p.1)))]
    refine sum_nbij'
      (fun p => Fin.snoc p.2 (c - p.1))
      (fun β => ⟨∑ i : Fin k, β i.castSucc, fun i => β i.castSucc⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hm, hα⟩ := mem_sigma.mp hp
      have hmc : p.1 ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hm)
      obtain ⟨hαr, hαs⟩ := mem_filter.mp hα
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, mem_range]
          have := mem_range.mp (Fintype.mem_piFinset.mp hαr j)
          omega
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        omega
    · intro β hβ
      obtain ⟨hβr, hβs⟩ := mem_filter.mp hβ
      rw [Fin.sum_univ_castSucc] at hβs
      refine mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_filter.mpr ⟨?_, rfl⟩⟩
      refine Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_
      have hle : β i.castSucc ≤ ∑ j : Fin k, β j.castSucc :=
        Finset.single_le_sum (f := fun j : Fin k => β j.castSucc) (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp only; omega
    · intro p hp
      obtain ⟨hm, hα⟩ := mem_sigma.mp hp
      have hαs := (mem_filter.mp hα).2
      apply Sigma.ext
      · simp [Fin.snoc_castSucc, hαs]
      · refine heq_of_eq (funext fun i => ?_)
        simp [Fin.snoc_castSucc]
    · intro β hβ
      have hβs := (mem_filter.mp hβ).2
      rw [Fin.sum_univ_castSucc] at hβs
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; omega
      · simp [Fin.snoc_castSucc]
    · intro p _
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma tendsto_simplex_P1_P2 (k a c : ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ x ∈ simplex k N,
        ((N - ∑ i, x i : ℕ) : ℝ) ^ a * (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c) /
        (N : ℝ) ^ (k + a + 2 * c))
      atTop (𝓝 ((a.factorial : ℝ) * (HVal k c : ℝ) / (((k + a + 2 * c).factorial : ℕ) : ℝ))) := by
  let A := (Fintype.piFinset (fun _ : Fin k => range (c + 1))).filter
    (fun α => ∑ i : Fin k, α i = c)
  have hexp : ∀ N : ℕ,
      (∑ x ∈ simplex k N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a * (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c) /
        (N : ℝ) ^ (k + a + 2 * c) =
      ∑ α ∈ A, ((c.factorial : ℝ) / ∏ i : Fin k, ((α i).factorial : ℝ)) *
        ((∑ x ∈ simplex k N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a *
          ∏ i : Fin k, (x i : ℝ) ^ (2 * α i)) / (N : ℝ) ^ (k + a + 2 * c)) := by
    intro N
    have h1 : (∑ x ∈ simplex k N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a * (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c) =
        ∑ α ∈ A, ((c.factorial : ℝ) / ∏ i : Fin k, ((α i).factorial : ℝ)) *
          ∑ x ∈ simplex k N, ((N - ∑ i, x i : ℕ) : ℝ) ^ a *
            ∏ i : Fin k, (x i : ℝ) ^ (2 * α i) := by
      calc
        _ = ∑ x ∈ simplex k N, ∑ α ∈ A,
            ((c.factorial : ℝ) / ∏ i : Fin k, ((α i).factorial : ℝ)) *
              (((N - ∑ i, x i : ℕ) : ℝ) ^ a * ∏ i : Fin k, (x i : ℝ) ^ (2 * α i)) := by
            refine sum_congr rfl fun x _ => ?_
            rw [sum_pow_eq_multinomial k c (fun i => (x i : ℝ) ^ 2), mul_sum]
            refine sum_congr rfl fun α _ => ?_
            simp_rw [← pow_mul]
            ring
        _ = _ := by
            rw [sum_comm]
            exact sum_congr rfl fun α _ => (mul_sum ..).symm
    rw [h1, sum_div]
    refine sum_congr rfl fun α _ => by rw [mul_div_assoc]
  have hlim_eq : (a.factorial : ℝ) * (HVal k c : ℝ) / (((k + a + 2 * c).factorial : ℕ) : ℝ) =
      ∑ α ∈ A, ((c.factorial : ℝ) / ∏ i : Fin k, ((α i).factorial : ℝ)) *
        ((a.factorial : ℝ) * (∏ i : Fin k, (((2 * α i).factorial : ℕ) : ℝ)) /
          (((k + a + 2 * c).factorial : ℕ) : ℝ)) := by
    rw [HVal, coeffP_eq_multinomial, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum]
    rw [mul_sum, mul_sum, sum_div]
    refine sum_congr rfl fun α _ => ?_
    rw [Rat.cast_prod]
    simp only [pTerm, Rat.cast_div, Rat.cast_natCast, prod_div_distrib]
    ring
  rw [hlim_eq]
  simp_rw [hexp]
  refine tendsto_finsetSum A fun α hα => ?_
  have hsumα : ∑ i : Fin k, 2 * α i = 2 * c := by
    rw [← mul_sum, (mem_filter.mp hα).2]
  have hmon := tendsto_simplex_monomial k a (fun i => 2 * α i)
  rw [hsumα] at hmon
  exact hmon.const_mul _

lemma tendsto_simplex_P1_P2_weighted {f : ℕ → ℝ} {C : ℝ} {k d c : ℕ} (hd : 1 ≤ d)
    (hf : Tendsto (fun M : ℕ => f M / (M : ℝ) ^ d) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ =>
      (∑ x ∈ simplex k N, f (N - ∑ i, x i) * (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c) /
        (N : ℝ) ^ (k + d + 2 * c))
      atTop (𝓝 (C * ((d.factorial : ℝ) * (HVal k c : ℝ) / (((k + d + 2 * c).factorial : ℕ) : ℝ)))) := by
  have hmain := (tendsto_simplex_P1_P2 k d c).const_mul C
  have hzero : Tendsto (fun N : ℕ =>
      (∑ x ∈ simplex k N,
        (f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d) *
          (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c) / (N : ℝ) ^ (k + d + 2 * c)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := ((k : ℝ) ^ c + 1) * (2 : ℝ) ^ k
    have hKpos : 0 < K := by dsimp [K]; positivity
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hf (ε / (2 * K)) (by positivity)
    let B : ℝ := ∑ m ∈ range (M₀ + 1), |f m - C * (m : ℝ) ^ d|
    have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
    have htail : Tendsto (fun N : ℕ =>
        B * K * (1 / (N : ℝ) ^ d)) atTop (𝓝 0) := by
      have hi : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ d) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by omega : d ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa using hi.const_mul (B * K)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (by linarith)
    refine ⟨max (max M₀ N₁) 1, fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hNge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hNge1
    have hcard_le : ((simplex k N).card : ℝ) ≤ (2 : ℝ) ^ k * (N : ℝ) ^ k := by
      have h1 : (simplex k N).card ≤ (Fintype.piFinset (fun _ : Fin k => range (N + 1))).card :=
        card_le_card (filter_subset _ _)
      rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin] at h1
      have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * N)
      calc
        ((simplex k N).card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast h1
        _ ≤ (2 * (N : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hN2 k
        _ = (2 : ℝ) ^ k * (N : ℝ) ^ k := mul_pow _ _ _
    have hP2_le : ∀ x ∈ simplex k N,
        (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c ≤ ((k : ℝ) ^ c + 1) * (N : ℝ) ^ (2 * c) := by
      intro x hx
      have hxi : ∀ i : Fin k, (x i : ℝ) ≤ (N : ℝ) := by
        intro i
        have := mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
        exact_mod_cast Nat.lt_succ_iff.mp this
      have hsum : ∑ i : Fin k, (x i : ℝ) ^ 2 ≤ (k : ℝ) * (N : ℝ) ^ 2 := by
        calc
          _ ≤ ∑ _i : Fin k, (N : ℝ) ^ 2 := sum_le_sum fun i _ =>
                pow_le_pow_left₀ (Nat.cast_nonneg _) (hxi i) 2
          _ = (k : ℝ) * (N : ℝ) ^ 2 := by simp
      calc
        (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c ≤ ((k : ℝ) * (N : ℝ) ^ 2) ^ c :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hsum c
        _ = (k : ℝ) ^ c * (N : ℝ) ^ (2 * c) := by rw [mul_pow, ← pow_mul]
        _ ≤ ((k : ℝ) ^ c + 1) * (N : ℝ) ^ (2 * c) := by gcongr; linarith
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hNpos _)]
    have hsum_le : |∑ x ∈ simplex k N,
        (f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d) *
          (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c| ≤
        B * K * (N : ℝ) ^ (k + 2 * c) + (ε / 2) * (N : ℝ) ^ (k + d + 2 * c) := by
      calc
        _ ≤ ∑ x ∈ simplex k N,
            |f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d| *
              (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
            rw [abs_mul]
            rw [abs_of_nonneg (show 0 ≤ (∑ i : Fin k, (x i : ℝ) ^ 2) ^ c by
              exact pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) c)]
        _ ≤ ∑ _x ∈ simplex k N,
            ((B + (ε / (2 * K)) * (N : ℝ) ^ d) * (((k : ℝ) ^ c + 1) * (N : ℝ) ^ (2 * c))) := by
            refine sum_le_sum fun x hx => ?_
            have hcoeff : |f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d| ≤
                B + (ε / (2 * K)) * (N : ℝ) ^ d := by
              by_cases hm : N - ∑ i, x i ≤ M₀
              · have hleB : |f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d| ≤ B :=
                  Finset.single_le_sum (f := fun m => |f m - C * (m : ℝ) ^ d|)
                    (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hm))
                linarith [show (0 : ℝ) ≤ (ε / (2 * K)) * (N : ℝ) ^ d by positivity]
              · have hmgt : M₀ < N - ∑ i, x i := lt_of_not_ge hm
                have hmpos : (0 : ℝ) < ((N - ∑ i, x i : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : 0 < N - ∑ i, x i)
                have hdist : |f (N - ∑ i, x i) / ((N - ∑ i, x i : ℕ) : ℝ) ^ d - C| < ε / (2 * K) := by
                  simpa [Real.dist_eq] using hM₀ (N - ∑ i, x i) hmgt.le
                have hdiff : |f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d| ≤
                    (ε / (2 * K)) * ((N - ∑ i, x i : ℕ) : ℝ) ^ d := by
                  have heq := (abs_div (f (N - ∑ i, x i) - C * ((N - ∑ i, x i : ℕ) : ℝ) ^ d)
                    (((N - ∑ i, x i : ℕ) : ℝ) ^ d)).symm
                  rw [abs_of_pos (pow_pos hmpos d), sub_div,
                    mul_div_cancel_right₀ _ (pow_pos hmpos d).ne'] at heq
                  rw [← div_le_iff₀ (pow_pos hmpos d), heq]
                  exact hdist.le
                have hleN : ((N - ∑ i, x i : ℕ) : ℝ) ^ d ≤ (N : ℝ) ^ d :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N _) d
                calc
                  _ ≤ (ε / (2 * K)) * ((N - ∑ i, x i : ℕ) : ℝ) ^ d := hdiff
                  _ ≤ (ε / (2 * K)) * (N : ℝ) ^ d := mul_le_mul_of_nonneg_left hleN (by positivity)
                  _ ≤ B + (ε / (2 * K)) * (N : ℝ) ^ d := le_add_of_nonneg_left hB
            exact mul_le_mul hcoeff (hP2_le x hx)
              (pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) c) (by positivity)
        _ = ((simplex k N).card : ℝ) *
            ((B + (ε / (2 * K)) * (N : ℝ) ^ d) * (((k : ℝ) ^ c + 1) * (N : ℝ) ^ (2 * c))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ k * (N : ℝ) ^ k) *
            ((B + (ε / (2 * K)) * (N : ℝ) ^ d) * (((k : ℝ) ^ c + 1) * (N : ℝ) ^ (2 * c))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = B * K * (N : ℝ) ^ (k + 2 * c) + (ε / 2) * (N : ℝ) ^ (k + d + 2 * c) := by
            dsimp only [K]
            have hK0 : ((k : ℝ) ^ c + 1) * (2 : ℝ) ^ k ≠ 0 := by positivity
            rw [pow_add, pow_add, pow_add]
            field_simp
    have hpart1 : B * K * (N : ℝ) ^ (k + 2 * c) / (N : ℝ) ^ (k + d + 2 * c) < ε / 2 := by
      have h := hN₁ N hN1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      have heq : B * K * (N : ℝ) ^ (k + 2 * c) / (N : ℝ) ^ (k + d + 2 * c) =
          B * K * (1 / (N : ℝ) ^ d) := by
        rw [show k + d + 2 * c = (k + 2 * c) + d by omega, pow_add]
        field_simp
        ring
      rw [heq]; exact h
    have hpart2 : (ε / 2) * (N : ℝ) ^ (k + d + 2 * c) / (N : ℝ) ^ (k + d + 2 * c) = ε / 2 := by
      rw [mul_div_cancel_right₀ _ (pow_pos hNpos _).ne']
    calc
      _ ≤ (B * K * (N : ℝ) ^ (k + 2 * c) + (ε / 2) * (N : ℝ) ^ (k + d + 2 * c)) /
            (N : ℝ) ^ (k + d + 2 * c) := div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = B * K * (N : ℝ) ^ (k + 2 * c) / (N : ℝ) ^ (k + d + 2 * c) +
          (ε / 2) * (N : ℝ) ^ (k + d + 2 * c) / (N : ℝ) ^ (k + d + 2 * c) := add_div _ _ _
      _ < ε / 2 + ε / 2 := by linarith only [hpart1, hpart2]
      _ = ε := by ring
  have hcomb := hzero.add hmain
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N _
  rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => by ring

/- Part 3: Linking H3 certificate to discrete box moments of boxPoly -/

noncomputable def evalF (p : List (ℕ × ℕ × ℤ)) (N : ℕ) (x : Fin 105 → ℕ) : ℝ :=
  let s1 : ℕ := ∑ i : Fin 105, x i
  let s2 : ℕ := ∑ i : Fin 105, x i ^ 2
  (p.map fun ⟨a, c, coeff⟩ =>
    (coeff : ℝ) * (((N - s1 : ℕ) : ℝ) / (N : ℝ)) ^ a * ((s2 : ℝ) / ((N : ℝ) ^ 2)) ^ c).sum

noncomputable def boxPoly (p : List (ℕ × ℕ × ℤ)) (L : ℕ) (a : Fin 105 → Fin L) : ℝ :=
  if ∑ i : Fin 105, ((a i).val + 1) ≤ L then
    evalF p (L - 105) (fun i => (a i).val)
  else 0

lemma boxPoly_perm (p : List (ℕ × ℕ × ℤ)) (L : ℕ) (σ : Equiv.Perm (Fin 105))
    (a : Fin 105 → Fin L) : boxPoly p L (a ∘ σ) = boxPoly p L a := by
  unfold boxPoly evalF
  have hs0 : ∑ i : Fin 105, ((a (σ i)).val + 1) = ∑ i : Fin 105, ((a i).val + 1) :=
    Equiv.sum_comp σ (fun i => (a i).val + 1)
  have hs1 : ∑ i : Fin 105, (a (σ i)).val = ∑ i : Fin 105, (a i).val :=
    Equiv.sum_comp σ (fun i => (a i).val)
  have hs2 : ∑ i : Fin 105, (a (σ i)).val ^ 2 = ∑ i : Fin 105, (a i).val ^ 2 :=
    Equiv.sum_comp σ (fun i => (a i).val ^ 2)
  simp only [Function.comp_apply, hs0, hs1, hs2]

lemma sum_boxPoly_sq_eq_simplex (p : List (ℕ × ℕ × ℤ)) (N : ℕ) :
    (∑ a : Fin 105 → Fin (N + 105), (boxPoly p (N + 105) a) ^ 2) =
      ∑ x ∈ simplex 105 N, (evalF p N x) ^ 2 := by
  let L := N + 105
  have hL : 0 < L := by dsimp only [L]; omega
  let S : Finset (Fin 105 → Fin L) :=
    (univ : Finset (Fin 105 → Fin L)).filter (fun a => ∑ i : Fin 105, ((a i).val + 1) ≤ L)
  have hfilter : (∑ a : Fin 105 → Fin L, (boxPoly p L a) ^ 2) =
      ∑ a ∈ S, (evalF p N (fun i => (a i).val)) ^ 2 := by
    rw [← sum_subset (s₁ := S) (s₂ := univ) (filter_subset _ _)]
    · refine sum_congr rfl fun a ha => ?_
      simp only [boxPoly, if_pos (mem_filter.mp ha).2, L, Nat.add_sub_cancel]
    · intro a _ ha
      have hgt : ¬ ∑ i : Fin 105, ((a i).val + 1) ≤ L := fun h => ha (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp only [boxPoly, if_neg hgt, zero_pow (by decide : 2 ≠ 0)]
  rw [hfilter]
  refine sum_nbij'
    (fun a i => (a i).val)
    (fun x i => ⟨x i % L, Nat.mod_lt _ hL⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have hsum := (mem_filter.mp ha).2
    have hsum' : ∑ i : Fin 105, (a i).val ≤ N := by
      have : ∑ i : Fin 105, ((a i).val + 1) = (∑ i : Fin 105, (a i).val) + 105 := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin]; rfl
      dsimp only [L] at hsum; omega
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_, hsum'⟩
    have hle : (a i).val ≤ ∑ j : Fin 105, (a j).val :=
      single_le_sum (f := fun j : Fin 105 => (a j).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · intro x hx
    obtain ⟨_, hxs⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hxi : ∀ i : Fin 105, x i < L := fun i => by
      have hle : x i ≤ ∑ j : Fin 105, x j :=
        single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp only [L]; omega
    have heq : (∑ i : Fin 105, (x i % L + 1)) = (∑ i : Fin 105, x i) + 105 := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      exact congrArg (· + 105) (sum_congr rfl fun i _ => Nat.mod_eq_of_lt (hxi i))
    change ∑ i : Fin 105, (x i % L + 1) ≤ L
    rw [heq]; dsimp only [L]; omega
  · intro a _
    funext i
    apply Fin.ext
    exact Nat.mod_eq_of_lt (a i).isLt
  · intro x hx
    have hxs := (mem_filter.mp hx).2
    funext i
    have hxi : x i < L := by
      have hle : x i ≤ ∑ j : Fin 105, x j :=
        single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp only [L]; omega
    exact Nat.mod_eq_of_lt hxi
  · intro _ _; rfl

lemma sum_boxPoly_J0_eq_simplex (p : List (ℕ × ℕ × ℤ)) (N : ℕ) :
    let L := N + 105
    have hL : 0 < L := by omega
    (∑ a ∈ (univ : Finset (Fin 105 → Fin L)).filter (fun a => a ⟨0, by decide⟩ = ⟨0, hL⟩),
      (∑ j : Fin L, boxPoly p L (Function.update a ⟨0, by decide⟩ j)) ^ 2) =
      ∑ y ∈ simplex 104 N,
        (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1),
          evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2 := by
  intro L hL
  rw [show (⟨0, by decide⟩ : Fin 105) = 0 from rfl]
  let A : Finset (Fin 105 → Fin L) :=
    (univ : Finset (Fin 105 → Fin L)).filter (fun a => a 0 = ⟨0, hL⟩)
  let A_good : Finset (Fin 105 → Fin L) :=
    A.filter (fun a => ∑ i : Fin 104, (a i.succ).val ≤ N)
  have hdrop : (∑ a ∈ A, (∑ j : Fin L, boxPoly p L (Function.update a 0 j)) ^ 2) =
      ∑ a ∈ A_good, (∑ j : Fin L, boxPoly p L (Function.update a 0 j)) ^ 2 := by
    rw [← sum_subset (s₁ := A_good) (s₂ := A) (filter_subset _ _)]
    intro a ha hna
    have hgt : N < ∑ i : Fin 104, (a i.succ).val := by
      by_contra hle; exact hna (mem_filter.mpr ⟨ha, not_lt.mp hle⟩)
    have hzero : ∀ j : Fin L, boxPoly p L (Function.update a 0 j) = 0 := by
      intro j
      unfold boxPoly
      rw [if_neg]
      rw [Fin.sum_univ_succ]
      have hsucc : ∑ i : Fin 104, ((Function.update a 0 j i.succ).val + 1) =
          (∑ i : Fin 104, (a i.succ).val) + 104 := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        exact congrArg (· + 104) (sum_congr rfl fun i _ => by rw [Function.update_of_ne (Fin.succ_ne_zero i)])
      rw [hsucc]
      dsimp only [L]; omega
    simp only [hzero, sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [hdrop]
  refine sum_nbij'
    (fun a i => (a i.succ).val)
    (fun y => Fin.cons (α := fun _ => Fin L) ⟨0, hL⟩ (fun i => ⟨y i % L, Nat.mod_lt _ hL⟩))
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have hsum := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_, hsum⟩
    have hle : (a i.succ).val ≤ ∑ r : Fin 104, (a r.succ).val :=
      single_le_sum (f := fun r : Fin 104 => (a r.succ).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · intro y hy
    have hys := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Fin.cons_zero _ _⟩, ?_⟩
    have heq : ∑ i : Fin 104, (y i % L) = ∑ i : Fin 104, y i := by
      refine sum_congr rfl fun i _ => Nat.mod_eq_of_lt ?_
      have hle : y i ≤ ∑ r : Fin 104, y r :=
        single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp only [L]; omega
    simpa only [Fin.cons_succ, heq] using hys
  · intro a ha
    have ha0 := (mem_filter.mp (mem_filter.mp ha).1).2
    funext i
    refine Fin.cases ?_ (fun r => ?_) i
    · rw [Fin.cons_zero]; exact ha0.symm
    · apply Fin.ext
      rw [Fin.cons_succ]
      exact Nat.mod_eq_of_lt (a r.succ).isLt
  · intro y hy
    have hys := (mem_filter.mp hy).2
    funext i
    have hle : y i ≤ ∑ r : Fin 104, y r :=
      single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [Fin.cons_succ]
    exact Nat.mod_eq_of_lt (by dsimp only [L]; omega : y i < L)
  · intro a ha
    have hys := (mem_filter.mp ha).2
    refine congrArg (· ^ 2) ?_
    let y : Fin 104 → ℕ := fun i => (a i.succ).val
    let U := N - ∑ i : Fin 104, y i
    let J_good : Finset (Fin L) := (univ : Finset (Fin L)).filter (fun j => j.val ≤ U)
    have hsum_inner : (∑ j : Fin L, boxPoly p L (Function.update a 0 j)) =
        ∑ j ∈ J_good, evalF p N (Fin.cons (α := fun _ => ℕ) j.val y) := by
      rw [← sum_subset (s₁ := J_good) (s₂ := univ) (filter_subset _ _)]
      · refine sum_congr rfl fun j hj => ?_
        have hjU : j.val ≤ U := (mem_filter.mp hj).2
        have hcond : ∑ i : Fin 105, ((Function.update a 0 j i).val + 1) ≤ L := by
          rw [Fin.sum_univ_succ]
          simp only [Function.update_self]
          have htail : ∑ i : Fin 104, ((Function.update a 0 j i.succ).val + 1) =
              (∑ i : Fin 104, y i) + 104 := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            exact congrArg (· + 104) (sum_congr rfl fun i _ => by rw [Function.update_of_ne (Fin.succ_ne_zero i)])
          rw [htail]; dsimp only [L, U, y] at *; omega
        unfold boxPoly
        rw [if_pos hcond, show L - 105 = N by dsimp only [L]; omega]
        congr 1
        funext i
        refine Fin.cases ?_ (fun r => ?_) i
        · rw [Fin.cons_zero, Function.update_self]
        · rw [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero r)]
      · intro j _ hnj
        have hjgt : U < j.val := by by_contra hle; exact hnj (mem_filter.mpr ⟨mem_univ _, not_lt.mp hle⟩)
        unfold boxPoly
        rw [if_neg]
        rw [Fin.sum_univ_succ]
        simp only [Function.update_self]
        have htail : ∑ i : Fin 104, ((Function.update a 0 j i.succ).val + 1) =
            (∑ i : Fin 104, y i) + 104 := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          exact congrArg (· + 104) (sum_congr rfl fun i _ => by rw [Function.update_of_ne (Fin.succ_ne_zero i)])
        rw [htail]; dsimp only [L, U, y] at *; omega
    rw [hsum_inner]
    refine sum_nbij'
      (fun j => j.val)
      (fun m => ⟨m % L, Nat.mod_lt _ hL⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
    · intro m hm
      have hmU : m ≤ U := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hmL : m < L := by dsimp only [L, U] at *; omega
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [Nat.mod_eq_of_lt hmL] using hmU⟩
    · intro j _; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
    · intro m hm
      have hmU : m ≤ U := Nat.lt_succ_iff.mp (mem_range.mp hm)
      exact Nat.mod_eq_of_lt (by dsimp only [L, U] at *; omega)
    · intro _ _; rfl

lemma list_sum_mul_list_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum ^ 2 = (l.map fun x => (l.map fun y => f x * f y).sum).sum := by
  rw [pow_two]
  induction l with
  | nil => simp
  | cons a t ih =>
    have hmul : ∀ (s : List α) (c : ℝ), c * (s.map f).sum = (s.map fun y => c * f y).sum := by
      intro s c; induction s with
      | nil => simp
      | cons b s' ihs => simp [mul_add, ihs]
    have hmulr : ∀ (s : List α) (c : ℝ), (s.map f).sum * c = (s.map fun y => f y * c).sum := by
      intro s c; induction s with
      | nil => simp
      | cons b s' ihs => simp [add_mul, ihs]
    simp only [List.map_cons, List.sum_cons, add_mul, mul_add]
    rw [ih, hmul, hmulr]
    have hadd : ∀ (s : List α),
        (s.map fun x => f x * f a + (t.map fun y => f x * f y).sum).sum =
        (s.map fun x => f x * f a).sum + (s.map fun x => (t.map fun y => f x * f y).sum).sum := by
      intro s; induction s with
      | nil => simp
      | cons b s' ihs => simp only [List.map_cons, List.sum_cons, ihs]; ring
    rw [hadd]
    ring

lemma list_sum_finset_sum {α β : Type*} (s : Finset β) (l : List α) (f : β → α → ℝ) :
    (∑ x ∈ s, (l.map (f x)).sum) = (l.map fun a => ∑ x ∈ s, f x a).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

lemma list_sum_div {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum / c = (l.map fun a => f a / c).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

lemma tendsto_list_sum {α : Type*} (l : List α) (f : α → ℕ → ℝ) (L : α → ℝ)
    (h : ∀ a ∈ l, Tendsto (f a) atTop (𝓝 (L a))) :
    Tendsto (fun N => (l.map fun a => f a N).sum) atTop (𝓝 (l.map L).sum) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma tendsto_I_box (p : List (ℕ × ℕ × ℤ))
    (hp : ∀ z ∈ p, z.1 + 2 * z.2.1 ≤ 28 ∧ z.2.1 ≤ 6)
    {h : ℕ → ℕ} (hh : ∀ n ≤ 12, (h n : ℚ) = HVal 105 n) :
    let t0 : ℤ := (p.map fun ⟨a, c, x⟩ => (p.map fun ⟨u, d, y⟩ =>
      let n := 105 + a + u + 2 * c + 2 * d
      let z := (a + u).factorial * h (c + d)
      x * y * (↑(z * ((162 : ℕ).factorial / n.factorial)) : ℤ)).sum).sum
    Tendsto (fun N : ℕ =>
      (∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) / (N : ℝ) ^ 105)
      atTop (𝓝 ((t0 : ℝ) / ((162 : ℕ).factorial : ℝ))) := by
  intro t0
  have hcast : (t0 : ℝ) / ((162 : ℕ).factorial : ℝ) =
      (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) * (((z1.1 + z2.1).factorial : ℝ) * (HVal 105 (z1.2.1 + z2.2.1) : ℝ) /
          (((105 + z1.1 + z2.1 + 2 * z1.2.1 + 2 * z2.2.1).factorial : ℕ) : ℝ))).sum).sum := by
    have hmap : ∀ (l : List (ℕ × ℕ × ℤ)) (g : ℕ × ℕ × ℤ → ℤ),
        (((l.map g).sum : ℤ) : ℝ) = (l.map fun z => (g z : ℝ)).sum := by
      intro l g; induction l with
      | nil => simp
      | cons hd tl ih => simp [ih]
    dsimp only [t0]
    rw [hmap, list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun ⟨a, c, x⟩ hx => ?_)
    rw [hmap, list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun ⟨u, d, y⟩ hy => ?_)
    have hxa := hp _ hx
    have hyb := hp _ hy
    dsimp only at hxa hyb
    have hle162 : 105 + a + u + 2 * c + 2 * d ≤ 162 := by omega
    have hcd12 : c + d ≤ 12 := by omega
    have hdvd := Nat.factorial_dvd_factorial hle162
    have hdiv : (((162 : ℕ).factorial / (105 + a + u + 2 * c + 2 * d).factorial : ℕ) : ℝ) =
        ((162 : ℕ).factorial : ℝ) / (((105 + a + u + 2 * c + 2 * d).factorial : ℕ) : ℝ) := by
      rw [Nat.cast_div hdvd (by positivity)]
    have hh' : ((h (c + d) : ℕ) : ℝ) = (HVal 105 (c + d) : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (hh (c + d) hcd12)
      simpa using this
    dsimp only
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, hdiv, hh']
    have hf162 : ((162 : ℕ).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hcast]
  have hterm : Tendsto (fun N : ℕ =>
      (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) *
          ((∑ z ∈ simplex 105 N,
            ((N - ∑ i, z i : ℕ) : ℝ) ^ (z1.1 + z2.1) * (∑ i : Fin 105, (z i : ℝ) ^ 2) ^ (z1.2.1 + z2.2.1)) /
            (N : ℝ) ^ (105 + (z1.1 + z2.1) + 2 * (z1.2.1 + z2.2.1)))).sum).sum)
      atTop (𝓝 (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) * (((z1.1 + z2.1).factorial : ℝ) * (HVal 105 (z1.2.1 + z2.2.1) : ℝ) /
          (((105 + z1.1 + z2.1 + 2 * z1.2.1 + 2 * z2.2.1).factorial : ℕ) : ℝ))).sum).sum) := by
    refine tendsto_list_sum p _ _ fun ⟨a, c, x⟩ _ => ?_
    refine tendsto_list_sum p _ _ fun ⟨u, d, y⟩ _ => ?_
    have hlim := (tendsto_simplex_P1_P2 105 (a + u) (c + d)).const_mul ((x : ℝ) * (y : ℝ))
    have hdeg : 105 + (a + u) + 2 * (c + d) = 105 + a + u + 2 * c + 2 * d := by omega
    simpa only [hdeg] using hlim
  refine hterm.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  simp_rw [evalF, list_sum_mul_list_sum, list_sum_finset_sum, list_sum_div]
  refine congrArg List.sum (List.map_congr_left fun ⟨a, c, x⟩ _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun ⟨u, d, y⟩ _ => ?_)
  dsimp only
  have hpt : ∀ z ∈ simplex 105 N,
      (x : ℝ) * (((N - ∑ i, z i : ℕ) : ℝ) / (N : ℝ)) ^ a * ((((∑ i : Fin 105, z i ^ 2 : ℕ) : ℝ)) / (N : ℝ) ^ 2) ^ c *
        ((y : ℝ) * (((N - ∑ i, z i : ℕ) : ℝ) / (N : ℝ)) ^ u * ((((∑ i : Fin 105, z i ^ 2 : ℕ) : ℝ)) / (N : ℝ) ^ 2) ^ d) =
      ((x : ℝ) * (y : ℝ) / (N : ℝ) ^ (a + u + 2 * (c + d))) *
        (((N - ∑ i, z i : ℕ) : ℝ) ^ (a + u) * (∑ i : Fin 105, (z i : ℝ) ^ 2) ^ (c + d)) := by
    intro z _
    have hsq : ((∑ i : Fin 105, z i ^ 2 : ℕ) : ℝ) = ∑ i : Fin 105, (z i : ℝ) ^ 2 := by
      rw [Nat.cast_sum]; exact sum_congr rfl fun i _ => Nat.cast_pow (z i) 2
    rw [hsq]
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    rw [div_pow, div_pow, div_pow, div_pow, ← pow_mul (N : ℝ) 2 c, ← pow_mul (N : ℝ) 2 d,
      show a + u + 2 * (c + d) = a + u + (2 * c + 2 * d) by omega,
      pow_add (N : ℝ), pow_add (N : ℝ), pow_add (N : ℝ),
      pow_add (((N - ∑ i, z i : ℕ) : ℝ)), pow_add (∑ i : Fin 105, (z i : ℝ) ^ 2)]
    generalize ((N - ∑ i, z i : ℕ) : ℝ) ^ a = A1
    generalize ((N - ∑ i, z i : ℕ) : ℝ) ^ u = A2
    generalize (∑ i : Fin 105, (z i : ℝ) ^ 2) ^ c = B1
    generalize (∑ i : Fin 105, (z i : ℝ) ^ 2) ^ d = B2
    have hNa : (N : ℝ) ^ a ≠ 0 := pow_ne_zero a hN0
    have hNu : (N : ℝ) ^ u ≠ 0 := pow_ne_zero u hN0
    have hNc : (N : ℝ) ^ (2 * c) ≠ 0 := pow_ne_zero (2 * c) hN0
    have hNd : (N : ℝ) ^ (2 * d) ≠ 0 := pow_ne_zero (2 * d) hN0
    field_simp [hNa, hNu, hNc, hNd]
  rw [sum_congr rfl hpt, ← mul_sum]
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [show 105 + (a + u) + 2 * (c + d) = 105 + (a + u + 2 * (c + d)) by omega, pow_add (N : ℝ)]
  generalize ∑ z ∈ simplex 105 N, ((N - ∑ i, z i : ℕ) : ℝ) ^ (a + u) * (∑ i : Fin 105, (z i : ℝ) ^ 2) ^ (c + d) = Sval
  have hN105 : (N : ℝ) ^ 105 ≠ 0 := pow_ne_zero 105 hN0
  have hNdeg : (N : ℝ) ^ (a + u + 2 * (c + d)) ≠ 0 := pow_ne_zero _ hN0
  field_simp [hN105, hNdeg]

lemma tendsto_J0_box (p : List (ℕ × ℕ × ℤ))
    (hp : ∀ z ∈ p, z.1 + 2 * z.2.1 ≤ 28 ∧ z.2.1 ≤ 6)
    {g : ℕ → ℕ} (hg : ∀ n ≤ 12, (g n : ℚ) = HVal 104 n) :
    let f := Nat.factorial
    let s := fun n (u : ℕ → ℕ) => ((List.range (n + 1)).map u).sum
    let b := fun n r => f n / (f r * f (n - r))
    let t1 : ℤ := (p.map fun ⟨a, c, x⟩ => (p.map fun ⟨u, d, y⟩ =>
      let n := 105 + a + u + 2 * c + 2 * d
      let z := f a * f u * (s c fun r => s d fun l =>
        let A := 2 * (c - r)
        let B := 2 * (d - l)
        b c r * b d l * f A * f B * b (a + u + A + B + 2) (a + A + 1) * g (r + l))
      x * y * (↑(z * (f 162 / f (n + 1))) : ℤ)).sum).sum
    Tendsto (fun N : ℕ =>
      (∑ y ∈ simplex 104 N,
        (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) /
        (N : ℝ) ^ 106)
      atTop (𝓝 ((t1 : ℝ) / ((162 : ℕ).factorial : ℝ))) := by
  intro f s b t1
  let betaSum : ℕ → ℕ → ℕ → ℝ := fun a A U =>
    ∑ j ∈ range (U + 1), ((U - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ A
  let prodBeta : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a A u B U =>
    betaSum a A U * betaSum u B U
  have hprodBeta_lim : ∀ a A u B : ℕ,
      Tendsto (fun U : ℕ => prodBeta a A u B U / (U : ℝ) ^ (a + u + A + B + 2))
        atTop (𝓝 (((a.factorial : ℝ) * (A.factorial : ℝ) / ((a + A + 1).factorial : ℝ)) *
          ((u.factorial : ℝ) * (B.factorial : ℝ) / ((u + B + 1).factorial : ℝ)))) := by
    intro a A u B
    have h1 := tendsto_beta_sum_1d a A
    have h2 := tendsto_beta_sum_1d u B
    refine (h1.mul h2).congr' ?_
    filter_upwards with U
    dsimp only [prodBeta]
    rw [div_mul_div_comm, ← pow_add, show (a + A + 1) + (u + B + 1) = a + u + A + B + 2 by omega]
  have hcast : (t1 : ℝ) / ((162 : ℕ).factorial : ℝ) =
      (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) *
          ∑ r ∈ range (z1.2.1 + 1), ∑ l ∈ range (z2.2.1 + 1),
            (z1.2.1.choose r : ℝ) * (z2.2.1.choose l : ℝ) *
            ((((z1.1.factorial : ℝ) * ((2 * (z1.2.1 - r)).factorial : ℝ) /
                ((z1.1 + 2 * (z1.2.1 - r) + 1).factorial : ℝ)) *
              ((z2.1.factorial : ℝ) * ((2 * (z2.2.1 - l)).factorial : ℝ) /
                ((z2.1 + 2 * (z2.2.1 - l) + 1).factorial : ℝ))) *
              (((z1.1 + z2.1 + 2 * (z1.2.1 - r) + 2 * (z2.2.1 - l) + 2).factorial : ℝ) *
                (HVal 104 (r + l) : ℝ) /
                (((104 + (z1.1 + z2.1 + 2 * (z1.2.1 - r) + 2 * (z2.2.1 - l) + 2) + 2 * (r + l)).factorial : ℕ) : ℝ)))).sum).sum := by
    have hmap : ∀ (l : List (ℕ × ℕ × ℤ)) (fn : ℕ × ℕ × ℤ → ℤ),
        (((l.map fn).sum : ℤ) : ℝ) = (l.map fun z => (fn z : ℝ)).sum := by
      intro l fn; induction l with
      | nil => simp
      | cons hd tl ih => simp [ih]
    dsimp only [t1]
    rw [hmap, list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun ⟨a, c, x⟩ hx => ?_)
    rw [hmap, list_sum_div]
    refine congrArg List.sum (List.map_congr_left fun ⟨u, d, y⟩ hy => ?_)
    have hxa := hp _ hx
    have hyb := hp _ hy
    dsimp only at hxa hyb ⊢
    have hle162 : 105 + a + u + 2 * c + 2 * d + 1 ≤ 162 := by omega
    have hdvd := Nat.factorial_dvd_factorial hle162
    have hdiv : (((162 : ℕ).factorial / (105 + a + u + 2 * c + 2 * d + 1).factorial : ℕ) : ℝ) =
        ((162 : ℕ).factorial : ℝ) / (((105 + a + u + 2 * c + 2 * d + 1).factorial : ℕ) : ℝ) := by
      rw [Nat.cast_div hdvd (by positivity)]
    have hs_eq : ∀ n (fn : ℕ → ℕ), (s n fn : ℝ) = ∑ i ∈ range (n + 1), (fn i : ℝ) := by
      intro n fn; dsimp only [s]; rw [list_sum_range, Nat.cast_sum]
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    change (x : ℝ) * (y : ℝ) *
        ((f a : ℝ) * (f u : ℝ) * (s c _ : ℝ) *
          (((162 : ℕ).factorial / (105 + a + u + 2 * c + 2 * d + 1).factorial : ℕ) : ℝ)) /
        ((162 : ℕ).factorial : ℝ) = _
    rw [hdiv, hs_eq]
    simp_rw [hs_eq]
    rw [mul_div_assoc ((x : ℝ) * (y : ℝ))]
    refine congrArg (((x : ℝ) * (y : ℝ)) * ·) ?_
    rw [mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun r hr => ?_
    have hrc : r ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun l hl => ?_
    have hld : l ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have hrl12 : r + l ≤ 12 := by omega
    have hg' : ((g (r + l) : ℕ) : ℝ) = (HVal 104 (r + l) : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (hg (r + l) hrl12)
      simpa using this
    let A := 2 * (c - r)
    let B := 2 * (d - l)
    have hb_c : b c r = c.choose r := (Nat.choose_eq_factorial_div_factorial hrc).symm
    have hb_d : b d l = d.choose l := (Nat.choose_eq_factorial_div_factorial hld).symm
    have hle_ab : a + A + 1 ≤ a + u + A + B + 2 := by omega
    have hb_ab : b (a + u + A + B + 2) (a + A + 1) = (a + u + A + B + 2).choose (a + A + 1) :=
      (Nat.choose_eq_factorial_div_factorial hle_ab).symm
    have hch_ab : ((a + u + A + B + 2).choose (a + A + 1) : ℝ) *
        ((a + A + 1).factorial : ℝ) * ((u + B + 1).factorial : ℝ) =
        ((a + u + A + B + 2).factorial : ℝ) := by
      have hsub : a + u + A + B + 2 - (a + A + 1) = u + B + 1 := by omega
      rw [← hsub]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle_ab
    have hdeg_eq : 104 + (a + u + A + B + 2) + 2 * (r + l) = 105 + a + u + 2 * c + 2 * d + 1 := by
      dsimp only [A, B]; omega
    push_cast
    rw [hb_c, hb_d, hb_ab, hg', hdeg_eq]
    have hf162 : ((162 : ℕ).factorial : ℝ) ≠ 0 := by positivity
    have hf1 : ((a + A + 1).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((u + B + 1).factorial : ℝ) ≠ 0 := by positivity
    have hfn : (((105 + a + u + 2 * c + 2 * d + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [f]
    rw [← hch_ab]
    field_simp
    rfl
  rw [hcast]
  have hterm : Tendsto (fun N : ℕ =>
      (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) *
          ∑ r ∈ range (z1.2.1 + 1), ∑ l ∈ range (z2.2.1 + 1),
            (z1.2.1.choose r : ℝ) * (z2.2.1.choose l : ℝ) *
            ((∑ z ∈ simplex 104 N,
              prodBeta z1.1 (2 * (z1.2.1 - r)) z2.1 (2 * (z2.2.1 - l)) (N - ∑ i, z i) *
                (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ (r + l)) /
              (N : ℝ) ^ (104 + (z1.1 + z2.1 + 2 * (z1.2.1 - r) + 2 * (z2.2.1 - l) + 2) + 2 * (r + l)))).sum).sum)
      atTop (𝓝 (p.map fun (z1 : ℕ × ℕ × ℤ) => (p.map fun (z2 : ℕ × ℕ × ℤ) =>
        (z1.2.2 : ℝ) * (z2.2.2 : ℝ) *
          ∑ r ∈ range (z1.2.1 + 1), ∑ l ∈ range (z2.2.1 + 1),
            (z1.2.1.choose r : ℝ) * (z2.2.1.choose l : ℝ) *
            ((((z1.1.factorial : ℝ) * ((2 * (z1.2.1 - r)).factorial : ℝ) /
                ((z1.1 + 2 * (z1.2.1 - r) + 1).factorial : ℝ)) *
              ((z2.1.factorial : ℝ) * ((2 * (z2.2.1 - l)).factorial : ℝ) /
                ((z2.1 + 2 * (z2.2.1 - l) + 1).factorial : ℝ))) *
              (((z1.1 + z2.1 + 2 * (z1.2.1 - r) + 2 * (z2.2.1 - l) + 2).factorial : ℝ) *
                (HVal 104 (r + l) : ℝ) /
                (((104 + (z1.1 + z2.1 + 2 * (z1.2.1 - r) + 2 * (z2.2.1 - l) + 2) + 2 * (r + l)).factorial : ℕ) : ℝ)))).sum).sum) := by
    refine tendsto_list_sum p _ _ fun ⟨a, c, x⟩ _ => ?_
    refine tendsto_list_sum p _ _ fun ⟨u, d, y⟩ _ => ?_
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun l _ => ?_)
    refine Tendsto.const_mul _ ?_
    exact tendsto_simplex_P1_P2_weighted (by omega : 1 ≤ a + u + 2 * (c - r) + 2 * (d - l) + 2)
      (hprodBeta_lim a (2 * (c - r)) u (2 * (d - l)))
  refine hterm.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hinner : ∀ z ∈ simplex 104 N,
      (∑ j ∈ range (N - (∑ i : Fin 104, z i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j z)) =
        (p.map fun ⟨a, c, x⟩ =>
          ((x : ℝ) / (N : ℝ) ^ (a + 2 * c)) *
            ∑ r ∈ range (c + 1), (c.choose r : ℝ) *
              (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ r *
              betaSum a (2 * (c - r)) (N - ∑ i : Fin 104, z i)).sum := by
    intro z hz
    have hzs := (mem_filter.mp hz).2
    let U := N - ∑ i : Fin 104, z i
    let S2 : ℝ := ∑ i : Fin 104, (z i : ℝ) ^ 2
    simp_rw [evalF]
    rw [list_sum_finset_sum]
    refine congrArg List.sum (List.map_congr_left fun ⟨a, c, x⟩ _ => ?_)
    have hpt : ∀ j ∈ range (U + 1),
        (x : ℝ) * (((N - ∑ i : Fin 105, Fin.cons (α := fun _ => ℕ) j z i : ℕ) : ℝ) / (N : ℝ)) ^ a *
          ((((∑ i : Fin 105, (Fin.cons (α := fun _ => ℕ) j z i) ^ 2 : ℕ) : ℝ)) / (N : ℝ) ^ 2) ^ c =
        ((x : ℝ) / (N : ℝ) ^ (a + 2 * c)) *
          ∑ r ∈ range (c + 1), (c.choose r : ℝ) * S2 ^ r * (((U - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ (2 * (c - r))) := by
      intro j hj
      have hjU : j ≤ U := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hsub : N - ∑ i : Fin 105, Fin.cons (α := fun _ => ℕ) j z i = U - j := by
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; dsimp only [U]; omega
      have hsq : ((∑ i : Fin 105, (Fin.cons (α := fun _ => ℕ) j z i) ^ 2 : ℕ) : ℝ) = S2 + (j : ℝ) ^ 2 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_add, Nat.cast_sum, Nat.cast_pow]
        dsimp only [S2]; ring
      rw [hsub, hsq, div_pow, div_pow, add_pow, ← pow_mul (N : ℝ) 2 c, pow_add (N : ℝ) a (2 * c)]
      have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
      have hmul : (x : ℝ) * (((U - j : ℕ) : ℝ) ^ a / (N : ℝ) ^ a) *
          ((∑ r ∈ range (c + 1), S2 ^ r * ((j : ℝ) ^ 2) ^ (c - r) * (c.choose r : ℝ)) / (N : ℝ) ^ (2 * c)) =
          ((x : ℝ) / ((N : ℝ) ^ a * (N : ℝ) ^ (2 * c))) *
            ∑ r ∈ range (c + 1), (c.choose r : ℝ) * S2 ^ r * (((U - j : ℕ) : ℝ) ^ a * (j : ℝ) ^ (2 * (c - r))) := by
        rw [sum_div, mul_sum, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [← pow_mul (j : ℝ) 2 (c - r)]
        field_simp [hN0]
      exact hmul
    rw [sum_congr rfl hpt, ← mul_sum, sum_comm]
    refine congrArg (((x : ℝ) / (N : ℝ) ^ (a + 2 * c)) * ·) ?_
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_sum]
  rw [sum_congr rfl (fun z hz => by rw [hinner z hz])]
  simp_rw [list_sum_mul_list_sum, list_sum_finset_sum, list_sum_div]
  refine congrArg List.sum (List.map_congr_left fun ⟨a, c, x⟩ _ => ?_)
  refine congrArg List.sum (List.map_congr_left fun ⟨u, d, y⟩ _ => ?_)
  dsimp only
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have h1 : ∀ z : Fin 104 → ℕ,
      (((x : ℝ) / (N : ℝ) ^ (a + 2 * c)) *
        ∑ r ∈ range (c + 1), (c.choose r : ℝ) * (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ r *
          betaSum a (2 * (c - r)) (N - ∑ i, z i)) *
      (((y : ℝ) / (N : ℝ) ^ (u + 2 * d)) *
        ∑ l ∈ range (d + 1), (d.choose l : ℝ) * (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ l *
          betaSum u (2 * (d - l)) (N - ∑ i, z i)) =
      ∑ r ∈ range (c + 1), ∑ l ∈ range (d + 1),
        ((x : ℝ) * (y : ℝ) * ((c.choose r : ℝ) * (d.choose l : ℝ)) /
          (N : ℝ) ^ (a + u + 2 * c + 2 * d)) *
          (prodBeta a (2 * (c - r)) u (2 * (d - l)) (N - ∑ i, z i) *
            (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ (r + l)) := by
    intro z
    rw [mul_mul_mul_comm, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    dsimp only [prodBeta]
    rw [pow_add (∑ i : Fin 104, (z i : ℝ) ^ 2) r l,
      show a + u + 2 * c + 2 * d = (a + 2 * c) + (u + 2 * d) by omega,
      pow_add (N : ℝ) (a + 2 * c) (u + 2 * d)]
    generalize (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ r = Sr
    generalize (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ l = Sl
    generalize betaSum a (2 * (c - r)) (N - ∑ i, z i) = Ba
    generalize betaSum u (2 * (d - l)) (N - ∑ i, z i) = Bu
    have hNa : (N : ℝ) ^ (a + 2 * c) ≠ 0 := pow_ne_zero _ hN0
    have hNu : (N : ℝ) ^ (u + 2 * d) ≠ 0 := pow_ne_zero _ hN0
    field_simp [hNa, hNu]
  have hsum_h1 : (∑ z ∈ simplex 104 N,
      (((x : ℝ) / (N : ℝ) ^ (a + 2 * c)) *
        ∑ r ∈ range (c + 1), (c.choose r : ℝ) * (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ r *
          betaSum a (2 * (c - r)) (N - ∑ i, z i)) *
      (((y : ℝ) / (N : ℝ) ^ (u + 2 * d)) *
        ∑ l ∈ range (d + 1), (d.choose l : ℝ) * (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ l *
          betaSum u (2 * (d - l)) (N - ∑ i, z i))) / (N : ℝ) ^ 106 =
      (∑ z ∈ simplex 104 N, ∑ r ∈ range (c + 1), ∑ l ∈ range (d + 1),
        ((x : ℝ) * (y : ℝ) * ((c.choose r : ℝ) * (d.choose l : ℝ)) /
          (N : ℝ) ^ (a + u + 2 * c + 2 * d)) *
          (prodBeta a (2 * (c - r)) u (2 * (d - l)) (N - ∑ i, z i) *
            (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ (r + l))) / (N : ℝ) ^ 106 := by
    congr 1; exact sum_congr rfl fun z _ => h1 z
  rw [hsum_h1]
  symm
  rw [sum_comm, sum_div, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hrc : r ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [sum_comm, sum_div, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hld : l ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [← mul_sum]
  have hdeg : 104 + (a + u + 2 * (c - r) + 2 * (d - l) + 2) + 2 * (r + l) =
      106 + (a + u + 2 * c + 2 * d) := by omega
  rw [hdeg, pow_add (N : ℝ) 106]
  generalize ∑ z ∈ simplex 104 N, prodBeta a (2 * (c - r)) u (2 * (d - l)) (N - ∑ i, z i) *
      (∑ i : Fin 104, (z i : ℝ) ^ 2) ^ (r + l) = Sval
  have hN106 : (N : ℝ) ^ 106 ≠ 0 := pow_ne_zero 106 hN0
  have hNdeg : (N : ℝ) ^ (a + u + 2 * c + 2 * d) ≠ 0 := pow_ne_zero _ hN0
  field_simp [hN106, hNdeg]

theorem exists_boxPoly_of_H3 (h3 : OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H3) :
    ∃ (L : ℕ) (hL : 0 < L) (c : (Fin 105 → Fin L) → ℝ),
      (∀ a, L < ∑ i : Fin 105, ((a i).val + 1) → c a = 0) ∧
      (∀ (σ : Equiv.Perm (Fin 105)) (a : Fin 105 → Fin L), c (a ∘ σ) = c a) ∧
      0 < (∑ a : Fin 105 → Fin L, (c a) ^ 2) ∧
      0 < (∑ a ∈ (univ : Finset (Fin 105 → Fin L)).filter (fun a => a ⟨0, by decide⟩ = ⟨0, hL⟩),
            (∑ j : Fin L, c (Function.update a ⟨0, by decide⟩ j)) ^ 2) ∧
      (40018 : ℝ) / 10000 * (∑ a : Fin 105 → Fin L, (c a) ^ 2) <
        ((105 : ℝ) / (L : ℝ)) *
          (∑ a ∈ (univ : Finset (Fin 105 → Fin L)).filter (fun a => a ⟨0, by decide⟩ = ⟨0, hL⟩),
            (∑ j : Fin L, c (Function.update a ⟨0, by decide⟩ j)) ^ 2) := by
  rcases h3 with ⟨v, w, hok_g, hok_h, p, hp_deg, ht0, ht1⟩
  let g := fun i : ℕ => v[i]?.getD 0
  let h := fun i : ℕ => w[i]?.getD 0
  have hg : ∀ n ≤ 12, (g n : ℚ) = HVal 104 n := eq_HVal_of_ok (by decide) hok_g
  have hh : ∀ n ≤ 12, (h n : ℚ) = HVal 105 n := eq_HVal_of_ok (by decide) hok_h
  let f := Nat.factorial
  let s := fun n (u : ℕ → ℕ) => ((List.range (n + 1)).map u).sum
  let b := fun n r => f n / (f r * f (n - r))
  let t0 : ℤ := (p.map fun ⟨a, c, x⟩ => (p.map fun ⟨u, d, y⟩ =>
    let n := 105 + a + u + 2 * c + 2 * d
    let z := f (a + u) * h (c + d)
    x * y * (↑(z * (f 162 / f n)) : ℤ)).sum).sum
  let t1 : ℤ := (p.map fun ⟨a, c, x⟩ => (p.map fun ⟨u, d, y⟩ =>
    let n := 105 + a + u + 2 * c + 2 * d
    let z := f a * f u * (s c fun r => s d fun l =>
      let A := 2 * (c - r)
      let B := 2 * (d - l)
      b c r * b d l * f A * f B * b (a + u + A + B + 2) (a + A + 1) * g (r + l))
    x * y * (↑(z * (f 162 / f (n + 1))) : ℤ)).sum).sum
  have ht0_pos : (0 : ℝ) < (t0 : ℝ) := by exact_mod_cast ht0
  have ht1_ineq : (4002 : ℝ) * (t0 : ℝ) < (105000 : ℝ) * (t1 : ℝ) := by exact_mod_cast ht1
  have ht1_pos : (0 : ℝ) < (t1 : ℝ) := by linarith
  have hf162 : (0 : ℝ) < ((162 : ℕ).factorial : ℝ) := by positivity
  let I_lim : ℝ := (t0 : ℝ) / ((162 : ℕ).factorial : ℝ)
  let J_lim : ℝ := (t1 : ℝ) / ((162 : ℕ).factorial : ℝ)
  have hI_lim_pos : 0 < I_lim := div_pos ht0_pos hf162
  have hJ_lim_pos : 0 < J_lim := div_pos ht1_pos hf162
  have hgap : (40018 : ℝ) / 10000 * I_lim < 105 * J_lim := by
    dsimp only [I_lim, J_lim]
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hf162]
    linarith
  have hlimI := tendsto_I_box p hp_deg hh
  have hlimJ := tendsto_J0_box p hp_deg hg
  have hratio : Tendsto (fun N : ℕ => (N : ℝ) / ((N + 105 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hi : Tendsto (fun N : ℕ => (105 : ℝ) / ((N + 105 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 105))
    have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    rw [sub_zero] at hs
    refine hs.congr' ?_
    filter_upwards with N
    have hpos : (0 : ℝ) < ((N + 105 : ℕ) : ℝ) := by positivity
    push_cast; field_simp; ring
  have hlim_diff : Tendsto (fun N : ℕ =>
      105 * ((N : ℝ) / ((N + 105 : ℕ) : ℝ)) *
        ((∑ y ∈ simplex 104 N,
          (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) /
          (N : ℝ) ^ 106) -
      (40018 : ℝ) / 10000 *
        ((∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) / (N : ℝ) ^ 105))
      atTop (𝓝 (105 * J_lim - (40018 : ℝ) / 10000 * I_lim)) := by
    have h1 := ((hratio.const_mul (105 : ℝ)).mul hlimJ).sub (hlimI.const_mul ((40018 : ℝ) / 10000))
    simpa only [mul_one] using h1
  have hev : ∀ᶠ N : ℕ in atTop,
      0 < N ∧
      0 < (∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) / (N : ℝ) ^ 105 ∧
      0 < (∑ y ∈ simplex 104 N,
            (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) /
            (N : ℝ) ^ 106 ∧
      0 < 105 * ((N : ℝ) / ((N + 105 : ℕ) : ℝ)) *
            ((∑ y ∈ simplex 104 N,
              (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) /
              (N : ℝ) ^ 106) -
          (40018 : ℝ) / 10000 *
            ((∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) / (N : ℝ) ^ 105) := by
    filter_upwards [eventually_gt_atTop 0,
      hlimI.eventually (eventually_gt_nhds hI_lim_pos),
      hlimJ.eventually (eventually_gt_nhds hJ_lim_pos),
      hlim_diff.eventually (eventually_gt_nhds (sub_pos.mpr hgap))] with N hN hI hJ hD
    exact ⟨hN, hI, hJ, hD⟩
  obtain ⟨N, hN, hIpos, hJpos, hDpos⟩ := hev.exists
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨N + 105, by omega, boxPoly p (N + 105), ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp [boxPoly, not_le.mpr ha]
  · exact boxPoly_perm p (N + 105)
  · rw [sum_boxPoly_sq_eq_simplex p N]
    exact (div_pos_iff_of_pos_right (pow_pos hNpos 105)).mp hIpos
  · rw [sum_boxPoly_J0_eq_simplex p N]
    exact (div_pos_iff_of_pos_right (pow_pos hNpos 106)).mp hJpos
  · rw [sum_boxPoly_sq_eq_simplex p N, sum_boxPoly_J0_eq_simplex p N]
    have hmul := mul_lt_mul_of_pos_right (sub_pos.mp hDpos) (pow_pos hNpos 105)
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    have hL0 : ((N + 105 : ℕ) : ℝ) ≠ 0 := by positivity
    have hlhs : (40018 : ℝ) / 10000 * (∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) =
        (40018 : ℝ) / 10000 * ((∑ x ∈ simplex 105 N, (evalF p N x) ^ 2) / (N : ℝ) ^ 105) * (N : ℝ) ^ 105 := by
      rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 105 hN0)]
    have hrhs : (105 : ℝ) / ((N + 105 : ℕ) : ℝ) *
        (∑ y ∈ simplex 104 N, (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) =
        105 * ((N : ℝ) / ((N + 105 : ℕ) : ℝ)) *
          ((∑ y ∈ simplex 104 N, (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2) /
            (N : ℝ) ^ 106) * (N : ℝ) ^ 105 := by
      generalize ∑ y ∈ simplex 104 N,
        (∑ j ∈ range (N - (∑ i : Fin 104, y i) + 1), evalF p N (Fin.cons (α := fun _ => ℕ) j y)) ^ 2 = Jval
      rw [show (106 : ℕ) = 105 + 1 by rfl, pow_succ]
      have hN105 : (N : ℝ) ^ 105 ≠ 0 := pow_ne_zero 105 hN0
      field_simp [hN0, hN105, hL0]
    rw [hlhs, hrhs]
    exact hmul

end CertDiscrete


/-
Section 2: Generalized log-box Maynard-Tao discrete sieve core.
Adapted from lefttosolve2/open-math-agents,
proofs/Erdos6.erdos_6.variants.decreasing.R1.H2.lean (Apache-2.0).
-/

namespace MaynardCore
open Finset renaming mem_filter → 𝒜,univ → 𝒞,sum_congr → 𝒠,sum_le_sum_of_subset_of_nonneg → 𝒢,range → 𝒣,mem_univ → 𝒤,sum_le_sum → 𝒥,mem_Ioc → 𝒦,Ioc → 𝒧,mul_sum → 𝒩,mem_range → 𝒭,prod_congr → 𝒯,sum_const → 𝒳,mul_prod_erase → 𝒴,sum_nonneg → 𝒵,mem_map → 𝒶,prod_nonneg → 𝒷,mem_erase → 𝒸,prod_filter → 𝒹,prod_mul_distrib → 𝒺,sum_mul → 𝒻,sum_filter → 𝒼,sum_sub_distrib → 𝒽,prod_eq_zero → 𝒾,card_le_card → 𝒿,prod_insert → 𝓂,nonempty_iff_ne_empty → 𝓅,Icc → 𝓉,prod_pos → 𝓋,prod_const → 𝓌,prod_le_prod → 𝓍,mem_powerset → 𝓎,sum_comm → 𝓐,sum_eq_single → 𝓔,filter_subset → 𝓖,erase_eq_of_notMem → 𝓚,abs_sum_le_sum_abs → 𝓛,mem_of_mem_filter → 𝓠,prod_pow → 𝓡,prod_map → 𝓢,sum_eq_zero → 𝓣,prod_inv_distrib → 𝓦,mem_Icc → 𝓩,mem_insert → 𝓪,sum_add_distrib → 𝓫,mem_insert_self → 𝓬,mem_image → 𝓰,card_univ → 𝓱,eq_of_subset_of_card_le → 𝓲,mem_singleton → 𝓳,disjoint_left → 𝓴,prod_one_add → 𝓷,subset_univ → 𝓸,card_le_one → 𝓹,sum_subset → 𝓼,sum_insert → 𝓽,mem_insert_of_mem → 𝓿,sum_nbij' → 𝔁,sum_sq_le_sum_mul_sum_of_sq_le_mul → 𝔆,sum_range_succ → 𝔉,sum_filter_add_sum_filter_not → 𝔋,sum_mul_sum → 𝔌,card_range → 𝔎,sum_image → 𝔒,mem_union → 𝔓,Ioc_disjoint_Ioc_of_le → 𝔛,card_pos → 𝔜,card_le_card_of_injOn → 𝔝,card_insert_of_notMem → 𝔞,singleton_subset_iff → 𝔟,filter_mem_eq_inter → 𝔣,inter_subset_right → 𝔦,inter_subset_left → 𝔧,sum_range_succ' → 𝔫,mem_union_right → 𝔬,mem_union_left → 𝔱,sum_singleton → 𝔴,single_le_sum → 𝔵,powerset_univ → 𝔶,map_injective → 𝔷,subset_empty → 𝔺,prod_subtype → 𝔾,notMem_erase → 𝔿,erase_insert → 𝕀,card_eq_zero → 𝕁,union_empty → 𝕄,sum_subtype → 𝕅,prod_eq_one → 𝕆,one_le_prod → 𝕇,mem_product → 𝕈,univ_inter → 𝕔,sum_union → 𝕖,prod_comm → 𝕗,induction → 𝕘,abs_prod → 𝕚,ext_iff → 𝕜,union_eq_empty → 𝕶,union_comm → 𝕷,sum_range_add → 𝕸,sum_powerset_insert → 𝕹,sum_map → 𝕺,sum_ite_eq' → 𝕻,sum_fiberwise_of_maps_to' → 𝕼,sum_erase_add → 𝕽,sum_div → 𝕾,sum_const_zero → 𝕿,sum_attach → 𝖀,subset_insert → 𝖁,singleton_union → 𝖂,prod_union_inter → 𝖃,prod_sum → 𝖄,prod_subset → 𝖅,prod_le_prod_of_subset_of_one_le' → 𝖆,prod_le_prod' → 𝖇,prod_eq_single → 𝖈,prod_div_distrib → 𝖉,prod_attach → 𝖊,mem_pi → 𝖋,mem_of_mem_erase → 𝖌,mem_map_of_mem → 𝖍,mem_image_of_mem → 𝖎,mem_attach → 𝖏,max'_mem → 𝖐,le_sup → 𝖑,le_max' → 𝖒,inter_singleton → 𝖓,inter_self → 𝖔,insert_erase → 𝖕,induction_on → 𝖖,exists_subset_card_eq → 𝖗,erase_subset → 𝖘,erase_idem → 𝖙,eq_empty_iff_forall_notMem → 𝖚,dvd_prod_of_mem → 𝖛,coe_subset → 𝖜,card_union_of_disjoint → 𝖝,card_singleton → 𝖞,card_product → 𝖟,card_map → Ā,card_filter_add_card_filter_not → ā,card_erase_of_mem → Ă,card_empty → ă,add_sum_erase → Ą,Ioc_union_Ioc_eq_Ioc → ą
open Finset.Subset renaming antisymm → 𝔚,rfl → 𝔨
open Fintype renaming card → 𝒬,sum_prod_type → 𝓒,prod_sum → 𝓗,sum_equiv → 𝓺,sum_prod_type' → 𝔂,card_pos_iff → 𝔰,card_fin → 𝕒,card_coe → 𝕓,card_le_of_injective → 𝕲,card_fun → 𝕳
open Function renaming update → 𝒡,Injective → 𝒰,update_of_ne → 𝓀,update_self → 𝔈,update_idem → 𝕯,comp_def → 𝕰,comp_apply → 𝕱
open Nat renaming cast_nonneg → 𝒨,cast_pos → 𝒪,modEq_zero_iff_dvd → 𝒲,cast_le → 𝓁,prime_of_mem_primeFactors → 𝓄,cast_mul → 𝓈,primeFactors_prod → 𝓊,cast_ne_zero → 𝓏,pos_of_ne_zero → 𝓑,cast_prod → 𝓓,mem_primeFactors → 𝓙,cast_one → 𝓜,totient_pos → 𝓧,floor_le → 𝓯,ceil → 𝓶,floor_mono → 𝓻,Prime → 𝔄,div_add_mod → 𝔊,modEq_iff_dvd' → 𝔐,le_floor → 𝔕,cast_sub → 𝔖,zero_lt_of_lt → 𝔗,floor_eq_zero → 𝔘,mul_pos → 𝔡,modEq_modulus_mul_add_iff → 𝔢,prime_of_mem_primesBelow → 𝔤,chineseRemainderOfFinset → 𝔥,mod_lt → 𝔩,eq_of_mul_eq_mul_left → 𝔪,mod_modEq → 𝔭,le_of_dvd → 𝔮,cast_zero → 𝔯,floor_lt → 𝔹,floor_div_natCast → 𝕂,floor_add_natCast → 𝕃,le_succ → 𝕉,le_ceil → 𝕊,pow_le_pow_right → 𝕏,mul_le_mul_right → 𝕐,mul_le_mul_left → 𝕕,coprime_primes → 𝕙,succ_le_of_lt → 𝕛,totient_mul → 𝕠,dist → 𝕡,totient_le → 𝕤,sub_zero → 𝕦,mul_comm → 𝕧,cast_sum → 𝕨,cast_pow → 𝕩,cast_add → 𝕪,zero_le → 𝕫,one_pos → 𝕬,sub_le → 𝕭
open Nat.Coprime renaming prod_right → 𝓾
open Nat.ModEq renaming add_right_cancel' → 𝔔,add_left_cancel' → 𝔙,refl → 𝕑
open Nat.Prime renaming not_coprime_iff_dvd → 𝔏
open Option renaming elim_none → 𝓘,elim_some → 𝔑,some_ne_none → 𝕴
open Real renaming log → 𝒝,rpow_le_rpow_of_exponent_le → 𝒱,rpow_nonneg → 𝓃,log_natCast_nonneg → 𝓆,log_le_log → 𝓇,log_nonneg → 𝓥,sqrt → 𝓨,exp → 𝓭,rpow_natCast → 𝓮,rpow_add → 𝓵,rpow_one → 𝔀,norm_eq_abs → 𝔃,log_pos → 𝔇,log_rpow → 𝔍,log_pow → 𝔲,tendsto_log_atTop → 𝔳,norm_of_nonneg → 𝕍,add_one_le_exp → 𝕎,exp_le_exp → 𝕟,rpow_mul → 𝕢,mul_rpow → 𝕣,exp_sum → 𝕥,tendsto_exp_nhds_zero_nhds_one → Ć,summable_nat_rpow → ć,sqrt_eq_rpow → Ĉ,sq_sqrt → ĉ,rpow_zero → Ċ,rpow_sum_of_pos → ċ,rpow_pos_of_pos → Č,rpow_neg_one → č,rpow_neg → Ď,rpow_le_rpow → ď,rpow_add_of_nonneg → Đ,one_le_rpow → đ,one_le_exp_iff → Ē,log_prod → ē,log_natCast_le_rpow_div → Ĕ,log_div → ĕ,dist_eq → Ė
open Set renaming Pairwise → 𝔸,InjOn → 𝕞


open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta


open ArithmeticFunction

noncomputable def reciprocal : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)⁻¹, by simp⟩

lemma reciprocal_mul (a b : ℕ) :
    reciprocal (a * b) = reciprocal a * reciprocal b := by
  change ((↑(a * b) : ℝ))⁻¹ = (a : ℝ)⁻¹ * (b : ℝ)⁻¹
  rw [𝓈, mul_inv]

lemma reciprocal_mult : reciprocal.IsMultiplicative :=
  ⟨by simp [reciprocal], fun {_ _} _ => reciprocal_mul _ _⟩

lemma reciprocal_pmul_convolution (f g : ArithmeticFunction ℝ) :
    (f * g).pmul reciprocal = f.pmul reciprocal * g.pmul reciprocal := by
  ext n
  simp only [pmul_apply, mul_apply, 𝒻]
  refine 𝒠 rfl (fun x hx => ?_)
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, reciprocal_mul]
  ring

noncomputable def sqfreeTotient (W : ℕ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if Squarefree n ∧ n.Coprime W then ((n.totient : ℝ))⁻¹ else 0, by simp⟩

lemma sqfreeTotient_mult (W : ℕ) : (sqfreeTotient W).IsMultiplicative := by
  classical
  refine ⟨by simp [sqfreeTotient], ?_⟩
  intro a b hab
  change (if Squarefree (a * b) ∧ (a * b).Coprime W
      then (↑(a * b).totient : ℝ)⁻¹ else 0) =
    (if Squarefree a ∧ a.Coprime W then (↑a.totient : ℝ)⁻¹ else 0) *
    (if Squarefree b ∧ b.Coprime W then (↑b.totient : ℝ)⁻¹ else 0)
  have hc : (Squarefree (a * b) ∧ (a * b).Coprime W) ↔
      (Squarefree a ∧ a.Coprime W) ∧ (Squarefree b ∧ b.Coprime W) := by
    rw [Nat.squarefree_mul hab, Nat.coprime_mul_iff_left]
    tauto
  rw [𝕠 hab, 𝓈, mul_inv]
  by_cases ha : Squarefree a ∧ a.Coprime W
  · by_cases hb : Squarefree b ∧ b.Coprime W
    · rw [if_pos (hc.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb]
    · rw [if_neg (fun h => hb (hc.mp h).2), if_pos ha, if_neg hb, mul_zero]
  · rw [if_neg (fun h => ha (hc.mp h).1), if_neg ha, zero_mul]

noncomputable def totientCorrection (W : ℕ) : ArithmeticFunction ℝ :=
  ((μ : ArithmeticFunction ℝ).pmul reciprocal) * sqfreeTotient W

lemma totientCorrection_mult (W : ℕ) : (totientCorrection W).IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul reciprocal_mult).mul (sqfreeTotient_mult W)

lemma totientCorrection_convolution (W : ℕ) :
    totientCorrection W * reciprocal = sqfreeTotient W := by
  have hzeta : (ζ : ArithmeticFunction ℝ).pmul reciprocal = reciprocal := zeta_pmul _
  have hone : (1 : ArithmeticFunction ℝ).pmul reciprocal = 1 := by
    ext n
    rw [pmul_apply]
    by_cases hn : n = 1 <;> simp [hn, one_apply, reciprocal]
  have hinv : (μ : ArithmeticFunction ℝ).pmul reciprocal * reciprocal = 1 := by
    calc
      _ = (μ : ArithmeticFunction ℝ).pmul reciprocal * (ζ : ArithmeticFunction ℝ).pmul reciprocal := by
        rw [hzeta]
      _ = 1 := by rw [← reciprocal_pmul_convolution, coe_moebius_mul_coe_zeta, hone]
  rw [totientCorrection, mul_right_comm, hinv, one_mul]

lemma convolution_prime_pow_succ (f g : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ)
    (hf₁ : f 1 = 1) (hf : ∀ j : ℕ, 2 ≤ j → f (p ^ j) = 0) :
    (f * g) (p ^ (k + 1)) = g (p ^ (k + 1)) + f p * g (p ^ k) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), Nat.sum_divisors_prime_pow hp, 𝔫, 𝔫]
  simp only [pow_zero, hf₁, one_mul, Nat.div_one, zero_add]
  have hzero : ∑ j ∈ 𝒣 k, f (p ^ (j + 1 + 1)) * g (p ^ (k + 1) / p ^ (j + 1 + 1)) = 0 := by
    exact 𝓣 (fun j _ => by rw [hf _ (by omega), zero_mul])
  rw [hzero, zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
  ac_rfl

lemma totientCorrection_prime_pow_succ (W : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    totientCorrection W (p ^ (k + 1)) =
      sqfreeTotient W (p ^ (k + 1)) - reciprocal p * sqfreeTotient W (p ^ k) := by
  unfold totientCorrection
  rw [convolution_prime_pow_succ _ _ hp k]
  · rw [pmul_apply, intCoe_apply, moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
    ring
  · rw [pmul_apply]
    simp [reciprocal]
  · intro j hj
    rw [pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega),
      Int.cast_zero, zero_mul]

lemma sqfreeTotient_one (W : ℕ) : sqfreeTotient W 1 = 1 :=
  (sqfreeTotient_mult W).1

lemma sqfreeTotient_prime (W : ℕ) {p : ℕ} (hp : p.Prime) :
    sqfreeTotient W p = if p ∣ W then 0 else ((p : ℝ) - 1)⁻¹ := by
  classical
  unfold sqfreeTotient
  change (if Squarefree p ∧ p.Coprime W then (↑p.totient : ℝ)⁻¹ else 0) = _
  rw [Nat.totient_prime hp, 𝔖 hp.one_le, 𝓜]
  by_cases h : p ∣ W
  · simp only [if_pos h, if_neg (fun hc : Squarefree p ∧ p.Coprime W =>
      (hp.coprime_iff_not_dvd.mp hc.2) h)]
  · rw [if_neg h, if_pos ⟨hp.squarefree, hp.coprime_iff_not_dvd.mpr h⟩]

lemma sqfreeTotient_prime_pow (W : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    sqfreeTotient W (p ^ k) = 0 := by
  have hsf : ¬ Squarefree (p ^ k) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
    exact fun h => by omega
  simp [sqfreeTotient, hsf]

lemma totientCorrection_prime (W : ℕ) {p : ℕ} (hp : p.Prime) :
    totientCorrection W p =
      if p ∣ W then - (p : ℝ)⁻¹ else ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
  have h := totientCorrection_prime_pow_succ W hp 0
  simp only [pow_zero, zero_add, pow_one] at h
  rw [h, sqfreeTotient_one, mul_one, sqfreeTotient_prime W hp]
  change (if p ∣ W then 0 else ((p : ℝ) - 1)⁻¹) - (p : ℝ)⁻¹ = _
  by_cases hd : p ∣ W
  · simp [hd]
  · rw [if_neg hd, if_neg hd]
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have ha : (p : ℝ) ≠ 0 := by linarith
    have hb : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring

lemma totientCorrection_prime_sq (W : ℕ) {p : ℕ} (hp : p.Prime) :
    totientCorrection W (p ^ 2) =
      if p ∣ W then 0 else - ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, totientCorrection_prime_pow_succ W hp,
    sqfreeTotient_prime_pow W hp (by decide), pow_one, sqfreeTotient_prime W hp]
  change 0 - (p : ℝ)⁻¹ * (if p ∣ W then 0 else ((p : ℝ) - 1)⁻¹) = _
  by_cases hd : p ∣ W <;> simp [hd, mul_comm]

lemma totientCorrection_prime_pow_ge_three (W : ℕ) {p k : ℕ}
    (hp : p.Prime) (hk : 3 ≤ k) : totientCorrection W (p ^ k) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [totientCorrection_prime_pow_succ W hp, sqfreeTotient_prime_pow W hp (by omega),
    sqfreeTotient_prime_pow W hp (by omega), mul_zero, sub_zero]

lemma tsum_prime_pow_of_vanish {f : ℕ → ℝ} {p : ℕ}
    (hf : ∀ k, 3 ≤ k → f (p ^ k) = 0) :
    Summable (fun k : ℕ => f (p ^ k)) ∧
    (∑' k : ℕ, f (p ^ k)) = f 1 + f p + f (p ^ 2) := by
  have hzero : ∀ k ∉ 𝒣 3, f (p ^ k) = 0 :=
    fun k hk => hf k (by simpa using hk)
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  simp [𝔉]

lemma totientCorrection_local_mass (W : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, totientCorrection W (p ^ k)) =
      if p ∣ W then 1 - (p : ℝ)⁻¹ else 1 := by
  rw [(tsum_prime_pow_of_vanish (fun _ hk => totientCorrection_prime_pow_ge_three W hp hk)).2,
    (totientCorrection_mult W).1, totientCorrection_prime W hp, totientCorrection_prime_sq W hp]
  by_cases hd : p ∣ W <;> simp [hd, sub_eq_add_neg]

lemma summable_of_local_mass_bound {f : ℕ → ℝ} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (hf : ∀ n, 0 ≤ f n) (hmul : ∀ {m n}, m.Coprime n → f (m * n) = f m * f n)
    {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hbs : Summable b)
    (hs : ∀ p : ℕ, p.Prime → Summable (fun k : ℕ => f (p ^ k)))
    (hle : ∀ p : ℕ, p.Prime → (∑' k : ℕ, f (p ^ k)) ≤ 1 + b p) :
    Summable f := by
  classical
  refine summable_of_sum_range_le hf (c := 𝓭 (∑' p, b p)) fun N => ?_
  obtain ⟨hsm, hsum⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf₁ (fun {m n} h => hmul h) (fun {p} hp => by
      simpa only [𝔃, abs_of_nonneg (hf _)] using hs p hp) N
  have hsub : Summable (fun n : N.smoothNumbers => f n) := hsm.of_norm
  let S := (𝒣 N).erase 0
  let e : {n // n ∈ S} ↪ N.smoothNumbers :=
    ⟨fun n => ⟨n, Nat.mem_smoothNumbers_of_lt
      (𝓑 (𝒸.mp n.2).1)
      (𝒭.mp (𝖌 n.2))⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : N.smoothNumbers => (z : ℕ)) h)⟩
  have hS : ∑ n ∈ S, f n = ∑ n ∈ S.attach.map e, f n := by
    rw [𝕺]
    exact (𝖀 S f).symm
  have he : ∑ n ∈ 𝒣 N, f n = ∑ n ∈ S, f n := by
    change _ = ∑ n ∈ (𝒣 N).erase 0, f n
    by_cases hN : 0 ∈ 𝒣 N
    · rw [← 𝕽 _ f hN, hf₀, add_zero]
    · rw [𝓚 hN]
  rw [he, hS]
  calc
    ∑ n ∈ S.attach.map e, f n ≤ ∑' n : N.smoothNumbers, f n :=
      hsub.sum_le_tsum _ (fun n _ => hf n)
    _ = ∏ p ∈ N.primesBelow, ∑' k : ℕ, f (p ^ k) := hsum.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, 𝓭 (b p) := by
      refine 𝓍 (fun p _ => tsum_nonneg (fun _ => hf _)) (fun p hp => ?_)
      exact (hle p (𝔤 hp)).trans (by simpa [add_comm] using 𝕎 (b p))
    _ = 𝓭 (∑ p ∈ N.primesBelow, b p) := by rw [𝕥]
    _ ≤ 𝓭 (∑' p, b p) := 𝕟.mpr (hbs.sum_le_tsum _ fun p _ => hb p)

noncomputable def weightedCorrection (W n : ℕ) : ℝ :=
  |totientCorrection W n| * (n : ℝ) ^ (1 / 4 : ℝ)

lemma weightedCorrection_nonneg (W n : ℕ) : 0 ≤ weightedCorrection W n :=
  mul_nonneg (abs_nonneg _) (𝓃 (𝒨 n) _)

lemma weightedCorrection_one (W : ℕ) : weightedCorrection W 1 = 1 := by
  simp [weightedCorrection, (totientCorrection_mult W).1]

lemma weightedCorrection_mul (W : ℕ) {a b : ℕ} (h : a.Coprime b) :
    weightedCorrection W (a * b) = weightedCorrection W a * weightedCorrection W b := by
  rw [weightedCorrection, weightedCorrection, weightedCorrection,
    (totientCorrection_mult W).2 h, abs_mul, 𝓈, 𝕣 (𝒨 a) (𝒨 b)]
  ring

lemma weightedCorrection_pow_ge_three (W : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    weightedCorrection W (p ^ k) = 0 := by
  simp [weightedCorrection, totientCorrection_prime_pow_ge_three W hp hk]

lemma weightedCorrection_local_mass_le {W : ℕ} (hW : 0 < W) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, weightedCorrection W (p ^ k)) ≤
      1 + max 4 (W : ℝ) * (p : ℝ) ^ (-3 / 2 : ℝ) := by
  rw [(tsum_prime_pow_of_vanish (fun _ hk => weightedCorrection_pow_ge_three W hp hk)).2,
    weightedCorrection_one]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have ha : (0 : ℝ) < p - 1 := by linarith
  have hpow : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := 𝒱 hp1 (by norm_num)
  have hsq : (((p ^ 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [𝕩, ← 𝓮, ← 𝕢 hp0.le]
    norm_num
  have hnn : 0 ≤ (p : ℝ) ^ (-3 / 2 : ℝ) := 𝓃 hp0.le _
  by_cases hd : p ∣ W
  · simp only [weightedCorrection, totientCorrection_prime W hp, totientCorrection_prime_sq W hp,
      if_pos hd, abs_neg, abs_of_pos (inv_pos.mpr hp0), abs_zero, zero_mul, add_zero]
    have hpW : (p : ℝ) ≤ W := by exact_mod_cast 𝔮 hW hd
    have he : (p : ℝ)⁻¹ * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) * (p : ℝ) ^ (-3 / 2 : ℝ) := by
      conv_lhs => rw [← č, ← 𝓵 hp0]
      rw [show (-1 : ℝ) + 1 / 2 = 1 + -3 / 2 by norm_num, 𝓵 hp0, 𝔀]
    have h := (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hp0.le)).trans
      (he.trans_le (mul_le_mul_of_nonneg_right (hpW.trans (le_max_right (4 : ℝ) _)) hnn))
    linarith
  · rw [show weightedCorrection W p =
        ((p : ℝ) * ((p : ℝ) - 1))⁻¹ * (p : ℝ) ^ (1 / 4 : ℝ) by
      rw [weightedCorrection, totientCorrection_prime W hp, if_neg hd,
        abs_of_pos (inv_pos.mpr (mul_pos hp0 ha))]]
    rw [show weightedCorrection W (p ^ 2) =
        ((p : ℝ) * ((p : ℝ) - 1))⁻¹ * (p : ℝ) ^ (1 / 2 : ℝ) by
      rw [weightedCorrection, totientCorrection_prime_sq W hp, if_neg hd, abs_neg,
        abs_of_pos (inv_pos.mpr (mul_pos hp0 ha)), hsq]]
    have hden : ((p : ℝ) * ((p : ℝ) - 1))⁻¹ ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (mul_pos hp0 ha) (sq_pos_of_pos hp0)]
      nlinarith [mul_nonneg hp0.le (show 0 ≤ (p : ℝ) - 2 by linarith)]
    have he : ((p : ℝ) ^ 2)⁻¹ * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [← 𝓮, ← Ď hp0.le, ← 𝓵 hp0]
      norm_num
    have key := mul_le_mul_of_nonneg_right hden (𝓃 hp0.le (1 / 2 : ℝ))
    rw [mul_assoc, he] at key
    have hsmall := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (mul_nonneg hp0.le ha.le))
    have hmax := mul_le_mul_of_nonneg_right (le_max_left (4 : ℝ) (W : ℝ)) hnn
    linarith

lemma weightedCorrection_summable {W : ℕ} (hW : 0 < W) :
    Summable (weightedCorrection W) := by
  apply summable_of_local_mass_bound (by simp [weightedCorrection]) (weightedCorrection_one W)
    (weightedCorrection_nonneg W) (fun h => weightedCorrection_mul W h)
    (b := fun p : ℕ => max 4 (W : ℝ) * (p : ℝ) ^ (-3 / 2 : ℝ))
  · exact fun n => mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
      (𝓃 (𝒨 n) _)
  · exact (ć.mpr (by norm_num)).mul_left _
  · exact fun _ hp => (tsum_prime_pow_of_vanish
      (fun _ hk => weightedCorrection_pow_ge_three W hp hk)).1
  · exact fun _ hp => weightedCorrection_local_mass_le hW hp

lemma totientCorrection_norm_moment {W : ℕ} (hW : 0 < W) :
    Summable (fun n : ℕ => |totientCorrection W n| * (1 + 𝒝 n)) := by
  refine ((weightedCorrection_summable hW).mul_left 5).of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _) (by linarith [𝓆 n])) ?_
  intro n
  by_cases hn : n = 0
  · subst n
    simp [weightedCorrection]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hr := 𝒱 hn1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  rw [Ċ] at hr
  have hl := Ĕ n (show (0 : ℝ) < 1 / 4 by norm_num)
  unfold weightedCorrection
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

lemma totientCorrection_norm_summable {W : ℕ} (hW : 0 < W) :
    Summable (fun n : ℕ => ‖totientCorrection W n‖) := by
  refine (totientCorrection_norm_moment hW).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  rw [𝔃]
  conv_lhs => rw [← mul_one |totientCorrection W n|]
  exact mul_le_mul_of_nonneg_left (by linarith [𝓆 n]) (abs_nonneg _)

lemma totient_prime_factor_product {W : ℕ} (hW : 0 < W) :
    ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) = (W.totient : ℝ) / W := by
  have hprod : (0 : ℝ) < ∏ p ∈ W.primeFactors, (p : ℝ) := 𝓋 (fun p hp => 𝒪.mpr (Nat.pos_of_mem_primeFactors hp))
  have hcast : (W.totient : ℝ) * (∏ p ∈ W.primeFactors, (p : ℝ)) =
      W * ∏ p ∈ W.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    rw [← 𝓓, ← 𝓓, ← 𝓈, ← 𝓈,
      Nat.totient_mul_prod_primeFactors]
  calc
    ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) =
        ∏ p ∈ W.primeFactors, ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
      refine 𝒯 rfl (fun p hp => ?_)
      rw [𝔖 (𝓄 hp).one_le, 𝓜]
      have hp0 : (p : ℝ) ≠ 0 := 𝓏.mpr (𝓄 hp).ne_zero
      field_simp
    _ = (W.totient : ℝ) / W := by
      rw [𝖉]
      exact (div_eq_div_iff hprod.ne' (𝓏.mpr hW.ne')).mpr (by linarith only [hcast])

open Filter
open scoped Topology

lemma totientCorrection_mass {W : ℕ} (hW : 0 < W) :
    (∑' n : ℕ, totientCorrection W n) = (W.totient : ℝ) / W := by
  have ht := (totientCorrection_mult W).eulerProduct (totientCorrection_norm_summable hW)
  have he : (fun N : ℕ => ∏ p ∈ N.primesBelow, ∑' k : ℕ, totientCorrection W (p ^ k))
      =ᶠ[atTop] (fun _ => (W.totient : ℝ) / W) := by
    filter_upwards [eventually_gt_atTop W] with N hN
    rw [← totient_prime_factor_product hW]
    have hsub : W.primeFactors ⊆ N.primesBelow := by
      intro p hp
      obtain ⟨hpp, hd, _⟩ := 𝓙.mp hp
      exact Nat.mem_primesBelow.mpr ⟨(𝔮 hW hd).trans_lt hN, hpp⟩
    calc
      ∏ p ∈ N.primesBelow, ∑' k : ℕ, totientCorrection W (p ^ k) =
          ∏ p ∈ W.primeFactors, ∑' k : ℕ, totientCorrection W (p ^ k) := by
        symm
        refine 𝖅 hsub (fun p hp hpW => ?_)
        have hpp := 𝔤 hp
        rw [totientCorrection_local_mass W hpp,
          if_neg (fun hd => hpW (𝓙.mpr ⟨hpp, hd, hW.ne'⟩))]
      _ = _ := 𝒯 rfl (fun p hp => by
        obtain ⟨hpp, hd, _⟩ := 𝓙.mp hp
        rw [totientCorrection_local_mass W hpp, if_pos hd])
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)

lemma harmonic_reciprocal (N : ℕ) :
    ∑ n ∈ 𝒧 0 N, reciprocal n = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rfl

lemma harmonic_div_log_error {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 0 < n) :
    |(harmonic ⌊x / (n : ℝ)⌋₊ : ℝ) - 𝒝 x| ≤ 1 + 𝒝 n := by
  have hn' : (0 : ℝ) < n := 𝒪.mpr hn
  by_cases h : 1 ≤ x / (n : ℝ)
  · have hlo := log_le_harmonic_floor (x / (n : ℝ)) (by positivity)
    have hhi := harmonic_floor_le_one_add_log (x / (n : ℝ)) h
    rw [ĕ (show x ≠ 0 by positivity) hn'.ne'] at hlo hhi
    rw [abs_le]
    constructor <;> linarith [𝓆 n]
  · have hdiv : x / (n : ℝ) < 1 := lt_of_not_ge h
    have hfloor : ⌊x / (n : ℝ)⌋₊ = 0 := 𝔘.mpr hdiv
    have hle : x ≤ (n : ℝ) := by
      have := (div_lt_iff₀ hn').mp hdiv
      linarith
    simp only [hfloor, harmonic_zero, Rat.cast_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg (𝓥 hx)]
    linarith [𝓇 (by positivity : 0 < x) hle]

lemma sum_inv_totient_asymp {W : ℕ} (hW : 0 < W) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(∑ d ∈ 𝒧 0 ⌊x⌋₊, sqfreeTotient W d) -
        (W.totient : ℝ) / W * 𝒝 x| ≤ C := by
  let g := totientCorrection W
  have hg := totientCorrection_norm_moment hW
  refine ⟨∑' n : ℕ, |g n| * (1 + 𝒝 n), fun x hx => ?_⟩
  let F : ℕ → ℝ := fun n => g n * (harmonic ⌊x / (n : ℝ)⌋₊ : ℝ)
  have hz : ∀ n ∉ 𝒧 0 ⌊x⌋₊, F n = 0 := by
    intro n hn
    by_cases hn₀ : n = 0
    · simp [F, g, hn₀]
    · have hgt : ⌊x⌋₊ < n := by
        have := 𝓑 hn₀
        simp only [𝒦] at hn
        omega
      have hlt := (𝔹 (by positivity : 0 ≤ x)).mp hgt
      have hdiv : x / (n : ℝ) < 1 := by
        rw [div_lt_iff₀ (𝒪.mpr (𝓑 hn₀)), one_mul]
        exact hlt
      simp [F, 𝔘.mpr hdiv]
  have he : (∑ d ∈ 𝒧 0 ⌊x⌋₊, sqfreeTotient W d) = ∑' n, F n := by
    rw [tsum_eq_sum hz, ← totientCorrection_convolution W, sum_Ioc_mul_eq_sum_sum]
    refine 𝒠 rfl (fun n _ => ?_)
    change _ = g n * (harmonic ⌊x / (n : ℝ)⌋₊ : ℝ)
    rw [harmonic_reciprocal, 𝕂]
  have hsum := (totientCorrection_norm_summable hW).of_norm.mul_right (𝒝 x)
  rw [he, ← totientCorrection_mass hW, ← tsum_mul_right]
  rw [← (summable_of_ne_finset_zero hz).tsum_sub hsum]
  have hpoint : ∀ n : ℕ,
      ‖F n - g n * 𝒝 x‖ ≤ |g n| * (1 + 𝒝 n) := by
    intro n
    rw [𝔃]
    change |g n * (harmonic ⌊x / (n : ℝ)⌋₊ : ℝ) - g n * 𝒝 x| ≤ _
    rw [← mul_sub, abs_mul]
    by_cases hn : n = 0
    · simp [g, hn]
    exact mul_le_mul_of_nonneg_left (harmonic_div_log_error hx (𝓑 hn)) (abs_nonneg _)
  have hn := hg.of_nonneg_of_le (fun n => norm_nonneg _) hpoint
  rw [← 𝔃]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hpoint hg)

/- ### Module 3: Uniform bounds for the local sieve factors -/

lemma cast_div_lower_bound {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    (N : ℝ) / (d : ℝ) ≤ 2 * ((N / d : ℕ) : ℝ) := by
  have hd' : (0 : ℝ) < d := 𝒪.mpr hd
  rw [div_le_iff₀ hd']
  have hq : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdN)
  have hdq : d ≤ N / d * d := by simpa using 𝕐 d hq
  have hmod := 𝔩 N hd
  have hdecomp := 𝔊 N d
  have hle : N ≤ 2 * (N / d * d) := by
    rw [mul_comm d (N / d)] at hdecomp
    omega
  exact_mod_cast (show N ≤ 2 * (N / d) * d by rwa [mul_assoc])

lemma sum_prime_log_over_prime_le (N : ℕ) (hN : 0 < N) :
    ∑ p ∈ (𝒧 0 N).filter 𝔄, 𝒝 p / (p : ℝ) ≤ 2 * 𝒝 N := by
  classical
  have he : ∑ d ∈ 𝒧 0 N, vonMangoldt d * ((N / d : ℕ) : ℝ) =
      ∑ n ∈ 𝒧 0 N, 𝒝 n := by
    rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
    rfl
  have hN' : (0 : ℝ) < N := 𝒪.mpr hN
  apply le_of_mul_le_mul_left (a := (N : ℝ)) _ hN'
  rw [𝒩]
  calc
    ∑ p ∈ (𝒧 0 N).filter 𝔄, (N : ℝ) * (𝒝 p / (p : ℝ)) ≤
        ∑ d ∈ 𝒧 0 N, 2 * (vonMangoldt d * ((N / d : ℕ) : ℝ)) := by
      refine (𝒥 (fun p hp => ?_)).trans
        (𝒢 (𝓖 _ _) (fun d _ _ =>
          mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg (𝒨 _))))
      obtain ⟨hpd, hprime⟩ := 𝒜.mp hp
      rw [← mul_div_assoc, mul_comm (N : ℝ), mul_div_assoc, ← vonMangoldt_apply_prime hprime]
      have h := mul_le_mul_of_nonneg_left
        (cast_div_lower_bound hprime.pos (𝒦.mp hpd).2) (vonMangoldt_nonneg (n := p))
      simpa only [mul_left_comm (vonMangoldt p) 2] using h
    _ = 2 * ∑ n ∈ 𝒧 0 N, 𝒝 n := by rw [← 𝒩, he]
    _ ≤ (N : ℝ) * (2 * 𝒝 N) := by
      have h := 𝒥 (s := 𝒧 0 N) (g := fun _ => 𝒝 N)
        (fun n hn => 𝓇 (𝒪.mpr (𝒦.mp hn).1)
          (𝓁.mpr (𝒦.mp hn).2))
      simp only [𝒳, Nat.card_Ioc, 𝕦, nsmul_eq_mul] at h
      linarith

lemma powerset_weighted_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w L : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∑ t ∈ S.powerset, (∏ i ∈ t, w i) * (∑ i ∈ t, L i) =
      (∏ i ∈ S, (1 + w i)) * ∑ i ∈ S, w i * L i / (1 + w i) := by
  induction S using 𝖖 with
  | empty => simp
  | insert a S ha ih =>
    rw [𝕹 ha, 𝓂 ha, 𝓽 ha]
    have hins : ∀ t ∈ S.powerset,
        (∏ i ∈ insert a t, w i) * (∑ i ∈ insert a t, L i) =
          w a * ((∏ i ∈ t, w i) * (∑ i ∈ t, L i)) + w a * L a * (∏ i ∈ t, w i) := by
      intro t ht
      have hat : a ∉ t := fun h => ha (𝓎.mp ht h)
      rw [𝓂 hat, 𝓽 hat]
      ring
    rw [𝒠 rfl hins, 𝓫, ← 𝒩, ← 𝒩,
      ih (fun i hi => hw i (𝓿 hi)), ← 𝓷]
    have hn : 1 + w a ≠ 0 := by linarith [hw a (𝓬 a S)]
    have hcancel : (1 + w a) * (w a * L a / (1 + w a)) = w a * L a := by
      field_simp
    conv_rhs =>
      rw [mul_comm (1 + w a) (∏ i ∈ S, (1 + w i)), mul_assoc, mul_add, hcancel]
    ring

lemma sqfreeTotient_prod_primes {W : ℕ} {s : Finset ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hW : ∀ p ∈ s, ¬ p ∣ W) :
    sqfreeTotient W (∏ p ∈ s, p) = ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
  rw [(sqfreeTotient_mult W).map_prod_of_prime s hprime]
  exact 𝒯 rfl (fun p hp => by
    rw [sqfreeTotient_prime W (hprime p hp), if_neg (hW p hp)])

lemma sum_small_products_le {W : ℕ} {T : Finset ℕ}
    (hp : ∀ p ∈ T, p.Prime) (hc : ∀ p ∈ T, ¬ p ∣ W) {x : ℝ} :
    ∑ s ∈ T.powerset.filter (fun s : Finset ℕ => (∏ p ∈ s, (p : ℝ)) ≤ x),
        ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ ≤
      ∑ d ∈ 𝒧 0 ⌊x⌋₊, sqfreeTotient W d := by
  classical
  let S := T.powerset.filter (fun s : Finset ℕ => (∏ p ∈ s, (p : ℝ)) ≤ x)
  let g : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
  have hprime : ∀ s ∈ S, ∀ p ∈ s, p.Prime :=
    fun s hs p hps => hp p (𝓎.mp (𝒜.mp hs).1 hps)
  have hg : 𝕞 g S := by
    intro s hs t ht he
    simpa only [g, 𝓊 (hprime s hs), 𝓊 (hprime t ht)]
      using congrArg Nat.primeFactors he
  have hsub : S.image g ⊆ 𝒧 0 ⌊x⌋₊ := by
    intro a ha
    rcases 𝓰.mp ha with ⟨s, hs, rfl⟩
    refine 𝒦.mpr ⟨𝓋 (fun p hp => (hprime s hs p hp).pos), 𝔕 ?_⟩
    rw [show g s = ∏ p ∈ s, p from rfl, 𝓓]
    exact (𝒜.mp hs).2
  calc
    _ = ∑ s ∈ S, sqfreeTotient W (g s) := by
      refine 𝒠 rfl (fun s hs => ?_)
      exact (sqfreeTotient_prod_primes (hprime s hs) (fun p hp =>
        hc p (𝓎.mp (𝒜.mp hs).1 hp))).symm
    _ = ∑ a ∈ S.image g, sqfreeTotient W a := (𝔒 hg).symm
    _ ≤ _ := 𝒢 hsub (fun n _ _ => by
      change 0 ≤ if Squarefree n ∧ n.Coprime W then (n.totient : ℝ)⁻¹ else 0
      split <;> positivity)

lemma sifted_euler_product_le {W : ℕ} (hW : 0 < W) :
    ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R →
      ∏ p ∈ ((𝒧 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ W),
          (1 + ((p : ℝ) - 1)⁻¹) ≤
        8 * ((W.totient : ℝ) / W) * 𝒝 R + C := by
  classical
  obtain ⟨C, hC⟩ := sum_inv_totient_asymp hW
  refine ⟨2 * C, fun R hR => ?_⟩
  let T := (𝒧 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ W
  let w : ℕ → ℝ := fun p => ((p : ℝ) - 1)⁻¹
  let A := ∏ p ∈ T, (1 + w p)
  let weight : Finset ℕ → ℝ := fun s => ∏ p ∈ s, w p
  let value : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (p : ℝ)
  have hp : ∀ p ∈ T, p.Prime := fun p hp => (𝒜.mp hp).2.1
  have hc : ∀ p ∈ T, ¬ p ∣ W := fun p hp => (𝒜.mp hp).2.2
  have hw : ∀ p ∈ T, 0 ≤ w p := by
    intro p h
    have h' : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    exact inv_nonneg.mpr (by linarith)
  have hA : 0 ≤ A := 𝒷 (fun p h => by linarith [hw p h])
  have hAeq : ∑ s ∈ T.powerset, weight s = A := (𝓷 T).symm
  have hm : ∑ s ∈ T.powerset, weight s * 𝒝 (value s) =
      A * ∑ p ∈ T, 𝒝 p / (p : ℝ) := by
    calc
      _ = ∑ s ∈ T.powerset, weight s * (∑ p ∈ s, 𝒝 p) := by
        refine 𝒠 rfl (fun s hs => ?_)
        rw [ē (fun p h => 𝓏.mpr
          (hp p (𝓎.mp hs h)).ne_zero)]
      _ = A * ∑ p ∈ T, w p * 𝒝 p / (1 + w p) :=
        powerset_weighted_sum T w (fun p => 𝒝 p) hw
      _ = _ := by
        congr 1
        refine 𝒠 rfl (fun p h => ?_)
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
        change ((p : ℝ) - 1)⁻¹ * 𝒝 p / (1 + ((p : ℝ) - 1)⁻¹) = _
        have he : 1 + ((p : ℝ) - 1)⁻¹ = p / ((p : ℝ) - 1) := by
          field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
          ring
        rw [he]
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  have hlog : 0 < 𝒝 R := 𝔇 (by linarith)
  have hprimeSum : ∑ p ∈ T, 𝒝 p / (p : ℝ) ≤ 2 * 𝒝 R := by
    have hN1 : 1 ≤ ⌊R⌋₊ := 𝔕 (by norm_num; linarith)
    have hs : T ⊆ (𝒧 0 ⌊R⌋₊).filter 𝔄 :=
      fun p h => 𝒜.mpr ⟨𝓠 p h, hp p h⟩
    exact (𝒢 hs (fun p _ _ =>
      div_nonneg (𝓆 p) (𝒨 _))).trans
      ((sum_prime_log_over_prime_le ⌊R⌋₊ hN1).trans (mul_le_mul_of_nonneg_left
        (𝓇 (𝒪.mpr hN1) (𝓯 (by linarith))) (by norm_num)))
  let bad := T.powerset.filter (fun s => ¬ value s ≤ R ^ 4)
  have hbad : ∑ s ∈ bad, weight s ≤ A / 2 := by
    have hh : (4 * 𝒝 R) * ∑ s ∈ bad, weight s ≤ A * (2 * 𝒝 R) := by
      rw [𝒩]
      calc
        _ ≤ ∑ s ∈ bad, weight s * 𝒝 (value s) := by
          refine 𝒥 (fun s hs => ?_)
          obtain ⟨hS, hlt⟩ := 𝒜.mp hs
          have hlt' := lt_of_not_ge hlt
          have hpow : 0 < R ^ (4 : ℕ) := by positivity
          have hle := 𝓇 hpow hlt'.le
          rw [𝔲] at hle
          rw [mul_comm (4 * 𝒝 R)]
          exact mul_le_mul_of_nonneg_left hle
            (𝒷 (fun p hp => hw p (𝓎.mp hS hp)))
        _ ≤ ∑ s ∈ T.powerset, weight s * 𝒝 (value s) := by
          refine 𝒢 (𝓖 _ _) (fun s hs _ => ?_)
          have hsT := 𝓎.mp hs
          refine mul_nonneg (𝒷 (fun p hp => hw p (hsT hp))) (𝓥 ?_)
          exact 𝕇 (fun p h => by exact_mod_cast (hp p (hsT h)).one_le)
        _ ≤ _ := hm.trans_le (mul_le_mul_of_nonneg_left hprimeSum hA)
    apply le_of_mul_le_mul_left (a := 4 * 𝒝 R) _ (by positivity)
    calc _ ≤ _ := hh
         _ = _ := by ring
  have hsplit : (∑ s ∈ T.powerset.filter (fun s => value s ≤ R ^ 4), weight s) +
      (∑ s ∈ bad, weight s) = A := by
    rw [show bad = T.powerset.filter (fun s => ¬ value s ≤ R ^ 4) from rfl, 𝔋, hAeq]
  have hpow : (1 : ℝ) ≤ R ^ (4 : ℕ) := one_le_pow₀ (by linarith)
  have hsmall := sum_small_products_le (W := W) (x := R ^ 4) hp hc
  change (∑ s ∈ T.powerset.filter (fun s => value s ≤ R ^ 4), weight s) ≤ _ at hsmall
  have hmain := (abs_le.mp (hC (R ^ (4 : ℕ)) hpow)).2
  rw [𝔲] at hmain
  change A ≤ _
  linarith only [hbad, hsplit, hsmall, hmain]

/- ### Module 4: Comparing local sieve kernels -/

lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤
      (∏ i ∈ s, (|g i| + |f i - g i|)) - ∏ i ∈ s, |g i| := by
  classical
  induction s using 𝕘 with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓂 ha, 𝓂 ha, 𝓂 ha, 𝓂 ha]
    let D := (∏ i ∈ s, (|g i| + |f i - g i|)) - ∏ i ∈ s, |g i|
    have hD : 0 ≤ D := (abs_nonneg _).trans ih
    have ha' : |f a| ≤ |g a| + |f a - g a| := by
      have h := abs_add_le (g a) (f a - g a)
      rwa [show g a + (f a - g a) = f a by ring] at h
    have hcalc : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) + (f a - g a) * (∏ i ∈ s, g i) := by ring
    rw [hcalc]
    calc
      _ ≤ |f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)| +
          |(f a - g a) * (∏ i ∈ s, g i)| := abs_add_le _ _
      _ ≤ (|g a| + |f a - g a|) * D + |f a - g a| * (∏ i ∈ s, |g i|) := by
        rw [abs_mul, abs_mul, 𝕚]
        exact add_le_add (mul_le_mul ha' ih (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))) le_rfl
      _ = _ := by unfold D; ring

lemma prod_add_sub_prod_le {ι : Type*} (s : Finset ι) (b δ : ι → ℝ)
    (hb : ∀ i ∈ s, 1 ≤ b i) (hδ : ∀ i ∈ s, 0 ≤ δ i) :
    (∏ i ∈ s, (b i + δ i)) - ∏ i ∈ s, b i ≤
      (∏ i ∈ s, b i) * (𝓭 (∑ i ∈ s, δ i) - 1) := by
  apply sub_le_iff_le_add.mpr
  rw [mul_sub, mul_one, sub_add_cancel, 𝕥, ← 𝒺]
  refine 𝓍 (fun i hi => by linarith [hb i hi, hδ i hi]) (fun i hi => ?_)
  calc
    b i + δ i ≤ b i * (1 + δ i) := by nlinarith [mul_nonneg (sub_nonneg.mpr (hb i hi)) (hδ i hi)]
    _ ≤ b i * 𝓭 (δ i) := mul_le_mul_of_nonneg_left
      (by simpa [add_comm] using 𝕎 (δ i)) (by linarith [hb i hi])

lemma abs_sum_kernel_difference_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (f g : ∀ i, α i → ℝ)
    (w : (∀ i, α i) → ℝ) (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ a, |w a| ≤ C)
    (b δ : ι → ℝ) (hb : ∀ i, b i = ∑ a : α i, |g i a|)
    (hδ : ∀ i, δ i = ∑ a : α i, |f i a - g i a|) (hb₁ : ∀ i, 1 ≤ b i) :
    |(∑ a : ∀ i, α i, w a * ∏ i, f i (a i)) -
      ∑ a : ∀ i, α i, w a * ∏ i, g i (a i)| ≤
      C * (∏ i, b i) * (𝓭 (∑ i, δ i) - 1) := by
  classical
  let u : (∀ i, α i) → ℝ := fun a =>
    (∏ i, (|g i (a i)| + |f i (a i) - g i (a i)|)) - ∏ i, |g i (a i)|
  have hu : ∀ a, |(∏ i, f i (a i)) - ∏ i, g i (a i)| ≤ u a :=
    fun a => abs_prod_sub_prod_le 𝒞 (fun i => f i (a i)) (fun i => g i (a i))
  have htail : ∑ a : ∀ i, α i, u a ≤ (∏ i, b i) * (𝓭 (∑ i, δ i) - 1) := by
    simp only [u, 𝒽]
    rw [← 𝓗 (fun i (a : α i) => |g i a| + |f i a - g i a|),
      ← 𝓗 (fun i (a : α i) => |g i a|)]
    simp only [𝓫, ← hb, ← hδ]
    exact prod_add_sub_prod_le _ _ _ (fun i _ => hb₁ i)
      (fun i _ => hδ i ▸ 𝒵 (fun _ _ => abs_nonneg _))
  rw [← 𝒽]
  calc
    _ ≤ ∑ a : ∀ i, α i, |w a * (∏ i, f i (a i)) - w a * (∏ i, g i (a i))| := 𝓛 _ _
    _ ≤ ∑ a : ∀ i, α i, C * u a := by
      refine 𝒥 (fun a _ => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hC a) (hu a) (abs_nonneg _) hC₀
    _ ≤ _ := by rw [← 𝒩, mul_assoc]; exact mul_le_mul_of_nonneg_left htail hC₀

lemma inv_square_tail_le (D n : ℕ) (hD : 0 < D) :
    ∑ j ∈ 𝒣 n, ((D + j + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ (D : ℝ)⁻¹ := by
  have hstrong : ∑ j ∈ 𝒣 n, ((D + j + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤
      (D : ℝ)⁻¹ - ((D + n : ℕ) : ℝ)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [𝔉]
      have ha : (0 : ℝ) < ((D + n : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((D + n + 1 : ℕ) : ℝ) := by positivity
      have he : ((D + n : ℕ) : ℝ)⁻¹ - ((D + n + 1 : ℕ) : ℝ)⁻¹ =
          ((D + n : ℕ) : ℝ)⁻¹ * ((D + n + 1 : ℕ) : ℝ)⁻¹ := by
        field_simp
        push_cast
        ring
      have hmono : ((D + n + 1 : ℕ) : ℝ)⁻¹ ≤ ((D + n : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ ha (𝓁.mpr (𝕉 _))
      have hstep := mul_le_mul_of_nonneg_right hmono (inv_nonneg.mpr hb.le)
      rw [← he, ← sq] at hstep
      rw [show D + (n + 1) = D + n + 1 by omega]
      exact (add_le_add ih hstep).trans_eq (by ring)
  exact hstrong.trans (sub_le_self _ (inv_nonneg.mpr (𝒨 _)))

def sieveMask {ι : Type*} [DecidableEq ι] (m : Option ι) (a : Finset ι) : Finset ι :=
  m.elim a (fun i => a.erase i)

lemma sieveMask_subset {ι : Type*} [DecidableEq ι] (m : Option ι) (a : Finset ι) :
    sieveMask m a ⊆ a := by
  cases m with
  | none => exact 𝔨
  | some i => exact 𝖘 _ _


noncomputable def sieveDiagonal {ι : Type*} [DecidableEq ι]
    (w : ℝ) (m : Option ι) (ab : Finset ι × Finset ι) : ℝ :=
  if sieveMask m ab.1 = sieveMask m ab.2 then
    w ^ (ab.1.card + ab.2.card - (sieveMask m ab.1).card)
  else 0


lemma sieveDiagonal_nonneg {ι : Type*} [DecidableEq ι] {w : ℝ} (hw : 0 ≤ w)
    (m : Option ι) (ab : Finset ι × Finset ι) : 0 ≤ sieveDiagonal w m ab := by
  unfold sieveDiagonal
  split
  · exact pow_nonneg hw _
  · exact le_rfl

lemma sum_pow_card_finset {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℝ) :
    (∑ a : Finset ι, w ^ a.card) = (1 + w) ^ 𝒬 ι := by
  calc
    _ = ∑ a ∈ (𝒞 : Finset ι).powerset, ∏ _i ∈ a, w := by
      simp only [𝔶, 𝓌]
    _ = ∏ _i : ι, (1 + w) := (𝓷 _).symm
    _ = _ := by rw [𝓌, 𝓱]

lemma erased_eq_iff {ι : Type*} [DecidableEq ι] (i : ι) (a b : Finset ι) :
    b.erase i = a.erase i ↔ b = a.erase i ∨ b = insert i (a.erase i) := by
  constructor
  · intro h
    by_cases hi : i ∈ b
    · right
      rw [← h, 𝖕 hi]
    · left
      simpa only [𝓚 hi] using h
  · rintro (h | h)
    · rw [h, 𝖙]
    · rw [h, 𝕀 (𝔿 _ _)]

lemma sieveDiagonal_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (m : Option ι) (a : Finset ι) :
    (∑ b : Finset ι, sieveDiagonal w m (a, b)) =
      w ^ a.card * m.elim 1 (fun _ => 1 + w) := by
  classical
  cases m with
  | none =>
    simp only [𝓘, mul_one]
    rw [𝓔 a]
    · simp [sieveDiagonal, sieveMask]
    · intro b _ hb
      exact if_neg (Ne.symm hb)
    · simp
  | some i =>
    let a₀ := a.erase i
    let a₁ := insert i a₀
    have h₀ : i ∉ a₀ := 𝔿 _ _
    have h₁ : i ∈ a₁ := 𝓬 _ _
    have hne : a₀ ≠ a₁ := fun he => h₀ (he.symm ▸ h₁)
    have he₀ : a₀.erase i = a₀ := 𝓚 h₀
    have he₁ : a₁.erase i = a₀ := 𝕀 h₀
    have hcard : a₁.card = a₀.card + 1 := 𝔞 h₀
    rw [← 𝓼 (s₁ := {a₀, a₁}) (s₂ := 𝒞) (𝓸 _)]
    · rw [𝓽 (by simpa using hne), 𝔴]
      change (if a₀ = a₀.erase i then w ^ (a.card + a₀.card - a₀.card) else 0) +
        (if a₀ = a₁.erase i then w ^ (a.card + a₁.card - a₀.card) else 0) =
        w ^ a.card * (1 + w)
      rw [if_pos he₀.symm, if_pos he₁.symm, hcard,
        show a.card + (a₀.card + 1) - a₀.card = a.card + 1 by omega,
        Nat.add_sub_cancel, pow_succ, mul_add, mul_one]
    · intro b _ hb
      apply if_neg
      intro h
      have he : b.erase i = a.erase i := h.symm
      exact hb (by simpa [a₀, a₁] using (erased_eq_iff i a b).mp he)

lemma sieveDiagonal_mass {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℝ} (hw : 0 ≤ w)
    (m : Option ι) :
    (∑ ab : Finset ι × Finset ι, |sieveDiagonal w m ab|) =
      (1 + w) ^ (𝒬 ι + m.elim 0 (fun _ => 1)) := by
  simp only [abs_of_nonneg (sieveDiagonal_nonneg hw _ _), 𝓒,
    sieveDiagonal_inner, ← 𝒻, sum_pow_card_finset]
  cases m <;> simp [pow_succ]


lemma sum_inv_square_Ioc_le (D N : ℕ) (hD : 0 < D) :
    (∑ j ∈ 𝒧 D N, ((j : ℝ)⁻¹) ^ 2) ≤ (D : ℝ)⁻¹ := by
  have he : (∑ j ∈ 𝒧 D N, ((j : ℝ)⁻¹) ^ 2) =
      ∑ j ∈ 𝒣 (N - D), (((D + j + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
    symm
    refine 𝔁 (fun j => D + j + 1) (fun j => j - (D + 1)) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := 𝒭.mp hj
      exact 𝒦.mpr ⟨by omega, by omega⟩
    · intro j hj
      obtain ⟨hl, hu⟩ := 𝒦.mp hj
      exact 𝒭.mpr (by omega)
    · intro j _
      omega
    · intro j hj
      obtain ⟨hl, _⟩ := 𝒦.mp hj
      omega
    · intro _ _
      rfl
  rw [he]
  exact inv_square_tail_le D (N - D) hD

noncomputable def siftedPrimes (W : ℕ) (R : ℝ) : Finset ℕ :=
  (𝒧 0 ⌊R⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ W)

lemma siftedPrimes_prime {W : ℕ} {R : ℝ} {p : ℕ} (hp : p ∈ siftedPrimes W R) :
    p.Prime := (𝒜.mp hp).2.1

lemma siftedPrimes_not_dvd {W : ℕ} {R : ℝ} {p : ℕ} (hp : p ∈ siftedPrimes W R) :
    ¬ p ∣ W := (𝒜.mp hp).2.2

noncomputable def localPrimeWeight (p : ℕ) : ℝ := ((p : ℝ) - 1)⁻¹

lemma localPrimeWeight_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ localPrimeWeight p := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact inv_nonneg.mpr (by linarith)

lemma siftedPrime_square_tail {D W : ℕ} (hD : 0 < D)
    (hW : ∀ p ≤ D, p.Prime → p ∣ W) (R : ℝ) :
    ∑ p ∈ siftedPrimes W R, (localPrimeWeight p) ^ 2 ≤ 4 / (D : ℝ) := by
  have hsub : siftedPrimes W R ⊆ 𝒧 D ⌊R⌋₊ := by
    intro p hp
    have hbound : D < p := lt_of_not_ge (fun h => siftedPrimes_not_dvd hp (hW p h (siftedPrimes_prime hp)))
    exact 𝒦.mpr ⟨hbound, (𝒦.mp (𝓠 p hp)).2⟩
  have hpoint : ∀ p ∈ siftedPrimes W R, (localPrimeWeight p) ^ 2 ≤ 4 * ((p : ℝ)⁻¹) ^ 2 := by
    intro p hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (siftedPrimes_prime hp).two_le
    have hp₀ : (0 : ℝ) < p := by linarith
    have hle : localPrimeWeight p ≤ 2 * (p : ℝ)⁻¹ := by
      unfold localPrimeWeight
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) hp₀, one_mul]
      linarith
    have hs := pow_le_pow_left₀ (localPrimeWeight_nonneg (siftedPrimes_prime hp)) hle 2
    exact hs.trans_eq (by ring)
  calc
    _ ≤ ∑ p ∈ siftedPrimes W R, 4 * ((p : ℝ)⁻¹) ^ 2 := 𝒥 hpoint
    _ ≤ ∑ p ∈ 𝒧 D ⌊R⌋₊, 4 * ((p : ℝ)⁻¹) ^ 2 := 𝒢 hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← 𝒩, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sum_inv_square_Ioc_le D ⌊R⌋₊ hD) (by norm_num)



noncomputable def sieveKernelGen {ι : Type*} [DecidableEq ι]
    (p q : ℝ) (m : Option ι) (ab : Finset ι × Finset ι) : ℝ :=
  if ab.1.card ≤ 1 ∧ ab.2.card ≤ 1 then
    let a := sieveMask m ab.1
    let b := sieveMask m ab.2
    ((p - 1)⁻¹) ^ (ab.1.card + ab.2.card) *
      (1 + (p ^ 2 * (a ∩ b).card - p * (a.card + b.card : ℕ)) / q)
  else 0

lemma sieveKernelGen_sub_diagonal_le {ι : Type*} [DecidableEq ι]
    {p q : ℝ} (hp : 5 ≤ p) (hqlo : p - 2 ≤ q) (hqhi : q ≤ p)
    (m : Option ι) (ab : Finset ι × Finset ι) :
    |sieveKernelGen p q m ab - sieveDiagonal ((p - 1)⁻¹) m ab| ≤
      3 * (((p - 1)⁻¹) ^ (2 : ℕ)) := by
  obtain ⟨a, b⟩ := ab
  let w := (p - 1)⁻¹
  let a' := sieveMask m a
  let b' := sieveMask m b
  have hq : 0 < q := by linarith
  have hw₀ : 0 < w := inv_pos.mpr (by linarith)
  have hw₁ : w ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ha : a'.card ≤ a.card := 𝒿 (sieveMask_subset _ _)
  have hb : b'.card ≤ b.card := 𝒿 (sieveMask_subset _ _)
  have hia : (a' ∩ b').card ≤ a'.card := 𝒿 𝔧
  have hib : (a' ∩ b').card ≤ b'.card := 𝒿 𝔦
  have hsquare : 0 ≤ w ^ 2 := sq_nonneg w
  change |(if a.card ≤ 1 ∧ b.card ≤ 1 then
      w ^ (a.card + b.card) *
        (1 + (p ^ 2 * (a' ∩ b').card - p * (a'.card + b'.card : ℕ)) / q)
      else 0) -
    (if a' = b' then w ^ (a.card + b.card - a'.card) else 0)| ≤ 3 * w ^ 2
  by_cases hvalid : a.card ≤ 1 ∧ b.card ≤ 1
  · rw [if_pos hvalid]
    obtain hzero | hone | htwo : a'.card + b'.card = 0 ∨ a'.card + b'.card = 1 ∨
        a'.card + b'.card = 2 := by omega
    · have ha₀ : a'.card = 0 := by omega
      have hb₀ : b'.card = 0 := by omega
      have he : a' = b' := (𝕁.mp ha₀).trans (𝕁.mp hb₀).symm
      have hi : (a' ∩ b').card = 0 := by omega
      rw [hzero, hi, if_pos he, ha₀]
      simp only [𝔯, mul_zero, sub_self, zero_div, add_zero, mul_one, 𝕦, abs_zero]
      linarith only [hsquare]
    · have hi : (a' ∩ b').card = 0 := by omega
      have he : a' ≠ b' := by intro he; rw [he] at hone; omega
      simp only [hone, hi, 𝓜, 𝔯, mul_zero, mul_one, zero_sub,
        if_neg he, sub_zero, abs_mul, abs_of_pos (pow_pos hw₀ _)]
      have hcoef : |1 + -p / q| ≤ 3 * w := by
        have heq : 1 + -p / q = -((p - q) / q) := by field_simp [hq.ne']; ring
        rw [heq, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hq.le)]
        unfold w
        rw [div_le_iff₀ hq]
        have h1 : 3 * (p - 1)⁻¹ * q = 3 * q / (p - 1) := by ring
        rw [h1, le_div_iff₀ (show 0 < p - 1 by linarith)]
        nlinarith [hqlo, hqhi, hp]
      have hexp : 2 ≤ a.card + b.card + 1 := by omega
      calc
        _ ≤ w ^ (a.card + b.card) * (3 * w) := mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = 3 * w ^ (a.card + b.card + 1) := by rw [pow_succ]; ring
        _ ≤ 3 * w ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw₀.le hw₁ hexp) (by norm_num)
    · have ha₁ : a'.card = 1 := by omega
      have hb₁ : b'.card = 1 := by omega
      have hab : a.card + b.card = 2 := by omega
      rw [htwo, hab, ha₁]
      norm_num only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat]
      by_cases he : a' = b'
      · have hi : (a' ∩ b').card = 1 := by rw [he, 𝖔, hb₁]
        rw [if_pos he, hi, 𝓜, mul_one]
        have hwi : w ^ 2 * (p - 1) = w := by
          unfold w
          field_simp [show p - 1 ≠ 0 by linarith]
        have heq : w ^ 2 * (1 + (p ^ 2 - p * 2) / q) - w =
            w ^ 2 * ((p - 2) * (p - q) / q) := by
          unfold w
          field_simp [show p - 1 ≠ 0 by linarith, hq.ne']
          ring
        rw [heq, abs_mul, abs_of_nonneg hsquare]
        have hcoef : |(p - 2) * (p - q) / q| ≤ 3 := by
          rw [abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) hq.le),
            div_le_iff₀ hq]
          nlinarith [hqlo, hqhi, hp]
        exact (mul_le_mul_of_nonneg_left hcoef hsquare).trans_eq (mul_comm _ _)
      · have hi : (a' ∩ b').card = 0 := by
          by_contra h
          have hi₁ : (a' ∩ b').card = 1 := by omega
          exact he ((𝓲 𝔧 (by omega :
            a'.card ≤ (a' ∩ b').card)).symm.trans
            (𝓲 𝔦 (by omega :
              b'.card ≤ (a' ∩ b').card)))
        rw [if_neg he, hi, 𝔯, mul_zero, zero_sub, sub_zero, abs_mul, abs_of_nonneg hsquare]
        have hcoef : |1 + -(p * 2) / q| ≤ 3 := by
          rw [abs_le]
          constructor
          · have h1 : p * 2 / q ≤ 4 := (div_le_iff₀ hq).mpr (by nlinarith [hqlo, hp])
            rw [neg_div]; linarith
          · have h2 : 0 ≤ p * 2 / q := by positivity
            rw [neg_div]; linarith
        exact (mul_le_mul_of_nonneg_left hcoef hsquare).trans_eq (mul_comm _ _)
  · rw [if_neg hvalid]
    by_cases he : a' = b'
    · have hexp : 2 ≤ a.card + b.card - a'.card := by
        rw [← he] at hb
        omega
      rw [if_pos he, zero_sub, abs_neg, abs_of_pos (pow_pos hw₀ _)]
      exact (pow_le_pow_of_le_one hw₀.le hw₁ hexp).trans (by linarith)
    · rw [if_neg he, sub_zero, abs_zero]
      positivity

lemma sieveKernelGen_local_mass_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ℝ} (hp : 5 ≤ p) (hqlo : p - 2 ≤ q) (hqhi : q ≤ p) (m : Option ι) :
    (∑ ab : Finset ι × Finset ι, |sieveKernelGen p q m ab - sieveDiagonal ((p - 1)⁻¹) m ab|) ≤
      3 * ((𝒬 (Finset ι × Finset ι) : ℕ) : ℝ) * ((p - 1)⁻¹) ^ (2 : ℕ) := by
  calc
    _ ≤ ∑ _ab : Finset ι × Finset ι, 3 * ((p - 1)⁻¹) ^ (2 : ℕ) :=
      𝒥 (fun ab _ => sieveKernelGen_sub_diagonal_le hp hqlo hqhi m ab)
    _ = _ := by rw [𝒳, 𝓱, nsmul_eq_mul]; ring

lemma global_sieve_kernel_difference_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D W : ℕ} (hD : 5 ≤ D) (hW : ∀ p ≤ D, p.Prime → p ∣ W) (R : ℝ) (m : Option ι)
    (q : ℕ → ℝ) (hq : ∀ p ∈ siftedPrimes W R, (p : ℝ) - 2 ≤ q p ∧ q p ≤ (p : ℝ))
    (v : (siftedPrimes W R → Finset ι × Finset ι) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ a, |v a| ≤ C) :
    |(∑ a : siftedPrimes W R → Finset ι × Finset ι,
        v a * ∏ p : siftedPrimes W R, sieveKernelGen (p : ℕ) (q p) m (a p)) -
      ∑ a : siftedPrimes W R → Finset ι × Finset ι,
        v a * ∏ p : siftedPrimes W R, sieveDiagonal (localPrimeWeight p) m (a p)| ≤
    C * (∏ p ∈ siftedPrimes W R, (1 + localPrimeWeight p)) ^ (𝒬 ι + m.elim 0 (fun _ => 1)) *
      (𝓭 (12 * (𝒬 (Finset ι × Finset ι) : ℝ) / D) - 1) := by
  classical
  let T := siftedPrimes W R
  let K : ℝ := 𝒬 (Finset ι × Finset ι)
  let n := 𝒬 ι + m.elim 0 (fun _ => 1)
  let b : T → ℝ := fun p => (1 + localPrimeWeight p) ^ n
  let δ : T → ℝ := fun p => ∑ ab : Finset ι × Finset ι,
    |sieveKernelGen (p : ℕ) (q p) m ab - sieveDiagonal (localPrimeWeight p) m ab|
  have hb : ∀ p : T, 1 ≤ b p := fun p => one_le_pow₀
    (by linarith [localPrimeWeight_nonneg (siftedPrimes_prime p.2)])
  have h := abs_sum_kernel_difference_le (ι := T) (α := fun _ => Finset ι × Finset ι)
    (fun p => sieveKernelGen (p : ℕ) (q p) m) (fun p => sieveDiagonal (localPrimeWeight p) m)
    v C hC hv b δ (fun p => (sieveDiagonal_mass
      (localPrimeWeight_nonneg (siftedPrimes_prime p.2)) m).symm) (fun _ => rfl) hb
  have hδ : ∑ p : T, δ p ≤ 12 * K / (D : ℝ) := by
    calc
      _ ≤ ∑ p : T, (3 * K) * (localPrimeWeight p) ^ 2 := by
        refine 𝒥 (fun p _ => ?_)
        have hprime := siftedPrimes_prime p.2
        have hdvd := siftedPrimes_not_dvd p.2
        have hgt : D < (p : ℕ) := lt_of_not_ge (fun he => hdvd (hW p he hprime))
        have hp5 : 5 ≤ (p : ℕ) := by omega
        exact sieveKernelGen_local_mass_bound (by exact_mod_cast hp5) (hq p p.2).1 (hq p p.2).2 m
      _ = 3 * K * ∑ p ∈ T, (localPrimeWeight p) ^ 2 := by
        rw [← 𝒩]
        exact congrArg (fun x : ℝ => 3 * K * x)
          (𝕅 T (fun _ => Iff.rfl) (fun p => (localPrimeWeight p) ^ 2)).symm
      _ ≤ 3 * K * (4 / (D : ℝ)) := mul_le_mul_of_nonneg_left
        (siftedPrime_square_tail (by omega) hW R) (mul_nonneg (by norm_num) (𝒨 _))
      _ = _ := by ring
  have he : (∏ p : T, b p) = (∏ p ∈ T, (1 + localPrimeWeight p)) ^ n := by
    rw [← 𝓡]
    exact (𝔾 T (fun _ => Iff.rfl) (fun p => (1 + localPrimeWeight p) ^ n)).symm
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (𝕟.mpr hδ) 1)
    (mul_nonneg hC (pow_nonneg (𝒷 (fun p hp =>
      by linarith [localPrimeWeight_nonneg (siftedPrimes_prime hp)])) _)))


noncomputable def boxUpper {L : ℕ} (R : ℝ) (j : Fin L) : ℝ :=
  R ^ (((j.val + 1 : ℕ) : ℝ) / L)

noncomputable def boxLower {L : ℕ} (R : ℝ) (j : Fin L) : ℝ :=
  R ^ ((j.val : ℝ) / L)

noncomputable def logBox {L : ℕ} (R : ℝ) (j : Fin L) : Finset ℕ := 𝒧 (if j.val = 0 then 0 else ⌊boxLower R j⌋₊) ⌊boxUpper R j⌋₊

lemma boxLower_le_upper {L : ℕ} {R : ℝ} (hR : 1 ≤ R) (j : Fin L) :
    boxLower R j ≤ boxUpper R j := by
  unfold boxLower boxUpper
  exact 𝒱 hR (div_le_div_of_nonneg_right
    (by exact_mod_cast 𝕉 j.val) (𝒨 L))

lemma boxUpper_le_R {L : ℕ} {R : ℝ} (hR : 1 ≤ R) (j : Fin L) :
    boxUpper R j ≤ R := by
  unfold boxUpper
  conv_rhs => rw [← 𝔀 R]
  exact 𝒱 hR ((div_le_one₀ (𝒪.mpr
    (𝔗 j.isLt))).mpr (by exact_mod_cast 𝕛 j.isLt))

lemma logBox_subset {L : ℕ} {R : ℝ} (hR : 1 ≤ R) (j : Fin L) :
    logBox R j ⊆ 𝒧 0 ⌊R⌋₊ := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := 𝒦.mp hn
  exact 𝒦.mpr ⟨(𝕫 _).trans_lt hlo,
    hhi.trans (𝓻 (boxUpper_le_R hR j))⟩

lemma logBox_disjoint {L : ℕ} {R : ℝ} (hR : 1 ≤ R) {i j : Fin L} (hij : i ≠ j) :
    Disjoint (logBox R i) (logBox R j) := by
  suffices H : ∀ a b : Fin L, a < b → Disjoint (logBox R a) (logBox R b) by
    obtain h | h := lt_or_gt_of_ne hij
    · exact H _ _ h
    · exact (H _ _ h).symm
  intro a b h
  have hab : a.val < b.val := h
  have hb : b.val ≠ 0 := by omega
  unfold logBox
  rw [if_neg hb]
  apply 𝔛
  apply 𝓻
  exact 𝒱 hR (div_le_div_of_nonneg_right
    (by exact_mod_cast 𝕛 hab) (𝒨 L))

lemma logBox_product_le {ι : Type*} [Fintype ι] {L : ℕ} (hL : 0 < L)
    {R : ℝ} (hR : 1 ≤ R) {a : ι → Fin L} {n : ι → ℕ}
    (ha : ∑ i, ((a i).val + 1) ≤ L) (hn : ∀ i, n i ∈ logBox R (a i)) :
    (∏ i, (n i : ℝ)) ≤ R := by
  have hR₀ : 0 < R := by linarith
  have hexp : (∑ i, (((a i).val + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ 1 := by
    rw [← 𝕾, div_le_one₀ (𝒪.mpr hL), ← 𝕨]
    exact_mod_cast ha
  calc
    _ ≤ ∏ i, boxUpper R (a i) := by
      refine 𝓍 (fun i _ => 𝒨 _) (fun i _ => ?_)
      exact (𝓁.mpr (𝒦.mp (hn i)).2).trans
        (𝓯 (𝓃 hR₀.le _))
    _ = R ^ (∑ i, (((a i).val + 1 : ℕ) : ℝ) / (L : ℝ)) := (ċ hR₀ _ _).symm
    _ ≤ R := (𝒱 hR hexp).trans_eq (𝔀 _)

lemma logBox_mass_asymp {W : ℕ} (hW : 0 < W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} (R : ℝ), 1 ≤ R → ∀ j : Fin L,
      |(∑ d ∈ logBox R j, sqfreeTotient W d) -
        (W.totient : ℝ) / (W : ℝ) * 𝒝 R / (L : ℝ)| ≤ C := by
  obtain ⟨C, hC⟩ := sum_inv_totient_asymp hW
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 1 le_rfl)
  refine ⟨2 * C, by linarith, fun {L} R hR j => ?_⟩
  have hR₀ : 0 < R := by linarith
  have hL : (0 : ℝ) < L := 𝒪.mpr (𝔗 j.isLt)
  have hlo : 1 ≤ boxLower R j := đ hR (div_nonneg (𝒨 _) hL.le)
  have hhi : 1 ≤ boxUpper R j := hlo.trans (boxLower_le_upper hR j)
  let f : ℝ → ℝ := fun x => ∑ d ∈ 𝒧 0 ⌊x⌋₊, sqfreeTotient W d
  let ρ : ℝ := (W.totient : ℝ) / W
  have hh : |f (boxUpper R j) - ρ * 𝒝 (boxUpper R j)| ≤ C := hC _ hhi
  have hl : |f (boxLower R j) - ρ * 𝒝 (boxLower R j)| ≤ C := hC _ hlo
  have hlog : 𝒝 (boxUpper R j) - 𝒝 (boxLower R j) = 𝒝 R / (L : ℝ) := by
    unfold boxUpper boxLower
    rw [𝔍 hR₀, 𝔍 hR₀, 𝕪, 𝓜]
    field_simp
    ring
  by_cases hj : j.val = 0
  · have he : 𝒝 (boxUpper R j) = 𝒝 R / (L : ℝ) := by
      unfold boxUpper
      rw [𝔍 hR₀, hj]
      push_cast
      ring
    rw [logBox, if_pos hj]
    change |f (boxUpper R j) - ρ * 𝒝 R / (L : ℝ)| ≤ _
    rw [mul_div_assoc, ← he]
    exact hh.trans (by linarith)
  · rw [logBox, if_neg hj]
    have he : ∑ d ∈ 𝒧 ⌊boxLower R j⌋₊ ⌊boxUpper R j⌋₊, sqfreeTotient W d =
        f (boxUpper R j) - f (boxLower R j) := by
      unfold f
      rw [← ą (𝕫 _)
        (𝓻 (boxLower_le_upper hR j)), 𝕖
          (𝔛 le_rfl), add_sub_cancel_left]
    rw [he]
    change |f (boxUpper R j) - f (boxLower R j) - ρ * 𝒝 R / (L : ℝ)| ≤ _
    rw [mul_div_assoc, ← hlog, mul_sub]
    have he' : f (boxUpper R j) - f (boxLower R j) -
        (ρ * 𝒝 (boxUpper R j) - ρ * 𝒝 (boxLower R j)) =
        (f (boxUpper R j) - ρ * 𝒝 (boxUpper R j)) -
        (f (boxLower R j) - ρ * 𝒝 (boxLower R j)) := by ring
    rw [he']
    have htri := abs_sub_le (f (boxUpper R j) - ρ * 𝒝 (boxUpper R j)) 0
      (f (boxLower R j) - ρ * 𝒝 (boxLower R j))
    simp only [sub_zero, zero_sub, abs_neg] at htri
    exact htri.trans (by linarith only [hh, hl])

def primeSubsetValue {T : Finset ℕ} (s : Finset T) : ℕ :=
  ∏ p ∈ s, (p : ℕ)

noncomputable def primeSubsetWeight {T : Finset ℕ} (s : Finset T) : ℝ :=
  ∏ p ∈ s, localPrimeWeight p

lemma sum_sifted_subsets_eq (W : ℕ) (R : ℝ) (A : Finset ℕ)
    (hA : A ⊆ 𝒧 0 ⌊R⌋₊) :
    (∑ s ∈ (𝒞 : Finset (Finset (siftedPrimes W R))).filter
      (fun s => primeSubsetValue s ∈ A), primeSubsetWeight s) =
        ∑ n ∈ A, sqfreeTotient W n := by
  classical
  let T := siftedPrimes W R
  let e : T ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let S := (𝒞 : Finset (Finset T)).filter (fun s => primeSubsetValue s ∈ A)
  have hprime : ∀ s : Finset T, ∀ p ∈ s.map e, p.Prime := by
    intro s p hp
    obtain ⟨p, _, rfl⟩ := 𝒶.mp hp
    exact siftedPrimes_prime p.2
  have hndvd : ∀ s : Finset T, ∀ p ∈ s.map e, ¬ p ∣ W := by
    intro s p hp
    obtain ⟨p, _, rfl⟩ := 𝒶.mp hp
    exact siftedPrimes_not_dvd p.2
  have hval (s : Finset T) : (∏ p ∈ s.map e, p) = primeSubsetValue s := by
    rw [𝓢]; rfl
  have hinj : 𝒰 (primeSubsetValue (T := T)) := by
    intro s t hst
    apply 𝔷 e
    rw [← 𝓊 (hprime s), ← 𝓊 (hprime t), hval, hval, hst]
  have hweight (s : Finset T) : sqfreeTotient W (primeSubsetValue s) = primeSubsetWeight s := by
    rw [← hval s, sqfreeTotient_prod_primes (hprime s) (hndvd s), 𝓢]
    rfl
  change (∑ s ∈ S, primeSubsetWeight s) = _
  calc
    _ = ∑ s ∈ S, sqfreeTotient W (primeSubsetValue s) := 𝒠 rfl (fun s _ => (hweight s).symm)
    _ = ∑ n ∈ S.image primeSubsetValue, sqfreeTotient W n := (𝔒 hinj.injOn).symm
    _ = _ := by
      refine 𝓼 (fun n hn => ?_) (fun n hn hnS => ?_)
      · obtain ⟨s, hs, rfl⟩ := 𝓰.mp hn
        exact (𝒜.mp hs).2
      · by_contra hne
        have hgood : Squarefree n ∧ n.Coprime W := by
          by_contra h
          exact hne (by simp [sqfreeTotient, h])
        have hsub : n.primeFactors ⊆ T := by
          intro p hp
          obtain ⟨hp', hpd, hn₀⟩ := 𝓙.mp hp
          exact 𝒜.mpr ⟨𝒦.mpr ⟨hp'.pos,
            (𝔮 (𝓑 hn₀) hpd).trans (𝒦.mp (hA hn)).2⟩,
            hp', hp'.coprime_iff_not_dvd.mp (hgood.2.coprime_dvd_left hpd)⟩
        let s : Finset T := T.attach.filter (fun p => (p : ℕ) ∈ n.primeFactors)
        have hs : s.map e = n.primeFactors := by
          ext p
          constructor
          · intro hx
            obtain ⟨p, hp, rfl⟩ := 𝒶.mp hx
            exact (𝒜.mp hp).2
          · intro hp
            exact 𝒶.mpr ⟨⟨p, hsub hp⟩, 𝒜.mpr
              ⟨𝖏 _ _, hp⟩, rfl⟩
        have hsn : primeSubsetValue s = n := by
          rw [← hval s, hs, Nat.prod_primeFactors_of_squarefree hgood.1]
        exact hnS (𝓰.mpr ⟨s, 𝒜.mpr
          ⟨𝒤 _, hsn.symm ▸ hn⟩, hsn⟩)

/- ### Reindexing the diagonal by coordinates -/

def transposeSievePair {β ι : Type*} [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] :
    (β → Finset ι × Finset ι) ≃ (ι → Finset β × Finset β) where
  toFun a i := (𝒞.filter (fun p => i ∈ (a p).1),
    𝒞.filter (fun p => i ∈ (a p).2))
  invFun b p := (𝒞.filter (fun i => p ∈ (b i).1),
    𝒞.filter (fun i => p ∈ (b i).2))
  left_inv a := by
    funext p
    apply Prod.ext <;> ext i <;> simp
  right_inv a := by
    funext i
    apply Prod.ext <;> ext p <;> simp

noncomputable def sieveDiagonalCell {ι : Type*} [DecidableEq ι]
    (w : ℝ) (m : Option ι) (i : ι) (a b : Finset ι) : ℝ :=
  if some i = m then
    (if i ∈ a then w else 1) * (if i ∈ b then w else 1)
  else if (i ∈ a ↔ i ∈ b) then (if i ∈ a then w else 1) else 0

lemma sieveMask_mem {ι : Type*} [DecidableEq ι]
    (m : Option ι) (a : Finset ι) (i : ι) :
    i ∈ sieveMask m a ↔ some i ≠ m ∧ i ∈ a := by
  cases m <;> simp [sieveMask]

lemma sieveDiagonal_eq_cells {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (m : Option ι) (a b : Finset ι) :
    sieveDiagonal w m (a, b) = ∏ i : ι, sieveDiagonalCell w m i a b := by
  classical
  have he : sieveMask m a = sieveMask m b ↔
      ∀ i, some i ≠ m → (i ∈ a ↔ i ∈ b) := by
    rw [𝕜]
    simp only [sieveMask_mem]
    constructor
    · intro h i hi
      simpa [hi] using h i
    · intro h i
      by_cases hi : some i = m
      · simp [hi]
      · simp [hi, h i hi]
  by_cases h : sieveMask m a = sieveMask m b
  · unfold sieveDiagonal
    rw [if_pos h]
    have hpoint : ∀ i : ι, sieveDiagonalCell w m i a b =
        (if i ∈ a then w else 1) * (if some i = m ∧ i ∈ b then w else 1) := by
      intro i
      by_cases hi : some i = m
      · simp [sieveDiagonalCell, hi]
      · simp [sieveDiagonalCell, hi, (he.mp h) i hi]
    simp only [hpoint, 𝒺]
    rw [← 𝒹, ← 𝒹]
    simp only [𝔣, 𝕔, 𝓌]
    have hcard : (𝒞.filter (fun i : ι => some i = m ∧ i ∈ b)).card =
        b.card - (sieveMask m b).card := by
      have heq : 𝒞.filter (fun i : ι => some i = m ∧ i ∈ b) =
          b.filter (fun i => some i = m) := by ext i; simp [and_comm]
      rw [heq]
      have herase : b.filter (fun i => some i ≠ m) = sieveMask m b := by
        ext i
        simp [sieveMask_mem, and_comm]
      have hsplit := ā
        (s := b) (p := fun i => some i = m)
      rw [herase] at hsplit
      omega
    rw [hcard, ← pow_add, ← h]
    have hle : (sieveMask m a).card ≤ b.card := h ▸ 𝒿 (sieveMask_subset m b)
    congr 1
    omega
  · unfold sieveDiagonal
    rw [if_neg h]
    obtain ⟨i, hn⟩ := not_forall.mp (he.not.mp h)
    have hi : some i ≠ m := fun hi => hn (fun hh => (hh hi).elim)
    have hab : ¬ (i ∈ a ↔ i ∈ b) := fun hh => hn (fun _ => hh)
    symm
    exact 𝒾 (𝒤 i) (by simp [sieveDiagonalCell, hi, hab])

noncomputable def coordinateDiagonal {β ι : Type*} [DecidableEq β] [DecidableEq ι]
    (w : β → ℝ) (m : Option ι) (i : ι) (st : Finset β × Finset β) : ℝ :=
  if some i = m then (∏ p ∈ st.1, w p) * (∏ p ∈ st.2, w p)
  else if st.1 = st.2 then ∏ p ∈ st.1, w p else 0

lemma prod_sieveDiagonal_transpose {β ι : Type*} [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] (w : β → ℝ) (m : Option ι)
    (a : β → Finset ι × Finset ι) :
    (∏ p : β, sieveDiagonal (w p) m (a p)) =
      ∏ i : ι, coordinateDiagonal w m i (transposeSievePair a i) := by
  classical
  have hc : (∏ p : β, sieveDiagonal (w p) m (a p)) =
      ∏ p : β, ∏ i : ι, sieveDiagonalCell (w p) m i (a p).1 (a p).2 := by
    exact 𝒯 rfl (fun p _ => sieveDiagonal_eq_cells _ _ _ _)
  rw [hc, 𝕗]
  refine 𝒯 rfl (fun i _ => ?_)
  let s : Finset β := 𝒞.filter (fun p => i ∈ (a p).1)
  let t : Finset β := 𝒞.filter (fun p => i ∈ (a p).2)
  change (∏ p : β, sieveDiagonalCell (w p) m i (a p).1 (a p).2) =
    coordinateDiagonal w m i (s, t)
  by_cases hi : some i = m
  · simp only [sieveDiagonalCell, coordinateDiagonal, if_pos hi, 𝒺]
    rw [← 𝒹, ← 𝒹]
  · simp only [sieveDiagonalCell, coordinateDiagonal, if_neg hi]
    have he : s = t ↔ ∀ p : β, i ∈ (a p).1 ↔ i ∈ (a p).2 := by
      rw [𝕜]
      simp [s, t]
    by_cases h : s = t
    · rw [if_pos h]
      simp only [if_pos (he.mp h _)]
      rw [← 𝒹]
    · rw [if_neg h]
      obtain ⟨p, hp⟩ := not_forall.mp (he.not.mp h)
      exact 𝒾 (𝒤 p) (if_neg hp)

lemma sum_sieveDiagonal_transpose {β ι : Type*} [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] (w : β → ℝ) (m : Option ι)
    (v : (ι → Finset β × Finset β) → ℝ) :
    (∑ a : β → Finset ι × Finset ι, v (transposeSievePair a) * ∏ p : β, sieveDiagonal (w p) m (a p)) =
      ∑ b : ι → Finset β × Finset β, v b * ∏ i : ι, coordinateDiagonal w m i (b i) := by
  apply 𝓺 transposeSievePair
  intro a
  rw [prod_sieveDiagonal_transpose]

/- ### Prime progression errors -/


noncomputable def tupleBoxWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (R : ℝ) (c : (ι → Fin L) → ℝ) (n : ι → ℕ) : ℝ :=
  ∑ a : ι → Fin L, c a * ∏ i : ι, (if n i ∈ logBox R (a i) then 1 else 0)

lemma tupleBoxWeight_eq_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (R : ℝ) (c : (ι → Fin L) → ℝ) (n : ι → ℕ) :
    tupleBoxWeight R c n = ∑ a ∈ 𝒞.filter (fun a => ∀ i, n i ∈ logBox R (a i)), c a := by
  classical
  unfold tupleBoxWeight
  rw [𝒼]
  refine 𝒠 rfl (fun a _ => ?_)
  by_cases ha : ∀ i, n i ∈ logBox R (a i)
  · simp [ha]
  · obtain ⟨i, hi⟩ := not_forall.mp ha
    have he : (∏ j : ι, (if n j ∈ logBox R (a j) then (1 : ℝ) else 0)) = 0 := 𝒾 (𝒤 i) (if_neg hi)
    rw [he, mul_zero]
    exact (if_neg ha).symm

lemma abs_tupleBoxWeight_le {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    {R : ℝ} (hR : 1 ≤ R) (c : (ι → Fin L) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ a, |c a| ≤ C) (n : ι → ℕ) :
    |tupleBoxWeight R c n| ≤ C := by
  classical
  rw [tupleBoxWeight_eq_sum_filter]
  let S : Finset (ι → Fin L) := 𝒞.filter (fun a => ∀ i, n i ∈ logBox R (a i))
  have hsub : S.card ≤ 1 := by
    apply 𝓹.mpr
    intro a ha b hb
    funext i
    by_contra hn
    exact 𝓴.mp (logBox_disjoint hR hn) ((𝒜.mp ha).2 i)
      ((𝒜.mp hb).2 i)
  change |∑ a ∈ S, c a| ≤ C
  calc
    _ ≤ ∑ a ∈ S, |c a| := 𝓛 _ _
    _ ≤ ∑ _a ∈ S, C := 𝒥 (fun a _ => hc a)
    _ ≤ C := by
      rw [𝒳, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) hC).trans_eq (one_mul _)

lemma tupleBoxWeight_support {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) (c : (ι → Fin L) → ℝ)
    (hc : ∀ a, L < ∑ i, ((a i).val + 1) → c a = 0) (n : ι → ℕ)
    (hn : R < ∏ i, (n i : ℝ)) : tupleBoxWeight R c n = 0 := by
  classical
  rw [tupleBoxWeight_eq_sum_filter]
  refine 𝓣 (fun a ha => ?_)
  apply hc
  by_contra! h
  exact (not_le_of_gt hn) (logBox_product_le hL hR h (𝒜.mp ha).2)

lemma integrate_two_product_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ δ : Type*} [Fintype σ] [Fintype δ]
    (a b : (ι → σ) → ℝ) (f g : ι → σ → δ → ℝ) (K : ι → δ → ℝ) :
    ∑ z : ι → δ,
      (∑ x : ι → σ, a x * ∏ i, f i (x i) (z i)) *
        (∑ y : ι → σ, b y * ∏ i, g i (y i) (z i)) * ∏ i, K i (z i) =
      ∑ x : ι → σ, ∑ y : ι → σ, a x * b y *
        ∏ i, ∑ t : δ, f i (x i) t * g i (y i) t * K i t := by
  calc
    _ = ∑ z : ι → δ, ∑ x : ι → σ, ∑ y : ι → σ,
        a x * b y * ∏ i, (f i (x i) (z i) * g i (y i) (z i) * K i (z i)) := by
      refine 𝒠 rfl (fun z _ => ?_)
      rw [𝒻, 𝒻]
      simp only [𝒩, 𝒻]
      refine 𝒠 rfl (fun x _ => 𝒠 rfl (fun y _ => ?_))
      simp only [𝒺]
      ring
    _ = _ := by
      rw [𝓐]
      refine 𝒠 rfl (fun x _ => ?_)
      rw [𝓐]
      refine 𝒠 rfl (fun y _ => ?_)
      rw [← 𝒩, ← 𝓗 (fun i t => f i (x i) t * g i (y i) t * K i t)]

noncomputable def boxMass {L : ℕ} (W : ℕ) (R : ℝ) (j : Fin L) : ℝ :=
  ∑ n ∈ logBox R j, sqfreeTotient W n

lemma sifted_box_mass {L W : ℕ} {R : ℝ} (hR : 1 ≤ R) (j : Fin L) :
    (∑ s : Finset (siftedPrimes W R),
      (if primeSubsetValue s ∈ logBox R j then 1 else 0) * primeSubsetWeight s) =
      boxMass W R j := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [← 𝒼]
  exact sum_sifted_subsets_eq W R (logBox R j) (logBox_subset hR j)

lemma coordinateDiagonal_box_integral {ι : Type*} [DecidableEq ι]
    {W L : ℕ} {R : ℝ} (hR : 1 ≤ R) (m : Option ι) (i : ι) (a b : Fin L) :
    (∑ s : Finset (siftedPrimes W R) × Finset (siftedPrimes W R),
      (if primeSubsetValue s.1 ∈ logBox R a then 1 else 0) *
        (if primeSubsetValue s.2 ∈ logBox R b then 1 else 0) *
        coordinateDiagonal (fun p : siftedPrimes W R => localPrimeWeight p) m i s) =
      if some i = m then boxMass W R a * boxMass W R b
      else if a = b then boxMass W R a else 0 := by
  classical
  let T := siftedPrimes W R
  let f : Finset T → ℝ := fun s => if primeSubsetValue s ∈ logBox R a then 1 else 0
  let g : Finset T → ℝ := fun s => if primeSubsetValue s ∈ logBox R b then 1 else 0
  change (∑ s : Finset T × Finset T, f s.1 * g s.2 *
    coordinateDiagonal (fun p : T => localPrimeWeight p) m i s) = _
  rw [𝓒]
  by_cases hi : some i = m
  · simp only [coordinateDiagonal, if_pos hi]
    have hp : ∀ s t : Finset T,
        f s * g t * (primeSubsetWeight s * primeSubsetWeight t) =
        (f s * primeSubsetWeight s) * (g t * primeSubsetWeight t) := fun _ _ => by ring
    change (∑ s : Finset T, ∑ t : Finset T,
      f s * g t * (primeSubsetWeight s * primeSubsetWeight t)) = _
    simp_rw [hp]
    rw [← 𝔌, sifted_box_mass hR a, sifted_box_mass hR b]
  · simp only [coordinateDiagonal, if_neg hi]
    have hs : ∀ s : Finset T,
         (∑ t : Finset T, f s * g t * (if s = t then primeSubsetWeight s else 0)) =
           f s * g s * primeSubsetWeight s := by
      intro s
      rw [𝓔 s]
      · rw [if_pos rfl]
      · intro t _ ht
        rw [if_neg ht.symm, mul_zero]
      · simp
    change (∑ s : Finset T, ∑ t : Finset T,
      f s * g t * (if s = t then primeSubsetWeight s else 0)) = _
    simp_rw [hs]
    by_cases hab : a = b
    · subst b
      rw [if_pos rfl, ← sifted_box_mass hR a]
      refine 𝒠 rfl (fun s _ => ?_)
      change (if primeSubsetValue s ∈ logBox R a then (1 : ℝ) else 0) *
          (if primeSubsetValue s ∈ logBox R a then (1 : ℝ) else 0) * primeSubsetWeight s =
        (if primeSubsetValue s ∈ logBox R a then (1 : ℝ) else 0) * primeSubsetWeight s
      split <;> simp
    · rw [if_neg hab]
      refine 𝓣 (fun s _ => ?_)
      by_cases ha : primeSubsetValue s ∈ logBox R a
      · have hb : primeSubsetValue s ∉ logBox R b := fun hb =>
          𝓴.mp (logBox_disjoint hR hab) ha hb
        simp [f, g, ha, hb]
      · simp [f, g, ha]

noncomputable def boxMomentPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι → Fin L) → ℝ) (m : Option ι) (x : Fin L → ℝ) : ℝ :=
  ∑ a : ι → Fin L, ∑ b : ι → Fin L, c a * c b *
    ∏ i : ι, (if some i = m then x (a i) * x (b i) else if a i = b i then x (a i) else 0)

lemma diagonal_eq_boxMomentPolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W L : ℕ} {R : ℝ} (hR : 1 ≤ R) (c : (ι → Fin L) → ℝ) (m : Option ι) :
    (∑ z : siftedPrimes W R → Finset ι × Finset ι,
      (let z' := transposeSievePair z
       tupleBoxWeight R c (fun i => primeSubsetValue (z' i).1) *
       tupleBoxWeight R c (fun i => primeSubsetValue (z' i).2)) *
         ∏ p : siftedPrimes W R, sieveDiagonal (localPrimeWeight p) m (z p)) =
      boxMomentPolynomial c m (boxMass W R) := by
  rw [sum_sieveDiagonal_transpose (v := fun z =>
    tupleBoxWeight R c (fun i => primeSubsetValue (z i).1) *
    tupleBoxWeight R c (fun i => primeSubsetValue (z i).2))]
  unfold tupleBoxWeight boxMomentPolynomial
  let T := siftedPrimes W R
  rw [integrate_two_product_weights c c
    (fun _ j (s : Finset T × Finset T) => if primeSubsetValue s.1 ∈ logBox R j then 1 else 0)
    (fun _ j (s : Finset T × Finset T) => if primeSubsetValue s.2 ∈ logBox R j then 1 else 0)
    (fun i => coordinateDiagonal (fun p : T => localPrimeWeight p) m i)]
  refine 𝒠 rfl (fun a _ => 𝒠 rfl (fun b _ => ?_))
  congr 1
  exact 𝒯 rfl (fun i _ => coordinateDiagonal_box_integral hR m i (a i) (b i))


lemma card_le_one_cases {ι : Type*} [DecidableEq ι] {s : Finset ι} (h : s.card ≤ 1) :
    s = ∅ ∨ ∃ i, s = {i} := by
  rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · exact Or.inl he
  · exact Or.inr ⟨i, 𝔚 (fun j hj => 𝓳.mpr
      (𝓹.mp h j hj i hi)) (𝔟.mpr hi)⟩

noncomputable def localSieveCoeff {ι : Type*} [DecidableEq ι]
    (p : ℝ) (r d : Finset ι) : ℝ :=
  if r.card ≤ 1 ∧ d ⊆ r then ((p - 1)⁻¹) ^ r.card * (-p) ^ d.card else 0


lemma localSieveCoeff_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : Finset ι → ℝ) :
    (∑ d : Finset ι, localSieveCoeff p ∅ d * f d) = f ∅ := by
  rw [𝓔 ∅]
  · simp [localSieveCoeff]
  · intro d _ hd
    have hn : ¬d ⊆ ∅ := fun h => hd (𝔺.mp h)
    simp [localSieveCoeff, hn]
  · simp

lemma localSieveCoeff_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (i : ι) (f : Finset ι → ℝ) :
    (∑ d : Finset ι, localSieveCoeff p {i} d * f d) = (p - 1)⁻¹ * (f ∅ - p * f {i}) := by
  classical
  rw [← 𝓼 (s₁ := (𝒞.filter (fun d : Finset ι => d ⊆ {i})))
    (𝓖 _ _)]
  · have he : (𝒞.filter (fun d : Finset ι => d ⊆ {i})) = {∅, {i}} := by
      ext d
      simp only [𝒜, 𝒤, true_and, 𝓪, 𝓳]
      constructor
      · intro hd
        by_cases hi : i ∈ d
        · exact Or.inr (𝔚 hd (𝔟.mpr hi))
        · exact Or.inl (𝖚.mpr
            (fun j hj => hi ((𝓳.mp (hd hj)) ▸ hj)))
      · rintro (rfl | rfl) <;> simp
    rw [he, 𝓽 (by simp), 𝔴]
    simp [localSieveCoeff]
    ring
  · intro d _ hd
    have hn : ¬ d ⊆ {i} := fun h => hd (𝒜.mpr ⟨𝒤 _, h⟩)
    simp [localSieveCoeff, hn]

lemma sieveMask_singleton {ι : Type*} [DecidableEq ι] (m : Option ι) (i : ι) :
    sieveMask m {i} = if some i = m then ∅ else {i} := by
  by_cases h : some i = m
  · subst m
    simp [sieveMask]
  · cases m with
    | none => simp [sieveMask]
    | some j =>
      rw [if_neg h]
      ext a
      have hij : i ≠ j := fun he => h (congrArg some he)
      simp [sieveMask, 𝒸, 𝓳, and_iff_right_of_imp
        (fun ha : a = i => ha ▸ hij)]



noncomputable def localPairMeanGen {ι : Type*} [DecidableEq ι]
    (q : ℝ) (m : Option ι) (d e : Finset ι) : ℝ :=
  if d ∪ e = ∅ then 1
  else if (d ∪ e).card = 1 ∧ sieveMask m (d ∪ e) = d ∪ e then q⁻¹ else 0

lemma localPairMeanGen_empty {ι : Type*} [DecidableEq ι] (q : ℝ) (m : Option ι) :
    localPairMeanGen q m (∅ : Finset ι) ∅ = 1 := by simp [localPairMeanGen]

lemma localPairMeanGen_union_singleton {ι : Type*} [DecidableEq ι] (q : ℝ) (m : Option ι)
    {d e : Finset ι} {i : ι} (h : d ∪ e = {i}) :
    localPairMeanGen q m d e = if some i = m then 0 else q⁻¹ := by
  unfold localPairMeanGen
  rw [h, sieveMask_singleton]
  by_cases hi : some i = m <;> simp [hi]

lemma localPairMeanGen_two {ι : Type*} [DecidableEq ι] (q : ℝ) (m : Option ι)
    {i j : ι} (hij : i ≠ j) :
    localPairMeanGen q m {i} {j} = 0 := by
  have htwo : ({i} ∪ {j} : Finset ι).card = 2 := by
    rw [𝖂, 𝔞 (by simpa using hij)]
    simp
  have he : ({i} ∪ {j} : Finset ι) ≠ ∅ := fun h => by simp [h] at htwo
  unfold localPairMeanGen
  rw [if_neg he, if_neg (fun h => by have := h.1; omega)]

lemma local_kernel_gen_as_coefficient_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (m : Option ι) (a b : Finset ι) :
    (∑ d : Finset ι, ∑ e : Finset ι, localSieveCoeff p a d * localSieveCoeff p b e *
      localPairMeanGen q m d e) = sieveKernelGen p q m (a, b) := by
  classical
  by_cases ha : a.card ≤ 1
  · by_cases hb : b.card ≤ 1
    · let M := localPairMeanGen (ι := ι) q m
      let C := localSieveCoeff (ι := ι) p
      have hsum : (∑ d : Finset ι, ∑ e : Finset ι, C a d * C b e * M d e) =
          ∑ d : Finset ι, C a d * (∑ e : Finset ι, C b e * M d e) := by
        refine 𝒠 rfl (fun d _ => ?_)
        simp only [𝒩, mul_assoc]
      change (∑ d : Finset ι, ∑ e : Finset ι, C a d * C b e * M d e) = _
      rw [hsum]
      rcases card_le_one_cases ha with (rfl | ⟨i, rfl⟩) <;>
        rcases card_le_one_cases hb with (rfl | ⟨j, rfl⟩)
      · cases m <;> simp [C, M, localSieveCoeff_empty, localPairMeanGen_empty, sieveKernelGen, sieveMask]
      · dsimp only [C, M]
        rw [localSieveCoeff_empty, localSieveCoeff_singleton, localPairMeanGen_empty,
          localPairMeanGen_union_singleton q m (by simp : (∅ : Finset ι) ∪ {j} = {j})]
        by_cases h : some j = m <;>
          simp [sieveKernelGen, sieveMask_singleton, h,
            show sieveMask m (∅ : Finset ι) = ∅ by cases m <;> simp [sieveMask],
            div_eq_mul_inv] <;> ring_nf <;> simp
      · dsimp only [C, M]
        rw [localSieveCoeff_singleton]
        simp_rw [localSieveCoeff_empty]
        rw [localPairMeanGen_empty,
          localPairMeanGen_union_singleton q m (by simp : ({i} : Finset ι) ∪ ∅ = {i})]
        by_cases h : some i = m <;>
          simp [sieveKernelGen, sieveMask_singleton, h,
            show sieveMask m (∅ : Finset ι) = ∅ by cases m <;> simp [sieveMask],
            div_eq_mul_inv] <;> ring_nf <;> simp
      · dsimp only [C, M]
        rw [localSieveCoeff_singleton]
        simp_rw [localSieveCoeff_singleton]
        rw [localPairMeanGen_empty,
          localPairMeanGen_union_singleton q m (by simp : (∅ : Finset ι) ∪ {j} = {j}),
          localPairMeanGen_union_singleton q m (by simp : ({i} : Finset ι) ∪ ∅ = {i})]
        by_cases hij : i = j
        · subst j
          rw [localPairMeanGen_union_singleton q m (by simp : ({i} : Finset ι) ∪ {i} = {i})]
          by_cases hi : some i = m <;>
            simp [sieveKernelGen, sieveMask_singleton, hi, div_eq_mul_inv, pow_succ] <;> ring
        · rw [localPairMeanGen_two q m hij]
          by_cases hi : some i = m <;> by_cases hj : some j = m
          · exact (hij (Option.some.inj (hi.trans hj.symm))).elim
          all_goals simp [sieveKernelGen, sieveMask_singleton, hi, hj, Ne.symm hij, 𝖓,
            div_eq_mul_inv, pow_succ] <;> ring
    · simp [localSieveCoeff, sieveKernelGen, hb]
  · simp [localSieveCoeff, sieveKernelGen, ha]


noncomputable def expandedSieveWeight {β ι : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (p : β → ℝ) (y : (β → Finset ι) → ℝ)
    (d : β → Finset ι) : ℝ :=
  ∑ r : β → Finset ι, y r * ∏ j : β, localSieveCoeff (p j) (r j) (d j)

def sievePairEquiv (β ι : Type*) :
    ((β → Finset ι) × (β → Finset ι)) ≃ (β → Finset ι × Finset ι) where
  toFun d j := (d.1 j, d.2 j)
  invFun z := (fun j => (z j).1, fun j => (z j).2)
  left_inv d := Prod.ext rfl rfl
  right_inv z := funext (fun _ => Prod.eta _)



lemma expanded_modelMoment_gen_eq_kernel {β ι : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (p q : β → ℝ) (y : (β → Finset ι) → ℝ) (m : Option ι) :
    (∑ d : β → Finset ι, ∑ e : β → Finset ι,
      expandedSieveWeight p y d * expandedSieveWeight p y e *
        ∏ j : β, localPairMeanGen (q j) m (d j) (e j)) =
      ∑ a : β → Finset ι × Finset ι, y (fun j => (a j).1) * y (fun j => (a j).2) *
        ∏ j : β, sieveKernelGen (p j) (q j) m (a j) := by
  classical
  rw [← 𝔂 (fun (d e : β → Finset ι) =>
    expandedSieveWeight p y d * expandedSieveWeight p y e *
      ∏ j : β, localPairMeanGen (q j) m (d j) (e j))]
  calc
    (∑ d : (β → Finset ι) × (β → Finset ι), expandedSieveWeight p y d.1 *
      expandedSieveWeight p y d.2 * ∏ j : β, localPairMeanGen (q j) m (d.1 j) (d.2 j)) =
        ∑ z : β → Finset ι × Finset ι,
          expandedSieveWeight p y (fun j => (z j).1) * expandedSieveWeight p y (fun j => (z j).2) *
            ∏ j : β, localPairMeanGen (q j) m (z j).1 (z j).2 := by
      exact 𝓺 (sievePairEquiv β ι) _ _ (fun _ => rfl)
    _ = ∑ r : β → Finset ι, ∑ s : β → Finset ι, y r * y s *
        ∏ j : β, sieveKernelGen (p j) (q j) m (r j, s j) := by
      unfold expandedSieveWeight
      rw [integrate_two_product_weights y y
        (fun j r (z : Finset ι × Finset ι) => localSieveCoeff (p j) r z.1)
        (fun j s (z : Finset ι × Finset ι) => localSieveCoeff (p j) s z.2)
        (fun j z => localPairMeanGen (q j) m z.1 z.2)]
      refine 𝒠 rfl (fun r _ => 𝒠 rfl (fun s _ => ?_))
      congr 1
      refine 𝒯 rfl (fun j _ => ?_)
      rw [𝓒]
      exact local_kernel_gen_as_coefficient_sum (p j) (q j) m (r j) (s j)
    _ = _ := by
      rw [← 𝔂 (fun (r s : β → Finset ι) =>
        y r * y s * ∏ j : β, sieveKernelGen (p j) (q j) m (r j, s j))]
      exact 𝓺 (sievePairEquiv β ι) _ _ (fun _ => rfl)


def transposeSieveSets {β ι : Type*} [Fintype β] [DecidableEq ι]
    (a : β → Finset ι) (i : ι) : Finset β :=
  𝒞.filter (fun p => i ∈ a p)

def selectorPrimes {T : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (a : T → Finset ι) : Finset T :=
  𝒞.filter (fun p => a p ≠ ∅)

lemma primeSubsetValue_mono {T : Finset ℕ}
    (hT : ∀ p ∈ T, 0 < p) {s t : Finset T} (hst : s ⊆ t) :
    primeSubsetValue s ≤ primeSubsetValue t := 𝖆 hst (fun p _ _ => hT p p.2)

lemma selectorPrimes_le_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ℕ} (hT : ∀ p ∈ T, 0 < p) (a : T → Finset ι) :
    primeSubsetValue (selectorPrimes a) ≤
      ∏ i : ι, primeSubsetValue (transposeSieveSets a i) := by
  classical
  unfold primeSubsetValue selectorPrimes transposeSieveSets
  simp only [𝒹]
  rw [𝕗]
  refine 𝖇 (fun p _ => ?_)
  rw [← 𝒹, 𝔣, 𝕔, 𝓌]
  by_cases h : a p = ∅
  · simp [h]
  · rw [if_pos h]
    have hc : 1 ≤ (a p).card := 𝔜.mpr (𝓅.mpr h)
    exact (pow_one (p : ℕ)).symm.trans_le
      (𝕏 (hT p p.2) hc)

noncomputable def boxArrayWeight {T : Finset ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (R : ℝ) (c : (ι → Fin L) → ℝ) (a : T → Finset ι) : ℝ :=
  tupleBoxWeight R c (fun i => primeSubsetValue (transposeSieveSets a i))

lemma boxArrayWeight_support {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (hT : ∀ p ∈ T, 0 < p) {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R)
    (c : (ι → Fin L) → ℝ) (hc : ∀ a, L < ∑ i, ((a i).val + 1) → c a = 0)
    {r : T → Finset ι} (hr : boxArrayWeight R c r ≠ 0) :
    (primeSubsetValue (selectorPrimes r) : ℝ) ≤ R := by
  by_contra! h
  apply hr
  unfold boxArrayWeight
  apply tupleBoxWeight_support hL hR c hc
  apply h.trans_le
  rw [← 𝓓]
  exact_mod_cast selectorPrimes_le_product hT r

lemma expandedSieveWeight_support {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (hT : ∀ p ∈ T, 0 < p) (y : (T → Finset ι) → ℝ) (R : ℝ)
    (hy : ∀ r, y r ≠ 0 → (primeSubsetValue (selectorPrimes r) : ℝ) ≤ R)
    {d : T → Finset ι} (hd : expandedSieveWeight (fun p : T => (p : ℕ)) y d ≠ 0) :
    (∀ p, (d p).card ≤ 1) ∧ (primeSubsetValue (selectorPrimes d) : ℝ) ≤ R := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : T → Finset ι, y r * ∏ p : T,
      localSieveCoeff (p : ℕ) (r p) (d p) ≠ 0 := by
    by_contra! hh
    exact hd (𝓣 (fun r _ => hh r))
  have hr₁ : ∀ p : T, (r p).card ≤ 1 ∧ d p ⊆ r p := by
    intro p
    by_contra h
    have hzero : localSieveCoeff (p : ℕ) (r p) (d p) = 0 := if_neg h
    exact hr (by rw [𝒾 (𝒤 p) hzero, mul_zero])
  have hr₂ : y r ≠ 0 := fun h => hr (by rw [h, zero_mul])
  have hsub : selectorPrimes d ⊆ selectorPrimes r := by
    intro p hp
    have hd' := (𝒜.mp hp).2
    apply 𝒜.mpr
    refine ⟨𝒤 _, fun he => ?_⟩
    exact hd' (𝔺.mp (he ▸ (hr₁ p).2))
  exact ⟨fun p => (𝒿 (hr₁ p).2).trans (hr₁ p).1,
    (𝓁.mpr (primeSubsetValue_mono hT hsub)).trans (hy r hr₂)⟩

noncomputable def boxScale (W L : ℕ) (R : ℝ) : ℝ :=
  ((W.totient : ℝ) / (W : ℝ)) * 𝒝 R / (L : ℝ)

lemma boxScale_pos {W L : ℕ} (hW : 0 < W) (hL : 0 < L) {R : ℝ} (hR : 1 < R) :
    0 < boxScale W L R :=
  div_pos (mul_pos (div_pos (𝒪.mpr (𝓧.mpr hW)) (𝒪.mpr hW))
    (𝔇 hR)) (𝒪.mpr hL)

lemma tendsto_boxScale_atTop {W L : ℕ} (hW : 0 < W) (hL : 0 < L) :
    Tendsto (boxScale W L) atTop atTop := by
  have hρ : (0 : ℝ) < W.totient / (W : ℝ) :=
    div_pos (𝒪.mpr (𝓧.mpr hW)) (𝒪.mpr hW)
  have ht := 𝔳.const_mul_atTop hρ
  exact ht.atTop_div_const (𝒪.mpr hL)

lemma tendsto_boxMass_div_scale {W L : ℕ} (hW : 0 < W) (j : Fin L) :
    Tendsto (fun R : ℝ => boxMass W R j / boxScale W L R) atTop (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := logBox_mass_asymp hW
  have hL : 0 < L := 𝔗 j.isLt
  have habs : ∀ᶠ R : ℝ in atTop, |boxMass W R j - boxScale W L R| ≤ C := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact hC R hR j
  have ht : Tendsto (fun R : ℝ =>
      (boxMass W R j - boxScale W L R) / boxScale W L R) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (habs.mono (fun t h => (abs_le.mp h).1))
      (habs.mono (fun t h => (abs_le.mp h).2))
      (tendsto_boxScale_atTop hW hL)
  have ht' := ht.add (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℝ)))
  have he : (fun R : ℝ => (boxMass W R j - boxScale W L R) / boxScale W L R + 1)
      =ᶠ[atTop] (fun R : ℝ => boxMass W R j / boxScale W L R) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    rw [sub_div, div_self (boxScale_pos hW hL hR).ne', sub_add_cancel]
  simpa only [zero_add] using ht'.congr' he

def sieveDegree {ι : Type*} [Fintype ι] (m : Option ι) : ℕ := 𝒬 ι + m.elim 0 (fun _ => 1)

lemma boxMomentPolynomial_scale {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι → Fin L) → ℝ) (m : Option ι) (u : ℝ) (x : Fin L → ℝ) :
    boxMomentPolynomial c m (fun j => u * x j) =
      u ^ sieveDegree m * boxMomentPolynomial c m x := by
  classical
  have hprod : (∏ i : ι, u * (if some i = m then u else 1)) = u ^ sieveDegree m := by
    rw [𝒺, 𝓌, 𝓱]
    cases m with
    | none => simp [sieveDegree]
    | some j =>
      rw [show (∏ i : ι, if some i = some j then u else 1) = u by
        rw [𝖈 j]
        · simp
        · intro i _ h
          simp [h]
        · simp]
      simp [sieveDegree, pow_succ]
  unfold boxMomentPolynomial
  simp only [𝒩]
  refine 𝒠 rfl (fun a _ => 𝒠 rfl (fun b _ => ?_))
  have hpoint : ∀ i : ι,
      (if some i = m then (u * x (a i)) * (u * x (b i))
        else if a i = b i then u * x (a i) else 0) =
      (u * (if some i = m then u else 1)) *
        (if some i = m then x (a i) * x (b i) else if a i = b i then x (a i) else 0) := by
    intro i
    by_cases hi : some i = m
    · simp only [hi, if_true]
      ring
    · by_cases hab : a i = b i <;> simp [hi, hab]
  simp only [hpoint, 𝒺, hprod]
  ring

lemma tendsto_normalized_boxMoment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W L : ℕ} (hW : 0 < W) (c : (ι → Fin L) → ℝ) (m : Option ι) :
    Tendsto (fun R : ℝ => boxMomentPolynomial c m (fun j => boxMass W R j / boxScale W L R))
      atTop (𝓝 (boxMomentPolynomial c m (fun _ => 1))) := by
  unfold boxMomentPolynomial
  apply tendsto_finsetSum _ (fun a _ => ?_)
  apply tendsto_finsetSum _ (fun b _ => ?_)
  apply Tendsto.const_mul
  apply tendsto_finsetProd _ (fun i _ => ?_)
  have h₁ := tendsto_boxMass_div_scale hW (a i)
  have h₂ := tendsto_boxMass_div_scale hW (b i)
  by_cases hi : some i = m
  · simpa only [hi, if_true] using h₁.mul h₂
  · by_cases hab : a i = b i
    · simpa only [hi, if_false, hab, if_true] using h₁
    · simpa only [hi, if_false, hab] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℝ)))

lemma boxMomentPolynomial_one_none {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι → Fin L) → ℝ) :
    boxMomentPolynomial c (none : Option ι) (fun _ => 1) = ∑ a : ι → Fin L, (c a) ^ 2 := by
  classical
  unfold boxMomentPolynomial
  simp only [𝕴, if_false]
  refine 𝒠 rfl (fun a _ => ?_)
  rw [𝓔 a]
  · simp [pow_two]
  · intro b _ hb
    have hne : ¬ ∀ i, a i = b i := fun h => hb (funext h).symm
    obtain ⟨i, hi⟩ := not_forall.mp hne
    rw [𝒾 (𝒤 i) (if_neg hi), mul_zero]
  · simp

lemma sum_agree_off_coordinate {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (a : ι → σ) (m : ι) (c : (ι → σ) → ℝ) :
    (∑ b ∈ (𝒞 : Finset (ι → σ)).filter (fun b => ∀ i, i ≠ m → a i = b i), c b) =
      ∑ j : σ, c (𝒡 a m j) := by
  classical
  refine 𝔁 (fun b : ι → σ => b m) (𝒡 a m) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro j _
    exact 𝒜.mpr ⟨𝒤 _, fun i hi => (𝓀 hi j a).symm⟩
  · intro b hb
    funext i
    by_cases hi : i = m
    · subst i
      simp
    · rw [𝓀 hi]
      exact (𝒜.mp hb).2 i hi
  · simp
  · intro b hb
    congr
    funext i
    by_cases hi : i = m
    · subst i
      simp
    · rw [𝓀 hi]
      exact ((𝒜.mp hb).2 i hi).symm

lemma boxMomentPolynomial_one_some {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι → Fin L) → ℝ) (m : ι) (j₀ : Fin L) :
    boxMomentPolynomial c (some m) (fun _ => 1) =
      ∑ a ∈ (𝒞 : Finset (ι → Fin L)).filter (fun a => a m = j₀),
        (∑ j : Fin L, c (𝒡 a m j)) ^ 2 := by
  classical
  unfold boxMomentPolynomial
  have hprod (a b : ι → Fin L) :
      (∏ i : ι, (if some i = some m then (1 : ℝ) * 1 else if a i = b i then 1 else 0)) =
        if ∀ i, i ≠ m → a i = b i then 1 else 0 := by
    by_cases h : ∀ i, i ≠ m → a i = b i
    · rw [if_pos h]
      apply 𝕆
      intro i _
      by_cases hi : i = m
      · simp [hi]
      · simp [hi, h i hi]
    · rw [if_neg h]
      obtain ⟨i, hh⟩ := not_forall.mp h
      have hi : i ≠ m := fun he => hh (fun hn => (hn he).elim)
      have hab : a i ≠ b i := fun he => hh (fun _ => he)
      exact 𝒾 (𝒤 i) (by simp [hi, hab])
  change (∑ a : ι → Fin L, ∑ b : ι → Fin L, c a * c b *
    ∏ i : ι, (if some i = some m then (1 : ℝ) * 1 else if a i = b i then 1 else 0)) = _
  simp_rw [hprod, mul_assoc, ← 𝒩]
  have hinner (a : ι → Fin L) :
      (∑ b : ι → Fin L, c b * (if ∀ i, i ≠ m → a i = b i then 1 else 0)) =
        ∑ j : Fin L, c (𝒡 a m j) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← 𝒼]
    exact sum_agree_off_coordinate a m c
  simp_rw [hinner]
  let U := (𝒞 : Finset (ι → Fin L)).filter (fun a => a m = j₀)
  let e : (ι → Fin L) ≃ U × Fin L :=
    { toFun := fun a => (⟨𝒡 a m j₀, by simp [U]⟩, a m)
      invFun := fun af => 𝒡 af.1 m af.2
      left_inv := fun a => by
        funext i
        by_cases hi : i = m <;> simp [hi, 𝓀]
      right_inv := fun af => by
        apply Prod.ext
        · apply Subtype.ext
          funext i
          have ha : (af.1 : ι → Fin L) m = j₀ := (𝒜.mp af.1.2).2
          by_cases hi : i = m <;> simp [hi, ha, 𝓀]
        · simp }
  have heq : (∑ a : ι → Fin L, c a * ∑ j : Fin L, c (𝒡 a m j)) =
      ∑ af : U × Fin L, c (𝒡 af.1 m af.2) *
        ∑ j : Fin L, c (𝒡 af.1 m j) := by
    apply 𝓺 e
    intro a
    change c a * (∑ j : Fin L, c (𝒡 a m j)) =
      c (𝒡 (𝒡 a m j₀) m (a m)) *
        ∑ j : Fin L, c (𝒡 (𝒡 a m j₀) m j)
    simp [𝕯]
  rw [heq, 𝓒]
  change _ = ∑ a ∈ U, _
  rw [𝕅 U (fun _ => Iff.rfl)]
  refine 𝒠 rfl (fun a _ => ?_)
  change (∑ y : Fin L, c (𝒡 (a : ι → Fin L) m y) *
    ∑ j : Fin L, c (𝒡 (a : ι → Fin L) m j)) = _
  rw [← 𝒻, pow_two]

lemma localSieveCoeff_sum_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 2 ≤ p) (d : Finset ι) :
    (∑ r : Finset ι, |localSieveCoeff p r d|) ≤ (1 + (p - 1)⁻¹) ^ 𝒬 ι := by
  classical
  let w := (p - 1)⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (by linarith)
  by_cases hd : d.card ≤ 1
  · rcases card_le_one_cases hd with (rfl | ⟨i, rfl⟩)
    · rw [← sum_pow_card_finset w]
      refine 𝒥 (fun r _ => ?_)
      unfold localSieveCoeff
      split
      · rw [ă, pow_zero, mul_one, abs_of_nonneg (pow_nonneg hw _)]
      · rw [abs_zero]
        exact pow_nonneg hw _
    · rw [𝓔 ({i} : Finset ι)]
      · have he : w * p = 1 + w := by
          unfold w
          field_simp [show p - 1 ≠ 0 by linarith]
          ring
        simp only [localSieveCoeff, 𝖞, le_refl, 𝔨, and_self,
          if_true, pow_one, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ (p - 1)⁻¹ from hw), abs_of_nonneg (show 0 ≤ p by linarith)]
        change w * p ≤ (1 + w) ^ 𝒬 ι
        rw [he]
        apply le_self_pow₀ (by linarith)
        exact Nat.ne_of_gt (𝔰.mpr ⟨i⟩)
      · intro r _ hr
        have h : ¬ (r.card ≤ 1 ∧ ({i} : Finset ι) ⊆ r) := by
          rintro ⟨hc, hsub⟩
          exact hr (𝓲 hsub (by simpa using hc)).symm
        rw [localSieveCoeff, if_neg h, abs_zero]
      · simp
  · have hz : ∀ r : Finset ι, localSieveCoeff p r d = 0 := by
      intro r
      unfold localSieveCoeff
      rw [if_neg (fun h => hd ((𝒿 h.2).trans h.1))]
    simp only [hz, abs_zero, 𝕿]
    exact pow_nonneg (by linarith) _

lemma expandedSieveWeight_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (hT : ∀ p ∈ T, 2 ≤ p) (y : (T → Finset ι) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hy : ∀ r, |y r| ≤ C) (d : T → Finset ι) :
    |expandedSieveWeight (fun p : T => (p : ℕ)) y d| ≤
      C * (∏ p : T, (1 + localPrimeWeight p)) ^ 𝒬 ι := by
  classical
  unfold expandedSieveWeight
  calc
      _ ≤ ∑ r : T → Finset ι, |y r * ∏ p : T, localSieveCoeff (p : ℕ) (r p) (d p)| := 𝓛 _ _
      _ ≤ ∑ r : T → Finset ι, C * ∏ p : T, |localSieveCoeff (p : ℕ) (r p) (d p)| := by
        refine 𝒥 (fun r _ => ?_)
        rw [abs_mul, 𝕚]
        exact mul_le_mul_of_nonneg_right (hy r) (𝒷 (fun _ _ => abs_nonneg _))
      _ = C * ∏ p : T, (∑ a : Finset ι, |localSieveCoeff (p : ℕ) a (d p)|) := by
        rw [← 𝒩, ← 𝓗 (fun (p : T) (r : Finset ι) =>
          |localSieveCoeff (p : ℕ) r (d p)|)]
      _ ≤ _ := by
        rw [← 𝓡]
        apply mul_le_mul_of_nonneg_left _ hC
        refine 𝓍 (fun p _ => 𝒵 (fun _ _ => abs_nonneg _)) (fun p _ => ?_)
        exact localSieveCoeff_sum_abs_le (by exact_mod_cast hT p p.2) (d p)

lemma selectorPrimes_union_value_le {T : Finset ℕ} (hT : ∀ p ∈ T, 0 < p)
    (s t : Finset T) :
    primeSubsetValue (s ∪ t) ≤ primeSubsetValue s * primeSubsetValue t := by
  classical
  have he := 𝖃 (s₁ := s) (s₂ := t) (f := fun p : T => (p : ℕ))
  change primeSubsetValue (s ∪ t) * primeSubsetValue (s ∩ t) =
    primeSubsetValue s * primeSubsetValue t at he
  rw [← he]
  exact Nat.le_mul_of_pos_right _ (𝓋 (fun p _ => hT p p.2))

noncomputable def coefficientBound {α : Type*} [Fintype α] (c : α → ℝ) : ℝ :=
  1 + ∑ a : α, |c a|

lemma coefficientBound_pos {α : Type*} [Fintype α] (c : α → ℝ) :
    0 < coefficientBound c := by
  unfold coefficientBound
  linarith [𝒵 (s := (𝒞 : Finset α)) (fun a _ => abs_nonneg (c a))]

lemma abs_coeff_le_bound {α : Type*} [Fintype α] (c : α → ℝ) (a : α) :
    |c a| ≤ coefficientBound c :=
  (𝔵 (fun a _ => abs_nonneg (c a)) (𝒤 a)).trans
    (by unfold coefficientBound; linarith)

noncomputable def sieveEulerProduct (W : ℕ) (R : ℝ) : ℝ :=
  ∏ p ∈ siftedPrimes W R, (1 + localPrimeWeight p)

lemma sieveEulerProduct_ge_one (W : ℕ) (R : ℝ) : 1 ≤ sieveEulerProduct W R := 𝕇 (fun p hp => by linarith [localPrimeWeight_nonneg (siftedPrimes_prime hp)])

lemma sieveEulerProduct_subtype (W : ℕ) (R : ℝ) :
    (∏ p : siftedPrimes W R, (1 + localPrimeWeight p)) = sieveEulerProduct W R :=
  (𝔾 (siftedPrimes W R) (fun _ => Iff.rfl) (fun p => 1 + localPrimeWeight p)).symm

lemma exists_sieveEulerProduct_log_bound {W : ℕ} (hW : 0 < W) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℝ, 2 ≤ R → sieveEulerProduct W R ≤ A * 𝒝 R := by
  obtain ⟨C, hC⟩ := sifted_euler_product_le hW
  let ρ := (W.totient : ℝ) / W
  have hρ : 0 ≤ ρ := by positivity
  let A := 8 * ρ + max C 0 / 𝒝 2 + 1
  have hl₂ : 0 < 𝒝 2 := 𝔇 (by norm_num)
  refine ⟨A, by dsimp [A]; positivity, fun R hR => ?_⟩
  have hl : 0 ≤ 𝒝 R := 𝓥 (by linarith)
  have hc : max C 0 ≤ max C 0 / 𝒝 2 * 𝒝 R := by
    calc
      _ = max C 0 / 𝒝 2 * 𝒝 2 := (div_mul_cancel₀ _ hl₂.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (𝓇 (by norm_num) hR)
        (div_nonneg (le_max_right _ _) hl₂.le)
  have hh : sieveEulerProduct W R ≤ 8 * ρ * 𝒝 R + C := hC R hR
  dsimp [A]
  linarith [le_max_left C 0]

lemma eventual_sieveEulerProduct_le_scale {W L : ℕ} (hW : 0 < W) (hL : 0 < L) :
    ∀ᶠ R : ℝ in atTop, sieveEulerProduct W R ≤ (9 * (L : ℝ)) * boxScale W L R := by
  obtain ⟨C, hC⟩ := sifted_euler_product_le hW
  have hg := (tendsto_boxScale_atTop (L := 1) hW 𝕬).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (2 : ℝ), hg] with R hR hc
  have hmain : sieveEulerProduct W R ≤ 8 * ((W.totient : ℝ) / W) * 𝒝 R + C := hC R hR
  simp only [boxScale, 𝓜, div_one] at hc
  have hl : (L : ℝ) ≠ 0 := 𝓏.mpr hL.ne'
  have he : 9 * (L : ℝ) * boxScale W L R = 9 * ((W.totient : ℝ) / W) * 𝒝 R := by
    unfold boxScale
    calc
      _ = 9 * ((((W.totient : ℝ) / W) * 𝒝 R / L) * L) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hl]; ring
  rw [he]
  linarith only [hc, hmain]

lemma normalized_error_bound {a b A U K C ε : ℝ} {n : ℕ}
    (hU : 0 < U) (hA : 0 ≤ A) (hK : 0 ≤ K) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h : |a - b| ≤ C * A ^ n * ε) (hAK : A ≤ K * U) :
    |a / U ^ n - b / U ^ n| ≤ C * K ^ n * ε := by
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hU _), div_le_iff₀ (pow_pos hU _)]
  calc
    _ ≤ C * A ^ n * ε := h
    _ ≤ C * (K * U) ^ n * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hAK _) hC) hε
    _ = _ := by rw [mul_pow]; ring



noncomputable def sieveModelMomentGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ) (R : ℝ) (q : ℕ → ℝ) (y : (siftedPrimes W R → Finset ι) → ℝ) (m : Option ι) : ℝ :=
  ∑ a : siftedPrimes W R → Finset ι × Finset ι, y (fun p => (a p).1) * y (fun p => (a p).2) *
    ∏ p : siftedPrimes W R, sieveKernelGen (p : ℕ) (q p) m (a p)

lemma exists_sieve_model_approximation_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (hL : 0 < L) (c : (ι → Fin L) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 5 ≤ D ∧ ∀ W : ℕ, 0 < W → (∀ p ≤ D, p.Prime → p ∣ W) →
      ∀ᶠ R : ℝ in atTop, ∀ m : Option ι, ∀ q : ℕ → ℝ,
        (∀ p ∈ siftedPrimes W R, (p : ℝ) - 2 ≤ q p ∧ q p ≤ (p : ℝ)) →
        |sieveModelMomentGen W R q (boxArrayWeight R c) m / boxScale W L R ^ sieveDegree m -
          boxMomentPolynomial c m (fun _ => 1)| ≤ ε := by
  classical
  let C := coefficientBound c
  let K : ℝ := 12 * 𝒬 (Finset ι × Finset ι)
  let B : ℝ := C ^ 2 * (9 * (L : ℝ)) ^ (𝒬 ι + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht : Tendsto (fun D : ℕ => K / (D : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop K
  have ht' : Tendsto (fun D : ℕ => B * (𝓭 (K / (D : ℝ)) - 1)) atTop (𝓝 0) := by
    have he := Ć.comp ht
    simpa only [𝕰, sub_self, mul_zero] using (he.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul B
  obtain ⟨D, hD, hsmall⟩ := ((eventually_ge_atTop (5 : ℕ)).and
    (ht'.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by linarith)))).exists
  refine ⟨D, hD, fun W hW hWD => ?_⟩
  apply eventually_all.mpr
  intro m
  let n := sieveDegree m
  let U := boxScale W L
  let Tail := 𝓭 (K / (D : ℝ)) - 1
  have hTail : 0 ≤ Tail := sub_nonneg.mpr (Ē.mpr (by dsimp [K]; positivity))
  have hK : (1 : ℝ) ≤ 9 * (L : ℝ) := by
    have hh : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hn : n ≤ 𝒬 ι + 1 := by cases m <;> simp [n, sieveDegree]
  have hlim := tendsto_normalized_boxMoment hW c m
  have herr : ∀ᶠ R : ℝ in atTop,
      |boxMomentPolynomial c m (fun j => boxMass W R j / U R) -
        boxMomentPolynomial c m (fun _ => 1)| < ε / 2 := by
    simpa only [Ė] using Metric.tendsto_nhds.mp hlim _ (show (0 : ℝ) < ε / 2 by linarith)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventual_sieveEulerProduct_le_scale hW hL, herr]
    with R hR hA hlimR
  intro q hq
  have hU : 0 < U R := boxScale_pos hW hL hR
  have hUn : 0 < U R ^ n := pow_pos hU _
  have hC : 0 ≤ C := (coefficientBound_pos c).le
  let T := siftedPrimes W R
  let v : (T → Finset ι × Finset ι) → ℝ := fun z =>
    boxArrayWeight R c (fun p => (z p).1) * boxArrayWeight R c (fun p => (z p).2)
  have hv : ∀ z, |v z| ≤ C ^ 2 := by
    intro z
    dsimp only [v]
    rw [abs_mul, pow_two]
    exact mul_le_mul
      (abs_tupleBoxWeight_le hR.le c hC (abs_coeff_le_bound c) _)
      (abs_tupleBoxWeight_le hR.le c hC (abs_coeff_le_bound c) _) (abs_nonneg _) hC
  have h := global_sieve_kernel_difference_gen hD hWD R m q hq v (sq_nonneg C) hv
  have hd : (∑ z : T → Finset ι × Finset ι, v z *
      ∏ p : T, sieveDiagonal (localPrimeWeight p) m (z p)) = boxMomentPolynomial c m (boxMass W R) :=
    diagonal_eq_boxMomentPolynomial hR.le c m
  rw [hd] at h
  have hlhs : |sieveModelMomentGen W R q (boxArrayWeight R c) m -
      boxMomentPolynomial c m (boxMass W R)| ≤ C ^ 2 * sieveEulerProduct W R ^ n * Tail := h
  have hpoly : boxMomentPolynomial c m (fun j => boxMass W R j / U R) =
      boxMomentPolynomial c m (boxMass W R) / U R ^ n := by
    have he : boxMass W R = fun j : Fin L => U R * (boxMass W R j / U R) := by
      funext j
      rw [mul_div_left_comm, div_self hU.ne', mul_one]
    have hm := boxMomentPolynomial_scale c m (U R) (fun j => boxMass W R j / U R)
    rw [← he] at hm
    exact (eq_div_iff hUn.ne').mpr (by rw [mul_comm]; exact hm.symm)
  have hnorm := normalized_error_bound hU (le_trans zero_le_one (sieveEulerProduct_ge_one W R))
    (zero_le_one.trans hK) (sq_nonneg C) hTail hlhs hA
  rw [← hpoly] at hnorm
  have hnorm' : _ ≤ B * Tail := hnorm.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hn) (sq_nonneg C)) hTail)
  have htri := abs_sub_le
    (sieveModelMomentGen W R q (boxArrayWeight R c) m / U R ^ n)
    (boxMomentPolynomial c m (fun j => boxMass W R j / U R))
    (boxMomentPolynomial c m (fun _ => 1))
  exact htri.trans (by linarith only [hnorm', hlimR, hsmall])

end MaynardCore


/-
Section 3 (Part 1): Primorial, admissibility of {n} ∪ {36^i n + 1 : 1 ≤ i ≤ 105},
Brun's pure sieve identities and Chernoff tail bound, Weierstrass inequality,
totient multiplication, CRT product characterization, and elementary helpers.
-/

namespace MaynardBrun

open Finset Filter

/- ### 3A. Fixed Primorial, Admissibility, and Linear Form Roots -/

def primorialUpTo (D : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 D).filter Nat.Prime, p

lemma primorialUpTo_pos (D : ℕ) : 0 < primorialUpTo D :=
  Finset.prod_pos fun _ hp => (mem_filter.mp hp).2.pos

lemma dvd_primorialUpTo {D p : ℕ} (hp : p.Prime) (hD : p ≤ D) : p ∣ primorialUpTo D :=
  Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hD⟩, hp⟩)

lemma prime_dvd_primorialUpTo_iff {D p : ℕ} (hp : p.Prime) :
    p ∣ primorialUpTo D ↔ p ≤ D := by
  constructor
  · intro hd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have hq_p : q.Prime := (mem_filter.mp hq).2
    have hq_le : q ≤ D := (mem_Icc.mp (mem_filter.mp hq).1).2
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_p).mp hpq
    omega
  · exact dvd_primorialUpTo hp

lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [prod_insert hps]
    have hp : p.Prime := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs' q hq)).mpr (fun h => hps (h ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs'⟩

lemma primorialUpTo_squarefree (D : ℕ) : Squarefree (primorialUpTo D) :=
  squarefree_prod_primes _ (fun _ hp => (mem_filter.mp hp).2)

lemma exists_admissible_residue_prime {p : ℕ} (hp : p.Prime) :
    ∃ r : ℕ, ¬ p ∣ r ∧ ∀ i ∈ Icc 1 105, ¬ p ∣ (36 ^ i * r + 1) := by
  by_cases h2 : p = 2
  · subst h2
    refine ⟨1, by decide, fun i hi => ?_⟩
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hd : 2 ∣ 36 ^ i := dvd_pow (by decide : 2 ∣ 36) (by omega)
    intro h
    have : 2 ∣ 1 := (Nat.dvd_add_right (by simpa using hd)).mp h
    omega
  · by_cases h3 : p = 3
    · subst h3
      refine ⟨1, by decide, fun i hi => ?_⟩
      have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
      have hd : 3 ∣ 36 ^ i := dvd_pow (by decide : 3 ∣ 36) (by omega)
      intro h
      have : 3 ∣ 1 := (Nat.dvd_add_right (by simpa using hd)).mp h
      omega
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      haveI : Fact p.Prime := ⟨hp⟩
      let U : Finset (ZMod p) := (univ : Finset (ZMod p)).filter (· ≠ 0)
      let negSq : ZMod p → ZMod p := fun x => -(x ^ 2)
      let Q : Finset (ZMod p) := U.image negSq
      let Bad : Finset (ZMod p) := insert 0 Q
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
        have := Nat.le_of_dvd (by decide) hd
        omega
      have h6ne : (6 : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ 2 * 3 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using h)
        rcases hp.dvd_mul.mp hd with h2' | h3'
        · have := Nat.le_of_dvd (by decide) h2'; omega
        · have := Nat.le_of_dvd (by decide) h3'; omega
      have hfib : ∀ y ∈ Q, 2 ≤ (U.filter (fun u => negSq u = y)).card := by
        intro y hy
        obtain ⟨x, hxU, hxy⟩ := mem_image.mp hy
        have hx0 : x ≠ 0 := (mem_filter.mp hxU).2
        have hnegx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
        have hne : x ≠ -x := by
          intro h
          have : (2 : ZMod p) * x = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).elim h2ne hx0
        have hsub : ({x, -x} : Finset (ZMod p)) ⊆ U.filter (fun u => negSq u = y) := by
          intro u hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact mem_filter.mpr ⟨hxU, hxy⟩
          · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hnegx0⟩, ?_⟩
            dsimp only [negSq] at hxy ⊢
            rw [neg_sq, hxy]
        have hpair : ({x, -x} : Finset (ZMod p)).card = 2 := card_pair hne
        exact hpair ▸ card_le_card hsub
      have h2Q : 2 * Q.card ≤ U.card := by
        have hsum : ∑ y ∈ Q, (U.filter (fun u => negSq u = y)).card = U.card := by
          simpa only [Q] using (Finset.card_eq_sum_card_image negSq U).symm
        calc
          2 * Q.card = ∑ _y ∈ Q, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ y ∈ Q, (U.filter (fun u => negSq u = y)).card := sum_le_sum hfib
          _ = U.card := hsum
      have hUcard : U.card = p - 1 := by
        have hcompl : U = (univ : Finset (ZMod p)).erase 0 := by
          ext z; simp [U, and_comm]
        rw [hcompl, card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
      have hBad_lt : Bad.card < p := by
        have h1 : Bad.card ≤ Q.card + 1 := card_insert_le 0 Q
        omega
      have hne_univ : Bad ≠ univ := by
        intro h
        have := congrArg Finset.card h
        rw [card_univ, ZMod.card] at this
        omega
      obtain ⟨z, hz⟩ : ∃ z : ZMod p, z ∉ Bad := by
        by_contra hall
        push_neg at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      refine ⟨z.val, ?_, ?_⟩
      · intro hd
        have hz0 : (z.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff z.val p).mpr hd
        rw [ZMod.natCast_zmod_val] at hz0
        exact hz (hz0 ▸ mem_insert_self 0 Q)
      · intro i _ hd
        have heq : ((36 ^ i * z.val + 1 : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr hd
        push_cast at heq
        rw [ZMod.natCast_zmod_val] at heq
        have h36 : (36 : ZMod p) = (6 : ZMod p) ^ 2 := by norm_num
        rw [h36, ← pow_mul, mul_comm 2 i, pow_mul] at heq
        let a : ZMod p := (6 : ZMod p) ^ i
        have ha : a ≠ 0 := pow_ne_zero i h6ne
        have hu0 : a⁻¹ ≠ 0 := inv_ne_zero ha
        have hza : z = -(a⁻¹ ^ 2) := by
          have h1 : a ^ 2 * z = -1 := eq_neg_of_add_eq_zero_left heq
          have h2 : a⁻¹ ^ 2 * (a ^ 2 * z) = a⁻¹ ^ 2 * (-1) := congrArg (a⁻¹ ^ 2 * ·) h1
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul, mul_neg, mul_one] at h2
          exact h2
        have hzQ : z ∈ Q := mem_image.mpr ⟨a⁻¹, mem_filter.mpr ⟨mem_univ _, hu0⟩, hza.symm⟩
        exact hz (mem_insert_of_mem hzQ)

lemma exists_admissible_residue (D : ℕ) :
    ∃ ν : ℕ, ν.Coprime (primorialUpTo D) ∧
      ∀ i ∈ Icc 1 105, (36 ^ i * ν + 1).Coprime (primorialUpTo D) := by
  classical
  let S : Finset ℕ := (Icc 1 D).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hex : ∀ p : ℕ, ∃ r : ℕ, p.Prime → ¬ p ∣ r ∧ ∀ i ∈ Icc 1 105, ¬ p ∣ (36 ^ i * r + 1) := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨r, hr1, hr2⟩ := exists_admissible_residue_prime hp
      exact ⟨r, fun _ => ⟨hr1, hr2⟩⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose r hr using hex
  have hpair : (S : Set ℕ).Pairwise (fun p q => p.Coprime q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq
  have hne0 : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).ne_zero
  let cr := Nat.chineseRemainderOfFinset r id S hne0 hpair
  refine ⟨cr.val, ?_, ?_⟩
  · refine Nat.Coprime.prod_right fun p hp => ?_
    have hmod : cr.val ≡ r p [MOD p] := cr.property p hp
    refine ((hS p hp).coprime_iff_not_dvd.mpr ?_).symm
    rw [Nat.dvd_iff_mod_eq_zero, hmod, ← Nat.dvd_iff_mod_eq_zero]
    exact (hr p (hS p hp)).1
  · intro i hi
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hmod : 36 ^ i * cr.val + 1 ≡ 36 ^ i * r p + 1 [MOD p] :=
      ((cr.property p hp).mul_left (36 ^ i)).add_right 1
    refine ((hS p hp).coprime_iff_not_dvd.mpr ?_).symm
    rw [Nat.dvd_iff_mod_eq_zero, hmod, ← Nat.dvd_iff_mod_eq_zero]
    exact (hr p (hS p hp)).2 i hi

lemma not_dvd_self_and_form {p i n : ℕ} (hp : p.Prime)
    (h1 : p ∣ n) (h2 : p ∣ 36 ^ i * n + 1) : False := by
  have hd : p ∣ 36 ^ i * n := dvd_mul_of_dvd_right h1 (36 ^ i)
  exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp h2)

lemma not_dvd_both_forms {p i j n : ℕ} (hp : p.Prime) (hpbig : 36 ^ 105 < p)
    (hi : i ∈ Icc 1 105) (hj : j ∈ Icc 1 105) (hij : i ≠ j)
    (h1 : p ∣ 36 ^ i * n + 1) (h2 : p ∣ 36 ^ j * n + 1) : False := by
  have haux : ∀ a b : ℕ, a ∈ Icc 1 105 → b ∈ Icc 1 105 → a < b →
      p ∣ 36 ^ a * n + 1 → p ∣ 36 ^ b * n + 1 → False := by
    intro a b ha hb hab hpa hpb
    have ha1 := (mem_Icc.mp ha).1
    have hb2 := (mem_Icc.mp hb).2
    let d := b - a
    have hd1 : 1 ≤ d := by omega
    have hd104 : d ≤ 104 := by omega
    have hpow : 1 ≤ 36 ^ d := Nat.one_le_pow d 36 (by decide)
    have heq : 36 ^ d * (36 ^ a * n + 1) = (36 ^ b * n + 1) + (36 ^ d - 1) := by
      have hmul : 36 ^ d * 36 ^ a = 36 ^ b := by
        rw [← pow_add, show d + a = b by omega]
      calc
        36 ^ d * (36 ^ a * n + 1) = (36 ^ d * 36 ^ a) * n + 36 ^ d := by ring
        _ = 36 ^ b * n + (1 + (36 ^ d - 1)) := by rw [hmul]; omega
        _ = (36 ^ b * n + 1) + (36 ^ d - 1) := by omega
    have hmul_dvd : p ∣ 36 ^ d * (36 ^ a * n + 1) := dvd_mul_of_dvd_right hpa _
    rw [heq] at hmul_dvd
    have hsub_dvd : p ∣ 36 ^ d - 1 := (Nat.dvd_add_right hpb).mp hmul_dvd
    have hsub_pos : 0 < 36 ^ d - 1 := by
      have : 36 ≤ 36 ^ d := by
        calc 36 = 36 ^ 1 := (pow_one 36).symm
          _ ≤ 36 ^ d := Nat.pow_le_pow_right (by decide) hd1
      omega
    have hle : p ≤ 36 ^ d - 1 := Nat.le_of_dvd hsub_pos hsub_dvd
    have hlt : 36 ^ d ≤ 36 ^ 105 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact haux i j hi hj hlt h1 h2
  · exact haux j i hj hi hgt h2 h1

noncomputable def formRoot (p i : ℕ) : ℕ :=
  (-(((36 : ZMod p) ^ i)⁻¹)).val

lemma dvd_form_iff_modEq_formRoot {p i n : ℕ} (hp : p.Prime) (hpbig : 36 ^ 105 < p) :
    p ∣ 36 ^ i * n + 1 ↔ n ≡ formRoot p i [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h36ne : (36 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 36 := (ZMod.natCast_eq_zero_iff 36 p).mp (by simpa using h)
    have hle : p ≤ 36 := Nat.le_of_dvd (by decide) hd
    have : 36 ≤ 36 ^ 105 := by
      calc 36 = 36 ^ 1 := (pow_one 36).symm
        _ ≤ 36 ^ 105 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hpowne : (36 : ZMod p) ^ i ≠ 0 := pow_ne_zero i h36ne
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff]
  unfold formRoot
  rw [ZMod.natCast_zmod_val]
  push_cast
  constructor
  · intro h
    have h1 : (36 : ZMod p) ^ i * (n : ZMod p) = -1 := eq_neg_of_add_eq_zero_left h
    have h2 : ((36 : ZMod p) ^ i)⁻¹ * ((36 : ZMod p) ^ i * (n : ZMod p)) =
        ((36 : ZMod p) ^ i)⁻¹ * (-1) := congrArg (((36 : ZMod p) ^ i)⁻¹ * ·) h1
    rw [← mul_assoc, inv_mul_cancel₀ hpowne, one_mul, mul_neg, mul_one] at h2
    exact h2
  · intro h
    rw [h, mul_neg, mul_inv_cancel₀ hpowne, neg_add_cancel]

/- ### 3B. Brun's Pure Sieve, Chernoff Tail, and Weierstrass Inequality -/

lemma brun_alternating_binom (t M : ℕ) :
    ∑ j ∈ range (M + 1), (-1 : ℝ) ^ j * ((t + 1).choose j : ℝ) =
      (-1 : ℝ) ^ M * (t.choose M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    rw [pow_succ]
    ring

lemma brun_sum_eq_alternating {α : Type*} [DecidableEq α] (S : Finset α) (M : ℕ) :
    (∑ e ∈ S.powerset.filter (fun e => e.card ≤ M), (-1 : ℝ) ^ e.card) =
      ∑ j ∈ range (M + 1), (-1 : ℝ) ^ j * (S.card.choose j : ℝ) := by
  have hunion : S.powerset.filter (fun e => e.card ≤ M) =
      (range (M + 1)).biUnion (fun j => S.powersetCard j) := by
    ext e
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · intro ⟨hes, hcard⟩
      exact ⟨e.card, Nat.lt_succ_of_le hcard, hes, rfl⟩
    · rintro ⟨j, hj, hes, rfl⟩
      exact ⟨hes, Nat.lt_succ_iff.mp hj⟩
  have hdisj : Set.PairwiseDisjoint (range (M + 1) : Set ℕ) (fun j => S.powersetCard j) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    exact hij ((mem_powersetCard.mp hei).2.symm.trans (mem_powersetCard.mp hej).2)
  rw [hunion, sum_biUnion hdisj]
  refine sum_congr rfl fun j _ => ?_
  have hconst : ∑ e ∈ S.powersetCard j, (-1 : ℝ) ^ e.card =
      ∑ _e ∈ S.powersetCard j, (-1 : ℝ) ^ j :=
    sum_congr rfl fun e he => by rw [(mem_powersetCard.mp he).2]
  rw [hconst, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

lemma brun_sum_empty {α : Type*} [DecidableEq α] (M : ℕ) :
    (∑ e ∈ (∅ : Finset α).powerset.filter (fun e => e.card ≤ M), (-1 : ℝ) ^ e.card) = 1 := by
  rw [brun_sum_eq_alternating, card_empty]
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj0
    cases j with
    | zero => exact (hj0 rfl).elim
    | succ k => simp
  · intro h; exact (h (mem_range.mpr (Nat.zero_lt_succ M))).elim

lemma brun_sum_nonneg_of_even {α : Type*} [DecidableEq α] (S : Finset α) (r : ℕ) :
    0 ≤ ∑ e ∈ S.powerset.filter (fun e => e.card ≤ 2 * r), (-1 : ℝ) ^ e.card := by
  by_cases hS : S = ∅
  · subst hS; rw [brun_sum_empty]; norm_num
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hS))
    rw [brun_sum_eq_alternating, ht, brun_alternating_binom]
    rw [pow_mul, neg_one_sq, one_pow, one_mul]
    positivity

lemma brun_sum_nonpos_of_odd_of_nonempty {α : Type*} [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) (r : ℕ) :
    ∑ e ∈ S.powerset.filter (fun e => e.card ≤ 2 * r + 1), (-1 : ℝ) ^ e.card ≤ 0 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hS).ne'
  rw [brun_sum_eq_alternating, ht, brun_alternating_binom]
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hnn : (0 : ℝ) ≤ (t.choose (2 * r + 1) : ℝ) := by positivity
  linarith

lemma prod_one_sub_eq_sum_powerset {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ) :
    ∏ a ∈ S, (1 - w a) = ∑ e ∈ S.powerset, (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a := by
  have h1 : (∏ a ∈ S, (1 - w a)) = ∏ a ∈ S, (1 + (-w a)) :=
    prod_congr rfl fun a _ => sub_eq_add_neg 1 (w a)
  rw [h1, Finset.prod_one_add]
  refine sum_congr rfl fun e _ => ?_
  rw [prod_neg]

lemma brun_chernoff_tail {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) (M : ℕ) :
    |(∑ e ∈ S.powerset.filter (fun e => e.card ≤ M), (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a) -
      ∏ a ∈ S, (1 - w a)| ≤
      (3 : ℝ)⁻¹ ^ (M + 1) * (∏ a ∈ S, (1 + w a)) ^ 3 := by
  rw [prod_one_sub_eq_sum_powerset]
  have hsplit := sum_filter_add_sum_filter_not S.powerset (fun e => e.card ≤ M)
    (fun e => (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a)
  have hdiff : (∑ e ∈ S.powerset.filter (fun e => e.card ≤ M), (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a) -
      (∑ e ∈ S.powerset, (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a) =
      -(∑ e ∈ S.powerset.filter (fun e => ¬ e.card ≤ M), (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a) := by
    linarith
  rw [hdiff, abs_neg]
  calc
    |∑ e ∈ S.powerset.filter (fun e => ¬ e.card ≤ M), (-1 : ℝ) ^ e.card * ∏ a ∈ e, w a|
        ≤ ∑ e ∈ S.powerset.filter (fun e => ¬ e.card ≤ M), |(-1 : ℝ) ^ e.card * ∏ a ∈ e, w a| :=
          abs_sum_le_sum_abs _ _
    _ = ∑ e ∈ S.powerset.filter (fun e => ¬ e.card ≤ M), ∏ a ∈ e, w a := by
          refine sum_congr rfl fun e he => ?_
          have hes : e ⊆ S := mem_powerset.mp (mem_filter.mp he).1
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (prod_nonneg fun a ha => hw a (hes ha))]
    _ ≤ ∑ e ∈ S.powerset.filter (fun e => ¬ e.card ≤ M),
          (3 : ℝ)⁻¹ ^ (M + 1) * ∏ a ∈ e, (3 * w a) := by
          refine sum_le_sum fun e he => ?_
          have hes : e ⊆ S := mem_powerset.mp (mem_filter.mp he).1
          have hgt : M + 1 ≤ e.card := Nat.succ_le_of_lt (not_le.mp (mem_filter.mp he).2)
          rw [prod_mul_distrib, prod_const, ← mul_assoc]
          have h1 : (1 : ℝ) ≤ (3 : ℝ)⁻¹ ^ (M + 1) * (3 : ℝ) ^ e.card := by
            calc
              (1 : ℝ) = (3 : ℝ)⁻¹ ^ (M + 1) * (3 : ℝ) ^ (M + 1) := by
                rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
              _ ≤ (3 : ℝ)⁻¹ ^ (M + 1) * (3 : ℝ) ^ e.card := by
                gcongr; norm_num
          calc
            ∏ a ∈ e, w a = 1 * ∏ a ∈ e, w a := (one_mul _).symm
            _ ≤ ((3 : ℝ)⁻¹ ^ (M + 1) * (3 : ℝ) ^ e.card) * ∏ a ∈ e, w a :=
              mul_le_mul_of_nonneg_right h1 (prod_nonneg fun a ha => hw a (hes ha))
    _ ≤ ∑ e ∈ S.powerset, (3 : ℝ)⁻¹ ^ (M + 1) * ∏ a ∈ e, (3 * w a) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e he _ =>
            mul_nonneg (by positivity) (prod_nonneg fun a ha =>
              mul_nonneg (by norm_num) (hw a (mem_powerset.mp he ha))))
    _ = (3 : ℝ)⁻¹ ^ (M + 1) * ∏ a ∈ S, (1 + 3 * w a) := by
          rw [← mul_sum, ← Finset.prod_one_add]
    _ ≤ (3 : ℝ)⁻¹ ^ (M + 1) * (∏ a ∈ S, (1 + w a)) ^ 3 := by
          rw [← Finset.prod_pow]
          refine mul_le_mul_of_nonneg_left (prod_le_prod (fun a ha => ?_) (fun a ha => ?_)) (by positivity)
          · linarith [hw a ha]
          · have hwa := hw a ha
            nlinarith [sq_nonneg (w a)]

lemma one_sub_sum_le_prod_one_sub {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf0 : ∀ a ∈ S, 0 ≤ f a) (hf1 : ∀ a ∈ S, f a ≤ 1) :
    1 - ∑ a ∈ S, f a ≤ ∏ a ∈ S, (1 - f a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [sum_insert has, prod_insert has]
    have ha0 := hf0 a (mem_insert_self a s)
    have ha1 := hf1 a (mem_insert_self a s)
    have hs0 : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf0 b (mem_insert_of_mem hb)
    have hs1 : ∀ b ∈ s, f b ≤ 1 := fun b hb => hf1 b (mem_insert_of_mem hb)
    have hsum_nn : 0 ≤ ∑ b ∈ s, f b := sum_nonneg hs0
    have hih := ih hs0 hs1
    calc
      1 - (f a + ∑ b ∈ s, f b)
          ≤ (1 - f a) * (1 - ∑ b ∈ s, f b) := by nlinarith [mul_nonneg ha0 hsum_nn]
      _ ≤ (1 - f a) * ∏ b ∈ s, (1 - f b) := mul_le_mul_of_nonneg_left hih (by linarith)

/- ### 3C. Totient, CRT Product, and Elementary Inequality Helpers -/

lemma totient_mul_36_pow {d : ℕ} (h2 : 2 ∣ d) (h3 : 3 ∣ d) (i : ℕ) :
    (36 ^ i * d).totient = 36 ^ i * d.totient := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h2' : 2 ∣ 36 ^ i * d := dvd_mul_of_dvd_right h2 _
    have h3' : 3 ∣ 36 ^ i * d := dvd_mul_of_dvd_right h3 _
    have hstep : ∀ n : ℕ, 2 ∣ n → 3 ∣ n → (36 * n).totient = 36 * n.totient := by
      intro n hn2 hn3
      have h1 : (2 * n).totient = 2 * n.totient := Nat.totient_mul_of_prime_of_dvd Nat.prime_two hn2
      have h2' : (2 * (2 * n)).totient = 2 * (2 * n).totient :=
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_right hn2 2)
      have h3' : (3 * (2 * (2 * n))).totient = 3 * (2 * (2 * n)).totient :=
        Nat.totient_mul_of_prime_of_dvd Nat.prime_three (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hn3 2) 2)
      have h4' : (3 * (3 * (2 * (2 * n)))).totient = 3 * (3 * (2 * (2 * n))).totient :=
        Nat.totient_mul_of_prime_of_dvd Nat.prime_three (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hn3 2) 2) 3)
      have heq : 36 * n = 3 * (3 * (2 * (2 * n))) := by ring
      rw [heq, h4', h3', h2', h1]; ring
    rw [pow_succ', mul_assoc, hstep _ h2' h3', ih]
    ring

lemma nat_div_totient_le_two_pow {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) ≤ (2 : ℝ) ^ n.primeFactors.card := by
  have hprod : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) = (n.totient : ℝ) / (n : ℝ) := by
    have hq := Nat.totient_eq_mul_prod_factors n
    have hcast := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at hcast
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hcast, mul_div_cancel_left₀ _ hn0]
  have hge : (2 : ℝ)⁻¹ ^ n.primeFactors.card ≤ (n.totient : ℝ) / (n : ℝ) := by
    rw [← hprod, ← prod_const]
    refine prod_le_prod (fun _ _ => by positivity) (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have htot_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n.primeFactors.card) hge
  rw [inv_div, inv_pow, inv_inv] at hinv
  exact hinv

lemma prod_le_sum_pow_card {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∏ i : ι, f i ≤ ∑ i : ι, (f i) ^ Fintype.card ι := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image univ f univ_nonempty
  calc
    ∏ i : ι, f i ≤ ∏ _i : ι, f i₀ :=
      prod_le_prod (fun i _ => hf i) (fun i _ => hi₀ i (mem_univ i))
    _ = (f i₀) ^ Fintype.card ι := by rw [prod_const, card_univ]
    _ ≤ ∑ i : ι, (f i) ^ Fintype.card ι :=
      single_le_sum (f := fun i => (f i) ^ Fintype.card ι) (fun i _ => pow_nonneg (hf i) _) (mem_univ i₀)

lemma modEq_finset_prod_iff {s : Finset ℕ} (hpair : (s : Set ℕ).Pairwise Nat.Coprime)
    {a b : ℕ} :
    a ≡ b [MOD ∏ m ∈ s, m] ↔ ∀ m ∈ s, a ≡ b [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert x s hxs ih =>
    rw [prod_insert hxs]
    have hcop : x.Coprime (∏ m ∈ s, m) :=
      Nat.Coprime.prod_right fun m hm =>
        hpair (mem_insert_self x s) (mem_insert_of_mem hm) (fun h => hxs (h ▸ hm))
    have hpair' : (s : Set ℕ).Pairwise Nat.Coprime :=
      hpair.mono (by intro m hm; exact mem_insert_of_mem hm)
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop, ih hpair']
    simp only [mem_insert, forall_eq_or_imp]

end MaynardBrun

/-
Section 3 (Part 2): CRT sieve table construction (`mkTable`), exact evaluation,
Brun-Maynard factorization, Conditions (1)-(7), and `OMA.solution`.
-/

namespace MaynardBrun

open Finset Filter
open MaynardCore (siftedPrimes siftedPrimes_prime siftedPrimes_not_dvd
  localPrimeWeight localPrimeWeight_nonneg primeSubsetValue transposeSieveSets
  selectorPrimes boxArrayWeight boxArrayWeight_support expandedSieveWeight
  expandedSieveWeight_support expandedSieveWeight_abs_le selectorPrimes_union_value_le
  coefficientBound coefficientBound_pos abs_coeff_le_bound abs_tupleBoxWeight_le
  sieveEulerProduct sieveEulerProduct_ge_one sieveEulerProduct_subtype
  exists_sieveEulerProduct_log_bound boxScale boxScale_pos boxMomentPolynomial
  boxMomentPolynomial_one_none boxMomentPolynomial_one_some sieveDegree
  localPairMeanGen localPairMeanGen_empty localPairMeanGen_union_singleton
  localPairMeanGen_two expanded_modelMoment_gen_eq_kernel sieveModelMomentGen
  exists_sieve_model_approximation_gen siftedPrime_square_tail)

/- ### 3D. Auxiliary Helpers for `Fin 105`, Euler Products, and Totients -/

lemma one_add_nat_mul_le_pow {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    1 + (n : ℝ) * w ≤ (1 + w) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ (n : ℝ) * w := by positivity
    nlinarith

lemma real_prod_le_prod_of_subset_of_one_le {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) {f : α → ℝ} (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← prod_sdiff hst]
  exact le_mul_of_one_le_left
    (prod_nonneg fun x hx => le_trans zero_le_one (hf x (hst hx)))
    (one_le_prod fun x hx => hf x (sdiff_subset hx))

lemma modEq_coprime_iff {a b m : ℕ} (h : a ≡ b [MOD m]) : a.Coprime m ↔ b.Coprime m := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm a m, Nat.gcd_comm b m, Nat.gcd_rec m a, Nat.gcd_rec m b, h]

lemma totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [prod_insert hps, prod_insert hps]
    have hp : p.Prime := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs' q hq)).mpr (fun h => hps (h ▸ hq))
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, ih hs']

lemma boxMomentPolynomial_some_eq_of_perm {L : ℕ} (hL : 0 < L)
    (c : (Fin 105 → Fin L) → ℝ)
    (hperm : ∀ (σ : Equiv.Perm (Fin 105)) (a : Fin 105 → Fin L), c (a ∘ σ) = c a)
    (m : Fin 105) :
    boxMomentPolynomial c (some m) (fun _ => 1) =
      ∑ a ∈ (univ : Finset (Fin 105 → Fin L)).filter (fun a => a ⟨0, by decide⟩ = ⟨0, hL⟩),
        (∑ j : Fin L, c (Function.update a ⟨0, by decide⟩ j)) ^ 2 := by
  rw [boxMomentPolynomial_one_some c m ⟨0, hL⟩]
  rw [show (⟨0, by decide⟩ : Fin 105) = 0 from rfl]
  let σ : Equiv.Perm (Fin 105) := Equiv.swap (0 : Fin 105) m
  refine sum_nbij' (fun a => a ∘ σ) (fun a => a ∘ σ) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [σ, Function.comp_apply] using (mem_filter.mp ha).2
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [σ, Function.comp_apply] using (mem_filter.mp ha).2
  · intro a _; funext i; simp [σ]
  · intro a _; funext i; simp [σ]
  · intro a _
    refine congrArg (· ^ 2) (sum_congr rfl fun j _ => ?_)
    have hupd : Function.update (a ∘ σ) (0 : Fin 105) j = (Function.update a m j) ∘ σ := by
      funext i
      by_cases hi : i = (0 : Fin 105)
      · subst hi; simp [σ]
      · have hsi : σ i ≠ m := by
          intro h
          apply hi
          have := congrArg σ h
          simpa [σ] using this
        simp [Function.update_of_ne hi, Function.update_of_ne hsi]
    rw [hupd, hperm σ (Function.update a m j)]

noncomputable def singletonToOption {n : ℕ} (s : Finset (Fin n)) : Option (Fin n) :=
  if h : s.Nonempty then some (Classical.choose h) else none

lemma singletonToOption_eq_of_card_le_one {n : ℕ} {s₁ s₂ : Finset (Fin n)}
    (h₁ : s₁.card ≤ 1) (h₂ : s₂.card ≤ 1)
    (heq : singletonToOption s₁ = singletonToOption s₂) :
    s₁ = s₂ := by
  unfold singletonToOption at heq
  by_cases hne1 : s₁.Nonempty
  · by_cases hne2 : s₂.Nonempty
    · rw [dif_pos hne1, dif_pos hne2] at heq
      have hm : Classical.choose hne1 = Classical.choose hne2 := Option.some.inj heq
      have he1 : s₁ = {Classical.choose hne1} :=
        (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (Classical.choose_spec hne1)) (by simpa using h₁)).symm
      have he2 : s₂ = {Classical.choose hne2} :=
        (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (Classical.choose_spec hne2)) (by simpa using h₂)).symm
      rw [he1, he2, hm]
    · rw [dif_pos hne1, dif_neg hne2] at heq
      exact absurd heq (Option.some_ne_none _)
  · by_cases hne2 : s₂.Nonempty
    · rw [dif_neg hne1, dif_pos hne2] at heq
      exact absurd heq.symm (Option.some_ne_none _)
    · rw [not_nonempty_iff_eq_empty.mp hne1, not_nonempty_iff_eq_empty.mp hne2]

lemma local_pair_sum_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℝ} (hw : 0 ≤ w) :
    (∑ ab : Finset ι × Finset ι,
      if (ab.1 ∪ ab.2).card ≤ 1 then (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else w) else 0) ≤
      (1 + w) ^ (3 * Fintype.card ι) := by
  let S₀ : Finset (Finset ι × Finset ι) := {(∅, ∅)}
  let S₁ : Finset (Finset ι × Finset ι) :=
    univ.filter (fun ab => (ab.1 ∪ ab.2).card = 1)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro ab hab0 hab1
    rw [mem_singleton.mp hab0] at hab1
    simp [S₁] at hab1
  have hsum : (∑ ab : Finset ι × Finset ι,
      if (ab.1 ∪ ab.2).card ≤ 1 then (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else w) else 0) =
      1 + (S₁.card : ℝ) * w := by
    rw [← sum_subset (s₁ := S₀ ∪ S₁) (s₂ := univ) (subset_univ _)]
    · rw [sum_union hdisj]
      have h0 : ∑ ab ∈ S₀, (if (ab.1 ∪ ab.2).card ≤ 1 then (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else w) else 0) = 1 := by
        simp [S₀]
      have h1 : ∑ ab ∈ S₁, (if (ab.1 ∪ ab.2).card ≤ 1 then (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else w) else 0) =
          (S₁.card : ℝ) * w := by
        have hpt : ∀ ab ∈ S₁, (if (ab.1 ∪ ab.2).card ≤ 1 then (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else w) else 0) = w := by
          intro ab hab
          have hc : (ab.1 ∪ ab.2).card = 1 := (mem_filter.mp hab).2
          have hne : ab.1 ∪ ab.2 ≠ ∅ := by intro h; rw [h, card_empty] at hc; omega
          rw [if_pos (by omega), if_neg hne]
        rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul]
      rw [h0, h1]
    · intro ab _ hnab
      by_cases hle : (ab.1 ∪ ab.2).card ≤ 1
      · exfalso
        by_cases hem : ab.1 ∪ ab.2 = ∅
        · have hpair : ab = (∅, ∅) := by
            rcases ab with ⟨a, b⟩
            simp only [union_eq_empty] at hem
            rw [hem.1, hem.2]
          exact hnab (mem_union_left _ (mem_singleton.mpr hpair))
        · have hc : (ab.1 ∪ ab.2).card = 1 := by
            have hpos : 0 < (ab.1 ∪ ab.2).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
            omega
          exact hnab (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hc⟩))
      · rw [if_neg hle]
  let trip : ι → Finset (Finset ι × Finset ι) := fun i => {({i}, ∅), (∅, {i}), ({i}, {i})}
  let T₁ : Finset (Finset ι × Finset ι) := (univ : Finset ι).biUnion trip
  have hsub : S₁ ⊆ T₁ := by
    intro ⟨a, b⟩ hab
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (mem_filter.mp hab).2
    refine mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
    have ha : a ⊆ {i} := hi ▸ subset_union_left
    have hb : b ⊆ {i} := hi ▸ subset_union_right
    rcases Finset.subset_singleton_iff.mp ha with rfl | rfl <;>
    rcases Finset.subset_singleton_iff.mp hb with rfl | rfl
    · simp at hi
    · simp [trip]
    · simp [trip]
    · simp [trip]
  have hcard : S₁.card ≤ 3 * Fintype.card ι := by
    have h1 : S₁.card ≤ T₁.card := card_le_card hsub
    have h2 : T₁.card ≤ ∑ i : ι, (trip i).card := card_biUnion_le
    have h3 : ∑ i : ι, (trip i).card ≤ ∑ _i : ι, 3 := by
      refine sum_le_sum fun i _ => ?_
      dsimp only [trip]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    have h4 : ∑ _i : ι, 3 = 3 * Fintype.card ι := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    omega
  rw [hsum]
  calc
    1 + (S₁.card : ℝ) * w ≤ 1 + ((3 * Fintype.card ι : ℕ) : ℝ) * w := by
      have hc : (S₁.card : ℝ) ≤ ((3 * Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hcard
      nlinarith
    _ ≤ (1 + w) ^ (3 * Fintype.card ι) := one_add_nat_mul_le_pow hw (3 * Fintype.card ι)

/- ### 3E. CRT Table Construction and Properties -/

section SieveTable

variable {W : ℕ} {R_s : ℝ}

noncomputable def pairPrimes (d₁ d₂ : siftedPrimes W R_s → Finset (Fin 105)) : Finset (siftedPrimes W R_s) :=
  selectorPrimes d₁ ∪ selectorPrimes d₂

lemma mem_pairPrimes_iff (d₁ d₂ : siftedPrimes W R_s → Finset (Fin 105)) (p : siftedPrimes W R_s) :
    p ∈ pairPrimes d₁ d₂ ↔ d₁ p ∪ d₂ p ≠ ∅ := by
  simp only [pairPrimes, selectorPrimes, mem_union, mem_filter, mem_univ, true_and,
    ne_eq, union_eq_empty, not_and_or]

noncomputable def triplePrimes
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) : Finset (siftedPrimes W R_s) :=
  x.1 ∪ pairPrimes x.2.1 x.2.2

noncomputable def modOf (W : ℕ) {R_s : ℝ}
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) : ℕ :=
  W * primeSubsetValue (triplePrimes x)

lemma modOf_pos (hW : 0 < W)
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) :
    0 < modOf W x :=
  Nat.mul_pos hW (Finset.prod_pos fun p _ => (siftedPrimes_prime p.2).pos)

lemma W_not_mem_image_val (s : Finset (siftedPrimes W R_s)) :
    W ∉ s.image Subtype.val := by
  intro h
  obtain ⟨p, _, hpW⟩ := mem_image.mp h
  exact siftedPrimes_not_dvd p.2 (by rw [hpW])

lemma prod_insert_image_val (s : Finset (siftedPrimes W R_s)) :
    ∏ m ∈ insert W (s.image Subtype.val), m = W * primeSubsetValue s := by
  rw [prod_insert (W_not_mem_image_val s), prod_image (fun _ _ _ _ h => Subtype.ext h)]
  rfl

lemma moduli_ne_zero (hW : 0 < W) (s : Finset (siftedPrimes W R_s)) :
    ∀ m ∈ insert W (s.image Subtype.val), m ≠ 0 := by
  intro m hm
  rcases mem_insert.mp hm with rfl | hm'
  · exact hW.ne'
  · obtain ⟨p, _, rfl⟩ := mem_image.mp hm'
    exact (siftedPrimes_prime p.2).ne_zero

lemma moduli_pairwise_coprime (s : Finset (siftedPrimes W R_s)) :
    ((insert W (s.image Subtype.val) : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact (hab rfl).elim
  · obtain ⟨q, _, rfl⟩ := mem_image.mp hb'
    exact ((siftedPrimes_prime q.2).coprime_iff_not_dvd.mpr (siftedPrimes_not_dvd q.2)).symm
  · obtain ⟨p, _, rfl⟩ := mem_image.mp ha'
    exact (siftedPrimes_prime p.2).coprime_iff_not_dvd.mpr (siftedPrimes_not_dvd p.2)
  · obtain ⟨p, _, rfl⟩ := mem_image.mp ha'
    obtain ⟨q, _, rfl⟩ := mem_image.mp hb'
    exact (Nat.coprime_primes (siftedPrimes_prime p.2) (siftedPrimes_prime q.2)).mpr hab

noncomputable def targetRes (W ν : ℕ) {R_s : ℝ}
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) (m : ℕ) : ℕ :=
  if m = W then ν
  else if h : m ∈ siftedPrimes W R_s then
    if ⟨m, h⟩ ∈ x.1 then 0
    else if hne : (x.2.1 ⟨m, h⟩ ∪ x.2.2 ⟨m, h⟩).Nonempty then
      formRoot m ((Classical.choose hne).val + 1)
    else 0
  else 0

noncomputable def resOf (W ν : ℕ) (hW : 0 < W) {R_s : ℝ}
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) : ℕ :=
  (Nat.chineseRemainderOfFinset (targetRes W ν x) id
    (insert W ((triplePrimes x).image Subtype.val))
    (moduli_ne_zero hW _) (moduli_pairwise_coprime _)).val % modOf W x

lemma resOf_lt (hW : 0 < W) (ν : ℕ)
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) :
    resOf W ν hW x < modOf W x :=
  Nat.mod_lt _ (modOf_pos hW x)

lemma modEq_resOf_iff (hW : 0 < W) (ν : ℕ)
    (hbig : ∀ p ∈ siftedPrimes W R_s, 36 ^ 105 < p)
    {x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))}
    (hcard : ∀ p : siftedPrimes W R_s, (x.2.1 p ∪ x.2.2 p).card ≤ 1)
    (hdisj : ∀ p ∈ x.1, x.2.1 p ∪ x.2.2 p = ∅) (n : ℕ) :
    n ≡ resOf W ν hW x [MOD modOf W x] ↔
      n ≡ ν [MOD W] ∧
      (∀ p ∈ x.1, (p : ℕ) ∣ n) ∧
      (∀ p : siftedPrimes W R_s, ∀ i ∈ x.2.1 p ∪ x.2.2 p, (p : ℕ) ∣ 36 ^ (i.val + 1) * n + 1) := by
  let S := insert W ((triplePrimes x).image Subtype.val)
  let cr := Nat.chineseRemainderOfFinset (targetRes W ν x) id S
    (moduli_ne_zero hW _) (moduli_pairwise_coprime _)
  have hprod : ∏ m ∈ S, m = modOf W x := prod_insert_image_val (triplePrimes x)
  have hcr_mod : resOf W ν hW x ≡ cr.val [MOD modOf W x] := Nat.mod_modEq cr.val (modOf W x)
  have hiff1 : n ≡ resOf W ν hW x [MOD modOf W x] ↔ ∀ m ∈ S, n ≡ targetRes W ν x m [MOD m] := by
    calc
      n ≡ resOf W ν hW x [MOD modOf W x]
          ↔ n ≡ cr.val [MOD modOf W x] := ⟨fun h => h.trans hcr_mod, fun h => h.trans hcr_mod.symm⟩
      _ ↔ n ≡ cr.val [MOD ∏ m ∈ S, m] := by rw [hprod]
      _ ↔ ∀ m ∈ S, n ≡ cr.val [MOD m] := modEq_finset_prod_iff (moduli_pairwise_coprime _)
      _ ↔ ∀ m ∈ S, n ≡ targetRes W ν x m [MOD m] := by
        refine forall₂_congr fun m hm => ?_
        have hcm : cr.val ≡ targetRes W ν x m [MOD m] := cr.property m hm
        exact ⟨fun h => h.trans hcm, fun h => h.trans hcm.symm⟩
  rw [hiff1]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · have := hall W (mem_insert_self W _)
      simpa [targetRes] using this
    · intro p hp
      have hm : (p : ℕ) ∈ S := mem_insert_of_mem (mem_image.mpr ⟨p, mem_union_left _ hp, rfl⟩)
      have hpW : (p : ℕ) ≠ W := fun h => siftedPrimes_not_dvd p.2 (by rw [h])
      have hmod := hall (p : ℕ) hm
      simp only [targetRes, if_neg hpW, dif_pos p.2, if_pos hp] at hmod
      exact Nat.modEq_zero_iff_dvd.mp hmod
    · intro p i hi
      have hne : (x.2.1 p ∪ x.2.2 p).Nonempty := ⟨i, hi⟩
      have hpU : p ∈ pairPrimes x.2.1 x.2.2 := (mem_pairPrimes_iff _ _ p).mpr hne.ne_empty
      have hp_not_e : p ∉ x.1 := fun hpe => hne.ne_empty (hdisj p hpe)
      have hm : (p : ℕ) ∈ S := mem_insert_of_mem (mem_image.mpr ⟨p, mem_union_right _ hpU, rfl⟩)
      have hpW : (p : ℕ) ≠ W := fun h => siftedPrimes_not_dvd p.2 (by rw [h])
      have hmod := hall (p : ℕ) hm
      simp only [targetRes, if_neg hpW, dif_pos p.2, if_neg hp_not_e, dif_pos hne] at hmod
      have heq_i : Classical.choose hne = i :=
        Finset.card_le_one.mp (hcard p) _ (Classical.choose_spec hne) _ hi
      rw [heq_i] at hmod
      exact (dvd_form_iff_modEq_formRoot (siftedPrimes_prime p.2) (hbig p p.2)).mpr hmod
  · rintro ⟨hWmod, he_dvd, hd_dvd⟩ m hm
    rcases mem_insert.mp hm with rfl | hm'
    · simpa [targetRes] using hWmod
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hm'
      have hpW : (p : ℕ) ≠ W := fun h => siftedPrimes_not_dvd p.2 (by rw [h])
      rcases mem_union.mp hp with hpe | hpU
      · simp only [targetRes, if_neg hpW, dif_pos p.2, if_pos hpe]
        exact Nat.modEq_zero_iff_dvd.mpr (he_dvd p hpe)
      · have hne : (x.2.1 p ∪ x.2.2 p).Nonempty :=
          nonempty_iff_ne_empty.mpr ((mem_pairPrimes_iff _ _ p).mp hpU)
        have hp_not_e : p ∉ x.1 := fun hpe => hne.ne_empty (hdisj p hpe)
        simp only [targetRes, if_neg hpW, dif_pos p.2, if_neg hp_not_e, dif_pos hne]
        exact (dvd_form_iff_modEq_formRoot (siftedPrimes_prime p.2) (hbig p p.2)).mp
          (hd_dvd p (Classical.choose hne) (Classical.choose_spec hne))

lemma coprime_form_resOf_iff (hW : 0 < W) {ν : ℕ}
    (hν : ∀ i ∈ Icc 1 105, (36 ^ i * ν + 1).Coprime W)
    (hbig : ∀ p ∈ siftedPrimes W R_s, 36 ^ 105 < p)
    {x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))}
    (hcard : ∀ p : siftedPrimes W R_s, (x.2.1 p ∪ x.2.2 p).card ≤ 1)
    (hdisj : ∀ p ∈ x.1, x.2.1 p ∪ x.2.2 p = ∅)
    (m : Fin 105) :
    (36 ^ (m.val + 1) * resOf W ν hW x + 1).Coprime (36 ^ (m.val + 1) * modOf W x) ↔
      ∀ p : siftedPrimes W R_s, m ∉ x.2.1 p ∪ x.2.2 p := by
  have hself := (modEq_resOf_iff hW ν hbig hcard hdisj (resOf W ν hW x)).mp rfl
  rcases hself with ⟨hWmod, he_dvd, hd_dvd⟩
  have hcop36 : (36 ^ (m.val + 1) * resOf W ν hW x + 1).Coprime (36 ^ (m.val + 1)) := by
    rw [Nat.coprime_comm]
    simpa [mul_comm] using (Nat.coprime_mul_left_add_right (36 ^ (m.val + 1)) (resOf W ν hW x) 1).mpr
      (Nat.coprime_one_right _)
  have hcopW : (36 ^ (m.val + 1) * resOf W ν hW x + 1).Coprime W := by
    have hm1 : m.val + 1 ∈ Icc 1 105 := mem_Icc.mpr ⟨by omega, by omega⟩
    have hmod : 36 ^ (m.val + 1) * resOf W ν hW x + 1 ≡ 36 ^ (m.val + 1) * ν + 1 [MOD W] :=
      (hWmod.mul_left _).add_right 1
    exact (modEq_coprime_iff hmod).mpr (hν (m.val + 1) hm1)
  rw [Nat.coprime_mul_iff_right, and_iff_right hcop36]
  unfold modOf
  rw [Nat.coprime_mul_iff_right, and_iff_right hcopW]
  unfold primeSubsetValue
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro hall p hm_in
    have hpU : p ∈ pairPrimes x.2.1 x.2.2 :=
      (mem_pairPrimes_iff _ _ p).mpr (Finset.nonempty_iff_ne_empty.mp ⟨m, hm_in⟩)
    have hcop_p := hall p (mem_union_right _ hpU)
    have hdvd_p := hd_dvd p m hm_in
    exact (siftedPrimes_prime p.2).coprime_iff_not_dvd.mp hcop_p.symm hdvd_p
  · intro hnot p hp
    refine ((siftedPrimes_prime p.2).coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd_m
    rcases mem_union.mp hp with hpe | hpU
    · exact not_dvd_self_and_form (siftedPrimes_prime p.2) (he_dvd p hpe) hdvd_m
    · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr ((mem_pairPrimes_iff _ _ p).mp hpU)
      have hjm : j ≠ m := fun h => hnot p (h ▸ hj)
      have hne_val : j.val + 1 ≠ m.val + 1 := fun h => hjm (Fin.ext (by omega))
      exact not_dvd_both_forms (siftedPrimes_prime p.2) (hbig p p.2)
        (mem_Icc.mpr ⟨by omega, by omega⟩) (mem_Icc.mpr ⟨by omega, by omega⟩) hne_val
        (hd_dvd p j hj) hdvd_m

lemma totient_modOf_eq
    (x : Finset (siftedPrimes W R_s) × (siftedPrimes W R_s → Finset (Fin 105)) ×
         (siftedPrimes W R_s → Finset (Fin 105))) :
    (modOf W x).totient = W.totient * ∏ p ∈ triplePrimes x, ((p : ℕ) - 1) := by
  have hcop : W.Coprime (primeSubsetValue (triplePrimes x)) :=
    Nat.Coprime.prod_right fun p _ =>
      ((siftedPrimes_prime p.2).coprime_iff_not_dvd.mpr (siftedPrimes_not_dvd p.2)).symm
  unfold modOf
  rw [Nat.totient_mul hcop]
  congr 1
  have himg : primeSubsetValue (triplePrimes x) = ∏ q ∈ (triplePrimes x).image Subtype.val, q := by
    unfold primeSubsetValue
    exact (prod_image (f := fun q : ℕ => q) (g := Subtype.val) (fun _ _ _ _ h => Subtype.ext h)).symm
  rw [himg, totient_prod_primes _ (fun q hq => by
    obtain ⟨p, _, rfl⟩ := mem_image.mp hq; exact siftedPrimes_prime p.2)]
  rw [prod_image (fun _ _ _ _ h => Subtype.ext h)]

end SieveTable

/- ### 3F. Final Proof of `OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H4` -/

lemma real_log_log_sq_le_small_mul_log (C₁ C₂ : ℝ) :
    ∀ᶠ X : ℕ in atTop, C₁ + C₂ * (Real.log (Real.log X)) ^ 2 ≤ ((1 : ℝ) / 100000) * Real.log X := by
  have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < (1 : ℝ) / (200000 * (max C₂ 0 + 1)) by positivity)
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually ho,
    hlog.eventually (eventually_ge_atTop (max 2 (200000 * max C₁ 0)))] with X hX hbig
  have hl2 : 2 ≤ Real.log X := le_trans (le_max_left _ _) hbig
  have hlC : 200000 * max C₁ 0 ≤ Real.log X := le_trans (le_max_right _ _) hbig
  have hlpos : 0 < Real.log X := by linarith
  have hllpos : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
  simp only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log (Real.log X))), abs_of_pos hlpos] at hX
  have h1 : C₁ ≤ (1 : ℝ) / 200000 * Real.log X := by
    have := le_max_left C₁ 0; linarith
  have h2 : C₂ * (Real.log (Real.log X)) ^ 2 ≤ (1 : ℝ) / 200000 * Real.log X := by
    have hC2 : C₂ ≤ max C₂ 0 + 1 := by linarith [le_max_left C₂ 0]
    have hMpos : 0 < max C₂ 0 + 1 := by positivity
    calc
      C₂ * (Real.log (Real.log X)) ^ 2
          ≤ (max C₂ 0 + 1) * (Real.log (Real.log X)) ^ 2 :=
            mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
      _ ≤ (max C₂ 0 + 1) * ((1 : ℝ) / (200000 * (max C₂ 0 + 1)) * Real.log X) :=
            mul_le_mul_of_nonneg_left hX hMpos.le
      _ = (1 : ℝ) / 200000 * Real.log X := by field_simp [hMpos.ne']
  linarith

set_option maxHeartbeats 2400000 in
theorem main_H4 : OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H4 := by
  classical
  intro h3
  obtain ⟨L, hL, c_box, hc_supp, hc_perm, hI_pos, hJ0_pos, hgap_box⟩ :=
    CertDiscrete.exists_boxPoly_of_H3 h3
  let I_box : ℝ := ∑ a : Fin 105 → Fin L, (c_box a) ^ 2
  let J₀_box : ℝ :=
    ∑ a ∈ (univ : Finset (Fin 105 → Fin L)).filter (fun a => a ⟨0, by decide⟩ = ⟨0, hL⟩),
      (∑ j : Fin L, c_box (Function.update a ⟨0, by decide⟩ j)) ^ 2
  have hI_pos' : 0 < I_box := hI_pos
  have hJ0_pos' : 0 < J₀_box := hJ0_pos
  have hgap_box' : (40018 : ℝ) / 10000 * I_box < ((105 : ℝ) / (L : ℝ)) * J₀_box := hgap_box
  let ε : ℝ := min (I_box / 1000000) (J₀_box / 1000000)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεI : ε ≤ I_box / 1000000 := min_le_left _ _
  have hεJ : ε ≤ J₀_box / 1000000 := min_le_right _ _
  obtain ⟨D_sieve, hDs5, happrox_raw⟩ :=
    exists_sieve_model_approximation_gen hL c_box hε
  let D₁ : ℕ := max D_sieve (max 1000000 (36 ^ 105))
  have hD₁_ge_sieve : D_sieve ≤ D₁ := le_max_left _ _
  have hD₁_ge_1e6 : 1000000 ≤ D₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hD₁_ge_36 : 36 ^ 105 ≤ D₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hD₁_pos : 0 < D₁ := by omega
  let W : ℕ := primorialUpTo D₁
  have hW_pos : 0 < W := primorialUpTo_pos D₁
  have hW_dvd : ∀ p ≤ D₁, p.Prime → p ∣ W := fun p hp hpr => dvd_primorialUpTo hpr hp
  have hW_dvd_sieve : ∀ p ≤ D_sieve, p.Prime → p ∣ W := fun p hp hpr =>
    hW_dvd p (le_trans hp hD₁_ge_sieve) hpr
  have h2W : 2 ∣ W := hW_dvd 2 (by omega) Nat.prime_two
  have h3W : 3 ∣ W := hW_dvd 3 (by omega) Nat.prime_three
  obtain ⟨ν, hν_cop, hν_forms⟩ := exists_admissible_residue D₁
  obtain ⟨A₀, hA₀_pos, hEP_bound⟩ := exists_sieveEulerProduct_log_bound hW_pos
  have happrox := happrox_raw W hW_pos hW_dvd_sieve
  let C_box : ℝ := coefficientBound c_box
  have hC_box_pos : 0 < C_box := coefficientBound_pos c_box
  -- Return k = 16^105 and K = 425 (completely independent of B!)
  refine ⟨16 ^ 105, 425, fun B => ?_⟩
  apply Filter.Eventually.frequently
  let R_s_fn : ℕ → ℝ := fun X => (X : ℝ) ^ ((249945 : ℝ) / 1000000)
  have hRs_tendsto : Tendsto R_s_fn atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (249945 : ℝ) / 1000000)).comp
      tendsto_natCast_atTop_atTop
  have hlog_tendsto : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_tendsto : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tendsto
  have hB_o : ∀ᶠ X : ℕ in atTop, Real.log X ^ B + (W : ℝ) + 2 ≤ R_s_fn X := by
    have ho := (isLittleO_log_rpow_rpow_atTop (B : ℝ)
      (show (0 : ℝ) < (249945 : ℝ) / 1000000 by norm_num)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,
      eventually_gt_atTop (1 : ℕ),
      hRs_tendsto.eventually (eventually_ge_atTop (2 * ((W : ℝ) + 2)))] with X hX hX1 hRsbig
    have hX1' : (1 : ℝ) < X := by exact_mod_cast hX1
    have hlpos : 0 < Real.log X := Real.log_pos hX1'
    simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (pow_pos hlpos B),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] at hX
    dsimp only [R_s_fn] at hRsbig ⊢
    linarith
  have hlog_mod : ∀ᶠ X : ℕ in atTop,
      Real.log (W : ℝ) + (1206 * ((B : ℝ) + 1)) * (Real.log (Real.log X)) ^ 2 ≤
        ((1 : ℝ) / 100000) * Real.log X :=
    real_log_log_sq_le_small_mul_log (Real.log (W : ℝ)) (1206 * ((B : ℝ) + 1))
  -- Constants for large-log threshold
  let M_c4 : ℝ := 7 * (C_box * A₀ ^ 105) ^ 4 + 7
  let M_brun : ℝ := C_box ^ 2 * A₀ ^ 528
  let c_U : ℝ := ((W.totient : ℝ) / (W : ℝ)) * ((249945 : ℝ) / 1000000) / (L : ℝ)
  have hc_U_pos : 0 < c_U := by
    have hWt : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW_pos
    have hW' : (0 : ℝ) < W := by exact_mod_cast hW_pos
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    dsimp only [c_U]; positivity
  let c_scale : ℝ := c_U ^ 105 / ((W : ℝ) * A₀)
  have hc_scale_pos : 0 < c_scale := by
    have hW' : (0 : ℝ) < W := by exact_mod_cast hW_pos
    dsimp only [c_scale]; positivity
  let c_Lmain : ℝ := ((999996 : ℝ) / 1000000) * (c_U ^ 106 / ((W.totient : ℝ) * A₀)) * (J₀_box - ε)
  have hc_Lmain_pos : 0 < c_Lmain := by
    have hWt : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW_pos
    have hJ : 0 < J₀_box - ε := by linarith
    dsimp only [c_Lmain]; positivity
  let M_thr : ℝ := max (max ((W : ℝ) + 3) (max M_c4 (1000 * M_brun + 2)))
    (max (100000 / (I_box * c_scale)) (2 / c_Lmain))
  filter_upwards [
    eventually_ge_atTop (3 : ℕ),
    hRs_tendsto.eventually (eventually_gt_atTop (2 : ℝ)),
    hRs_tendsto.eventually happrox,
    hB_o,
    hlog_mod,
    hlog_tendsto.eventually (eventually_ge_atTop M_thr),
    hloglog_tendsto.eventually (eventually_ge_atTop (1 : ℝ))
  ] with X hX3 hRs2 happroxX hBoX hlogmodX hlogbig hll1
  -- Unpack thresholds on X
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos hX1
  have hlog_ge_W3 : (W : ℝ) + 3 ≤ Real.log X :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogbig)
  have hlog_ge_Mc4 : M_c4 ≤ Real.log X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogbig))
  have hlog_ge_Mbrun : 1000 * M_brun + 2 ≤ Real.log X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogbig))
  have hlog_ge_scale : 100000 / (I_box * c_scale) ≤ Real.log X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogbig)
  have hlog_ge_Lmain : 2 / c_Lmain ≤ Real.log X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogbig)
  have hlog_ge_2 : (2 : ℝ) ≤ Real.log X := by
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    linarith
  -- Parameters for this X
  let R : ℕ := ⌈Real.log X ^ B⌉₊ + W + 1
  let R_s : ℝ := R_s_fn X
  let r : ℕ := ⌈600 * Real.log (Real.log X)⌉₊ + 1
  let M_neg : ℕ := 2 * r + 1
  let M_pos : ℕ := 2 * r + 2
  have hR_ge_logB : Real.log X ^ B ≤ (R : ℝ) := by
    have hc := Nat.le_ceil (Real.log X ^ B)
    dsimp only [R]; push_cast; linarith
  have hR_ge_2 : (2 : ℝ) ≤ (R : ℝ) := by
    dsimp only [R]; push_cast
    have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW_pos
    have : (0 : ℝ) ≤ (⌈Real.log X ^ B⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hR_le_Rs : (R : ℝ) ≤ R_s := by
    have hceil : (⌈Real.log X ^ B⌉₊ : ℝ) < Real.log X ^ B + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg hlogX_pos.le B)
    dsimp only [R, R_s]; push_cast; linarith
  have hR_le_floor_Rs : R ≤ ⌊R_s⌋₊ := Nat.le_floor hR_le_Rs
  have hRs_le_X : R_s ≤ (X : ℝ) := by
    dsimp only [R_s, R_s_fn]
    exact Real.rpow_le_self_of_one_le hX1.le (by norm_num)
  have hR_le_X : (R : ℝ) ≤ (X : ℝ) := hR_le_Rs.trans hRs_le_X
  have hlogR_le_logX : Real.log (R : ℝ) ≤ Real.log X :=
    Real.log_le_log (by linarith) hR_le_X
  have hlogRs_eq : Real.log R_s = ((249945 : ℝ) / 1000000) * Real.log X := by
    dsimp only [R_s, R_s_fn]
    rw [Real.log_rpow hXpos]
  have hlogRs_le_logX : Real.log R_s ≤ Real.log X := by rw [hlogRs_eq]; nlinarith
  -- Modulus upper bound: W * R ^ M_pos * R_s ^ 2 ≤ X ^ (4999 / 10000)
  have hR_le_logB1 : (R : ℝ) ≤ Real.log X ^ (B + 1) := by
    have hceil : (⌈Real.log X ^ B⌉₊ : ℝ) < Real.log X ^ B + 1 :=
      Nat.ceil_lt_add_one (pow_nonneg hlogX_pos.le B)
    have h1 : (1 : ℝ) ≤ Real.log X ^ B := one_le_pow₀ (by linarith)
    dsimp only [R]; push_cast
    rw [pow_succ]
    nlinarith
  have hMpos_le : (M_pos : ℝ) ≤ 1206 * Real.log (Real.log X) := by
    have hc : (⌈600 * Real.log (Real.log X)⌉₊ : ℝ) < 600 * Real.log (Real.log X) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    dsimp only [M_pos, r]; push_cast; linarith
  have hmod_cap : (W : ℝ) * (R : ℝ) ^ M_pos * R_s ^ 2 ≤ (X : ℝ) ^ ((4999 : ℝ) / 10000) := by
    have hWR_le : (W : ℝ) * (R : ℝ) ^ M_pos ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) := by
      have hposL : 0 < (W : ℝ) * (R : ℝ) ^ M_pos := by positivity
      rw [← Real.exp_log hposL, Real.rpow_def_of_pos hXpos, mul_comm (Real.log X)]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hlogR_le : Real.log (R : ℝ) ≤ ((B : ℝ) + 1) * Real.log (Real.log X) := by
        calc
          Real.log (R : ℝ) ≤ Real.log (Real.log X ^ (B + 1)) :=
            Real.log_le_log (by linarith) hR_le_logB1
          _ = ((B + 1 : ℕ) : ℝ) * Real.log (Real.log X) := Real.log_pow _ _
          _ = ((B : ℝ) + 1) * Real.log (Real.log X) := by push_cast; rfl
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by linarith)
      have hprod_le : (M_pos : ℝ) * Real.log (R : ℝ) ≤
          (1206 * ((B : ℝ) + 1)) * (Real.log (Real.log X)) ^ 2 := by
        calc
          (M_pos : ℝ) * Real.log (R : ℝ)
              ≤ (1206 * Real.log (Real.log X)) * (((B : ℝ) + 1) * Real.log (Real.log X)) :=
                mul_le_mul hMpos_le hlogR_le hlogR_nn (by linarith)
          _ = (1206 * ((B : ℝ) + 1)) * (Real.log (Real.log X)) ^ 2 := by ring
      linarith
    have hRs_sq : R_s ^ 2 = (X : ℝ) ^ ((499890 : ℝ) / 1000000) := by
      dsimp only [R_s, R_s_fn]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      norm_num
    calc
      (W : ℝ) * (R : ℝ) ^ M_pos * R_s ^ 2
          ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) * (X : ℝ) ^ ((499890 : ℝ) / 1000000) := by
            rw [hRs_sq]; exact mul_le_mul_of_nonneg_right hWR_le (by positivity)
      _ = (X : ℝ) ^ ((4999 : ℝ) / 10000) := by
            rw [← Real.rpow_add hXpos]; norm_num
  -- Setup T, T_R, y, coeff, Supp, PairCompat, Compat, mkTable
  let T : Finset ℕ := siftedPrimes W R_s
  have hT_prime : ∀ p ∈ T, p.Prime := fun _ hp => siftedPrimes_prime hp
  have hT_pos : ∀ p ∈ T, 0 < p := fun p hp => (hT_prime p hp).pos
  have hT_ge2 : ∀ p ∈ T, 2 ≤ p := fun p hp => (hT_prime p hp).two_le
  have hT_big : ∀ p ∈ T, D₁ < p := fun p hp =>
    lt_of_not_ge fun hle => siftedPrimes_not_dvd hp (hW_dvd p hle (hT_prime p hp))
  have hT_gt36 : ∀ p ∈ T, 36 ^ 105 < p := fun p hp => lt_of_le_of_lt hD₁_ge_36 (hT_big p hp)
  have hT_ge5 : ∀ p ∈ T, 5 ≤ p := fun p hp => by have := hT_big p hp; omega
  let T_R : Finset T := univ.filter (fun p : T => (p : ℕ) < R)
  let y : (T → Finset (Fin 105)) → ℝ := boxArrayWeight R_s c_box
  let coeff : (T → Finset (Fin 105)) → ℝ := expandedSieveWeight (fun p : T => (p : ℕ)) y
  let Supp : Finset (T → Finset (Fin 105)) := univ.filter (fun d => coeff d ≠ 0)
  have hSupp_prop : ∀ d ∈ Supp, (∀ p : T, (d p).card ≤ 1) ∧
      (primeSubsetValue (selectorPrimes d) : ℝ) ≤ R_s := by
    intro d hd
    refine expandedSieveWeight_support hT_pos y R_s ?_ (mem_filter.mp hd).2
    intro r hr
    exact boxArrayWeight_support hT_pos hL (by linarith) c_box hc_supp hr
  let PairCompat : Finset ((T → Finset (Fin 105)) × (T → Finset (Fin 105))) :=
    (Supp ×ˢ Supp).filter (fun d => ∀ p : T, (d.1 p ∪ d.2 p).card ≤ 1)
  let Compat : ℕ → Finset (Finset T × (T → Finset (Fin 105)) × (T → Finset (Fin 105))) :=
    fun M => ((T_R.powerset.filter (fun e => e.card ≤ M)) ×ˢ PairCompat).filter
      (fun x => ∀ p ∈ x.1, x.2.1 p ∪ x.2.2 p = ∅)
  let D_set : Finset ℕ := Icc 1 ⌊(X : ℝ) ^ ((4999 : ℝ) / 10000)⌋₊
  have hCompat_mod : ∀ M ≤ M_pos, ∀ x ∈ Compat M, modOf W x ∈ D_set := by
    intro M hM x hx
    obtain ⟨hmem, hdisj⟩ := mem_filter.mp hx
    obtain ⟨he, hd⟩ := mem_product.mp hmem
    obtain ⟨hesub, hecard⟩ := mem_filter.mp he
    obtain ⟨hdsupp, _⟩ := mem_filter.mp hd
    obtain ⟨hd1, hd2⟩ := mem_product.mp hdsupp
    refine mem_Icc.mpr ⟨modOf_pos hW_pos x, Nat.le_floor ?_⟩
    have hdisj_U : Disjoint x.1 (pairPrimes x.2.1 x.2.2) := by
      rw [Finset.disjoint_left]
      intro p hpe hpU
      exact ((mem_pairPrimes_iff _ _ p).mp hpU) (hdisj p hpe)
    have hval_split : primeSubsetValue (triplePrimes x) =
        primeSubsetValue x.1 * primeSubsetValue (pairPrimes x.2.1 x.2.2) := by
      unfold triplePrimes primeSubsetValue
      exact prod_union hdisj_U
    have he_le : (primeSubsetValue x.1 : ℝ) ≤ (R : ℝ) ^ M_pos := by
      have he_nat : primeSubsetValue x.1 ≤ R ^ x.1.card := by
        unfold primeSubsetValue
        calc
          ∏ p ∈ x.1, (p : ℕ) ≤ ∏ _p ∈ x.1, R :=
            prod_le_prod' fun p hp => Nat.le_of_lt (mem_filter.mp (mem_powerset.mp hesub hp)).2
          _ = R ^ x.1.card := prod_const R
      have hcast : (primeSubsetValue x.1 : ℝ) ≤ (R : ℝ) ^ x.1.card := by exact_mod_cast he_nat
      exact hcast.trans (pow_le_pow_right₀ (by linarith) (hecard.trans hM))
    have hU_le : (primeSubsetValue (pairPrimes x.2.1 x.2.2) : ℝ) ≤ R_s ^ 2 := by
      have hnat := selectorPrimes_union_value_le hT_pos (selectorPrimes x.2.1) (selectorPrimes x.2.2)
      have hcast : (primeSubsetValue (pairPrimes x.2.1 x.2.2) : ℝ) ≤
          (primeSubsetValue (selectorPrimes x.2.1) : ℝ) * (primeSubsetValue (selectorPrimes x.2.2) : ℝ) := by
        exact_mod_cast hnat
      calc
        (primeSubsetValue (pairPrimes x.2.1 x.2.2) : ℝ)
            ≤ (primeSubsetValue (selectorPrimes x.2.1) : ℝ) * (primeSubsetValue (selectorPrimes x.2.2) : ℝ) := hcast
        _ ≤ R_s * R_s := mul_le_mul (hSupp_prop _ hd1).2 (hSupp_prop _ hd2).2 (by positivity) (by linarith)
        _ = R_s ^ 2 := (pow_two R_s).symm
    unfold modOf
    rw [hval_split, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    calc
      (W : ℝ) * (primeSubsetValue x.1 : ℝ) * (primeSubsetValue (pairPrimes x.2.1 x.2.2) : ℝ)
          ≤ (W : ℝ) * (R : ℝ) ^ M_pos * R_s ^ 2 := by
            have h1 : (W : ℝ) * (primeSubsetValue x.1 : ℝ) ≤ (W : ℝ) * (R : ℝ) ^ M_pos :=
              mul_le_mul_of_nonneg_left he_le (by positivity)
            exact mul_le_mul h1 hU_le (by positivity) (by positivity)
      _ ≤ (X : ℝ) ^ ((4999 : ℝ) / 10000) := hmod_cap
  let wtOf : Finset T × (T → Finset (Fin 105)) × (T → Finset (Fin 105)) → ℝ :=
    fun x => (-1 : ℝ) ^ x.1.card * coeff x.2.1 * coeff x.2.2
  let mkTable : ℕ → ℕ → ℕ → ℝ := fun M q b =>
    ∑ x ∈ (Compat M).filter (fun x => modOf W x = q ∧ resOf W ν hW_pos x = b), wtOf x
  let c : ℕ → ℕ → ℝ := mkTable M_neg
  let v : ℕ → ℕ → ℝ := mkTable M_pos
  -- Pointwise bound on |coeff d|
  let M_coeff : ℝ := C_box * (sieveEulerProduct W R_s) ^ 105
  have hM_coeff_pos : 0 < M_coeff := mul_pos hC_box_pos (pow_pos (by linarith [sieveEulerProduct_ge_one W R_s]) 105)
  have hcoeff_le : ∀ d : T → Finset (Fin 105), |coeff d| ≤ M_coeff := by
    intro d
    have hy : ∀ r, |y r| ≤ C_box := fun r =>
      abs_tupleBoxWeight_le (by linarith) c_box hC_box_pos.le (abs_coeff_le_bound c_box) _
    have h1 := expandedSieveWeight_abs_le hT_ge2 y hC_box_pos.le hy d
    rw [sieveEulerProduct_subtype, Fintype.card_fin] at h1
    exact h1
  have hEP_Rs_le : sieveEulerProduct W R_s ≤ A₀ * Real.log X :=
    (hEP_bound R_s hRs2.le).trans (mul_le_mul_of_nonneg_left hlogRs_le_logX hA₀_pos.le)
  have hEP_R_le : sieveEulerProduct W (R : ℝ) ≤ A₀ * Real.log X :=
    (hEP_bound (R : ℝ) hR_ge_2).trans (mul_le_mul_of_nonneg_left hlogR_le_logX hA₀_pos.le)
  have hM_coeff_le_log : M_coeff ≤ (C_box * A₀ ^ 105) * Real.log X ^ 105 := by
    calc
      M_coeff = C_box * (sieveEulerProduct W R_s) ^ 105 := rfl
      _ ≤ C_box * (A₀ * Real.log X) ^ 105 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [sieveEulerProduct_ge_one W R_s]) hEP_Rs_le 105) hC_box_pos.le
      _ = (C_box * A₀ ^ 105) * Real.log X ^ 105 := by rw [mul_pow]; ring
  have hM_coeff4_le : 7 * M_coeff ^ 4 + M_coeff ^ 2 ≤ Real.log X ^ 425 := by
    have hMc4 : M_coeff ^ 4 ≤ (C_box * A₀ ^ 105) ^ 4 * Real.log X ^ 420 := by
      calc
        M_coeff ^ 4 ≤ ((C_box * A₀ ^ 105) * Real.log X ^ 105) ^ 4 :=
          pow_le_pow_left₀ hM_coeff_pos.le hM_coeff_le_log 4
        _ = (C_box * A₀ ^ 105) ^ 4 * Real.log X ^ 420 := by rw [mul_pow, ← pow_mul]
    have hMc2 : M_coeff ^ 2 ≤ M_coeff ^ 4 + 1 := by nlinarith [sq_nonneg (M_coeff ^ 2 - 1)]
    have hl1 : (1 : ℝ) ≤ Real.log X ^ 420 := one_le_pow₀ (by linarith)
    have hl4 : Real.log X ≤ Real.log X ^ 5 := by
      calc Real.log X = Real.log X ^ 1 := (pow_one _).symm
        _ ≤ Real.log X ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
    calc
      7 * M_coeff ^ 4 + M_coeff ^ 2
          ≤ 7 * M_coeff ^ 4 + (M_coeff ^ 4 + 1) := by linarith
      _ ≤ 7 * ((C_box * A₀ ^ 105) ^ 4 * Real.log X ^ 420) +
          ((C_box * A₀ ^ 105) ^ 4 * Real.log X ^ 420 + Real.log X ^ 420) := by linarith
      _ = (8 * (C_box * A₀ ^ 105) ^ 4 + 1) * Real.log X ^ 420 := by ring
      _ ≤ (M_c4 * Real.log X) * Real.log X ^ 420 := by
          -- 8*a + 1 ≤ (7*a + 7) * 2 ≤ M_c4 * log X
          have h8 : 8 * (C_box * A₀ ^ 105) ^ 4 + 1 ≤ M_c4 * Real.log X := by
            dsimp only [M_c4]
            nlinarith [pow_nonneg (mul_nonneg hC_box_pos.le (pow_nonneg hA₀_pos.le 105)) 4]
          exact mul_le_mul_of_nonneg_right h8 (by positivity)
      _ ≤ Real.log X ^ 2 * Real.log X ^ 420 := by
          have : M_c4 * Real.log X ≤ Real.log X * Real.log X :=
            mul_le_mul_of_nonneg_right hlog_ge_Mc4 hlogX_pos.le
          rw [pow_two]; exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = Real.log X ^ 422 := by rw [← pow_add]
      _ ≤ Real.log X ^ 425 := pow_le_pow_right₀ (by linarith) (by decide)
  -- Fiberwise collapse helper: summing any function g (q, b) * mkTable M q b over D_set × range q
  have hcollapse : ∀ M ≤ M_pos, ∀ g : ℕ → ℕ → ℝ,
      (∑ q ∈ D_set, ∑ b ∈ range q, mkTable M q b * g q b) =
        ∑ x ∈ Compat M, wtOf x * g (modOf W x) (resOf W ν hW_pos x) := by
    intro M hM g
    have hstep1 : ∀ q ∈ D_set,
        (∑ b ∈ range q, mkTable M q b * g q b) =
          ∑ x ∈ (Compat M).filter (fun x => modOf W x = q),
            wtOf x * g (modOf W x) (resOf W ν hW_pos x) := by
      intro q _
      simp_rw [mkTable, sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Compat M).filter (fun x => modOf W x = q))
        (t := range q) (g := fun x => resOf W ν hW_pos x)
        (fun x hx => mem_range.mpr ((mem_filter.mp hx).2 ▸ resOf_lt hW_pos ν x))]
      refine sum_congr rfl fun b _ => ?_
      have hfil : ((Compat M).filter (fun x => modOf W x = q)).filter (fun x => resOf W ν hW_pos x = b) =
          (Compat M).filter (fun x => modOf W x = q ∧ resOf W ν hW_pos x = b) := by
        ext x; simp [and_assoc]
      rw [hfil]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hqx, hbx⟩ := (mem_filter.mp hx).2
      rw [hqx, hbx]
    rw [sum_congr rfl hstep1]
    exact Finset.sum_fiberwise_of_maps_to (g := fun x => modOf W x)
      (fun x hx => hCompat_mod M hM x hx) _
  -- Exact evaluation of w (mkTable M) n
  let divPred : (T → Finset (Fin 105)) → ℕ → Prop :=
    fun d n => ∀ p : T, ∀ i ∈ d p, (p : ℕ) ∣ 36 ^ (i.val + 1) * n + 1
  have heval : ∀ M ≤ M_pos, ∀ n : ℕ,
      (∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M q b else 0) =
        if n ≡ ν [MOD W] then
          (∑ e ∈ (T_R.filter (fun p : T => (p : ℕ) ∣ n)).powerset.filter (fun e => e.card ≤ M),
            (-1 : ℝ) ^ e.card) *
          (∑ d ∈ Supp.filter (fun d => divPred d n), coeff d) ^ 2
        else 0 := by
    intro M hM n
    have hrw : (∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M q b else 0) =
        ∑ q ∈ D_set, ∑ b ∈ range q, mkTable M q b * (if n ≡ b [MOD q] then (1 : ℝ) else 0) :=
      sum_congr rfl fun q _ => sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [hrw, hcollapse M hM (fun q b => if n ≡ b [MOD q] then (1 : ℝ) else 0)]
    have hpt : ∀ x ∈ Compat M,
        wtOf x * (if n ≡ resOf W ν hW_pos x [MOD modOf W x] then (1 : ℝ) else 0) =
          if n ≡ resOf W ν hW_pos x [MOD modOf W x] then wtOf x else 0 := by
      intro x _; split_ifs <;> simp
    rw [sum_congr rfl hpt, ← sum_filter]
    by_cases hWmod : n ≡ ν [MOD W]
    · rw [if_pos hWmod]
      let E_n : Finset T := T_R.filter (fun p : T => (p : ℕ) ∣ n)
      let S_n : Finset (T → Finset (Fin 105)) := Supp.filter (fun d => divPred d n)
      have hset : (Compat M).filter (fun x => n ≡ resOf W ν hW_pos x [MOD modOf W x]) =
          (E_n.powerset.filter (fun e => e.card ≤ M)) ×ˢ (S_n ×ˢ S_n) := by
        ext ⟨e, d₁, d₂⟩
        simp only [Compat, PairCompat, E_n, S_n, mem_filter, mem_product, mem_powerset]
        constructor
        · rintro ⟨⟨⟨⟨he_sub, he_card⟩, ⟨⟨hd1, hd2⟩, hcard⟩⟩, hdisj⟩, hmod⟩
          have hiff := (modEq_resOf_iff hW_pos ν hT_gt36 hcard hdisj n).mp hmod
          refine ⟨⟨fun p hp => mem_filter.mpr ⟨he_sub hp, hiff.2.1 p hp⟩, he_card⟩,
            ⟨hd1, fun p i hi => hiff.2.2 p i (mem_union_left _ hi)⟩,
            ⟨hd2, fun p i hi => hiff.2.2 p i (mem_union_right _ hi)⟩⟩
        · rintro ⟨⟨he_sub, he_card⟩, ⟨hd1, hdiv1⟩, ⟨hd2, hdiv2⟩⟩
          have hcard : ∀ p : T, (d₁ p ∪ d₂ p).card ≤ 1 := by
            intro p
            refine Finset.card_le_one.mpr fun i hi j hj => ?_
            by_contra hij
            have hdi : (p : ℕ) ∣ 36 ^ (i.val + 1) * n + 1 :=
              (mem_union.mp hi).elim (hdiv1 p i) (hdiv2 p i)
            have hdj : (p : ℕ) ∣ 36 ^ (j.val + 1) * n + 1 :=
              (mem_union.mp hj).elim (hdiv1 p j) (hdiv2 p j)
            exact not_dvd_both_forms (siftedPrimes_prime p.2) (hT_gt36 p p.2)
              (mem_Icc.mpr ⟨by omega, by omega⟩) (mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun h => hij (Fin.ext (by omega))) hdi hdj
          have hdisj : ∀ p ∈ e, d₁ p ∪ d₂ p = ∅ := by
            intro p hpe
            refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
            have hpn : (p : ℕ) ∣ n := (mem_filter.mp (he_sub hpe)).2
            have hdi : (p : ℕ) ∣ 36 ^ (i.val + 1) * n + 1 :=
              (mem_union.mp hi).elim (hdiv1 p i) (hdiv2 p i)
            exact not_dvd_self_and_form (siftedPrimes_prime p.2) hpn hdi
          have hmod : n ≡ resOf W ν hW_pos (e, d₁, d₂) [MOD modOf W (e, d₁, d₂)] := by
            refine (modEq_resOf_iff hW_pos ν hT_gt36 hcard hdisj n).mpr ⟨hWmod, ?_, ?_⟩
            · intro p hpe; exact (mem_filter.mp (he_sub hpe)).2
            · intro p i hi; exact (mem_union.mp hi).elim (hdiv1 p i) (hdiv2 p i)
          refine ⟨⟨⟨⟨fun p hp => (mem_filter.mp (he_sub hp)).1, he_card⟩,
            ⟨⟨hd1, hd2⟩, hcard⟩⟩, hdisj⟩, hmod⟩
      rw [hset, sum_product, pow_two]
      simp_rw [sum_product, wtOf, mul_assoc, ← mul_sum]
      rw [← sum_mul]
      refine congrArg _ ?_
      rw [← sum_mul]
    · rw [if_neg hWmod]
      refine sum_eq_zero fun x hx => ?_
      exfalso
      obtain ⟨hxC, hmod⟩ := mem_filter.mp hx
      obtain ⟨hmem, hdisj⟩ := mem_filter.mp hxC
      obtain ⟨_, hd⟩ := mem_product.mp hmem
      have hcard := (mem_filter.mp hd).2
      exact hWmod ((modEq_resOf_iff hW_pos ν hT_gt36 hcard hdisj n).mp hmod).1
  -- Provide R, c, v and verify Conditions (1)-(7)!
  refine ⟨R, c, v, hR_ge_logB, ?_, ?_, ?_, ?_, ?_⟩
  -- Condition (2): Roughness
  · intro n _ hwpos p hp hpn
    dsimp only at hwpos
    change 0 < ∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M_neg q b else 0 at hwpos
    rw [heval M_neg (by omega) n] at hwpos
    by_cases hWmod : n ≡ ν [MOD W]
    · rw [if_pos hWmod] at hwpos
      let E_n : Finset T := T_R.filter (fun q : T => (q : ℕ) ∣ n)
      have hE_empty : E_n = ∅ := by
        by_contra hne
        have hbrun := brun_sum_nonpos_of_odd_of_nonempty (nonempty_iff_ne_empty.mpr hne) r
        have hsq : 0 ≤ (∑ d ∈ Supp.filter (fun d => divPred d n), coeff d) ^ 2 := sq_nonneg _
        have hle : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_neg), (-1 : ℝ) ^ e.card) *
            (∑ d ∈ Supp.filter (fun d => divPred d n), coeff d) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hbrun hsq
        linarith
      by_contra hlt
      have hpR : p < R := not_le.mp hlt
      have hnotW : ¬ p ∣ W := by
        intro hpW
        have hcop_n : n.Coprime W := (modEq_coprime_iff hWmod).mpr hν_cop
        exact hp.not_dvd_one (Nat.dvd_gcd hpn hpW |>.trans (by rw [hcop_n.gcd_eq_one]))
      have hpT : p ∈ T := by
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, le_trans hpR.le hR_le_floor_Rs⟩, hp, hnotW⟩
      have hpE : (⟨p, hpT⟩ : T) ∈ E_n :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpR⟩, hpn⟩
      rw [hE_empty] at hpE
      exact notMem_empty _ hpE
    · rw [if_neg hWmod] at hwpos; linarith
  -- Condition (3): Majorization max (w c n) 0 ≤ w v n
  · intro n _
    dsimp only
    change max (∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M_neg q b else 0) 0 ≤
      ∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M_pos q b else 0
    rw [heval M_neg (by omega) n, heval M_pos le_rfl n]
    by_cases hWmod : n ≡ ν [MOD W]
    · rw [if_pos hWmod, if_pos hWmod]
      let E_n : Finset T := T_R.filter (fun q : T => (q : ℕ) ∣ n)
      by_cases hE : E_n = ∅
      · have h1 : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_neg), (-1 : ℝ) ^ e.card) = 1 := by
          rw [hE]; exact brun_sum_empty M_neg
        have h2 : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_pos), (-1 : ℝ) ^ e.card) = 1 := by
          rw [hE]; exact brun_sum_empty M_pos
        rw [h1, h2, one_mul, max_eq_left (sq_nonneg _)]
      · have hneg := brun_sum_nonpos_of_odd_of_nonempty (nonempty_iff_ne_empty.mpr hE) r
        have hpos : 0 ≤ ∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_pos), (-1 : ℝ) ^ e.card := by
          have : M_pos = 2 * (r + 1) := by dsimp only [M_pos]; omega
          rw [this]; exact brun_sum_nonneg_of_even E_n (r + 1)
        have hsq : 0 ≤ (∑ d ∈ Supp.filter (fun d => divPred d n), coeff d) ^ 2 := sq_nonneg _
        have hwc : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_neg), (-1 : ℝ) ^ e.card) *
            (∑ d ∈ Supp.filter (fun d => divPred d n), coeff d) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg hsq
        rw [max_eq_right hwc]
        exact mul_nonneg hpos hsq
    · rw [if_neg hWmod, if_neg hWmod, max_self]
  -- Condition (4): Pointwise L² bound
  · intro n _
    dsimp only
    change max (∑ q ∈ D_set, ∑ b ∈ range q, if n ≡ b [MOD q] then mkTable M_neg q b else 0) 0 ^ 2 ≤ _
    rw [heval M_neg (by omega) n]
    have hrhs_nn : 0 ≤ Real.log X ^ 425 *
        ∑ i ∈ range 106, ((16 ^ 105 : ℕ) : ℝ) ^ (if i = 0 then n else 36 ^ i * n + 1).primeFactors.card :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    by_cases hWmod : n ≡ ν [MOD W]
    · rw [if_pos hWmod]
      let E_n : Finset T := T_R.filter (fun q : T => (q : ℕ) ∣ n)
      let S_n : Finset (T → Finset (Fin 105)) := Supp.filter (fun d => divPred d n)
      by_cases hE : E_n = ∅
      · have h1 : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_neg), (-1 : ℝ) ^ e.card) = 1 := by
          rw [hE]; exact brun_sum_empty M_neg
        rw [h1, one_mul, max_eq_left (sq_nonneg _)]
        -- Bound S_n.card ≤ ∏ i : Fin 105, 2 ^ ω(36^(i+1)*n + 1)
        let target (i : Fin 105) : Finset (Finset ℕ) := (36 ^ (i.val + 1) * n + 1).primeFactors.powerset
        let enc : (T → Finset (Fin 105)) → (Fin 105 → Finset ℕ) :=
          fun d i => (transposeSieveSets d i).image Subtype.val
        have henc_maps : Set.MapsTo enc (S_n : Set (T → Finset (Fin 105)))
            (Fintype.piFinset target : Set (Fin 105 → Finset ℕ)) := by
          intro d hd
          have hdiv := (mem_filter.mp hd).2
          refine Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr fun p hp => ?_
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
          have hiq : i ∈ d q := (mem_filter.mp hq).2
          exact Nat.mem_primeFactors.mpr ⟨siftedPrimes_prime q.2, hdiv q i hiq, Nat.succ_ne_zero _⟩
        have henc_inj : Set.InjOn enc (S_n : Set (T → Finset (Fin 105))) := by
          intro d₁ _ d₂ _ heq
          funext p
          ext i
          have hi := congrFun heq i
          have hiff : ∀ d : T → Finset (Fin 105),
              i ∈ d p ↔ (p : ℕ) ∈ enc d i := fun d => by
            constructor
            · intro h; exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
            · intro h
              obtain ⟨q, hq, hqp⟩ := mem_image.mp h
              have : q = p := Subtype.ext hqp
              rw [← this]; exact (mem_filter.mp hq).2
          rw [hiff d₁, hiff d₂, hi]
        have hSn_card : S_n.card ≤ ∏ i : Fin 105, 2 ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card := by
          calc
            S_n.card ≤ (Fintype.piFinset target).card := Finset.card_le_card_of_injOn enc henc_maps henc_inj
            _ = ∏ i : Fin 105, (target i).card := Fintype.card_piFinset target
            _ = ∏ i : Fin 105, 2 ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card :=
              prod_congr rfl fun i _ => card_powerset _
        have hsum_abs : |∑ d ∈ S_n, coeff d| ≤ (S_n.card : ℝ) * M_coeff := by
          calc
            |∑ d ∈ S_n, coeff d| ≤ ∑ d ∈ S_n, |coeff d| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _d ∈ S_n, M_coeff := sum_le_sum fun d _ => hcoeff_le d
            _ = (S_n.card : ℝ) * M_coeff := by rw [sum_const, nsmul_eq_mul]
        have hpow4 : ((∑ d ∈ S_n, coeff d) ^ 2) ^ 2 ≤ M_coeff ^ 4 * (S_n.card : ℝ) ^ 4 := by
          have hsq : (∑ d ∈ S_n, coeff d) ^ 2 ≤ ((S_n.card : ℝ) * M_coeff) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
          calc
            ((∑ d ∈ S_n, coeff d) ^ 2) ^ 2 ≤ (((S_n.card : ℝ) * M_coeff) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hsq 2
            _ = M_coeff ^ 4 * (S_n.card : ℝ) ^ 4 := by ring
        have hSn4 : (S_n.card : ℝ) ^ 4 ≤
            ∑ i ∈ range 106, ((16 ^ 105 : ℕ) : ℝ) ^ (if i = 0 then n else 36 ^ i * n + 1).primeFactors.card := by
          have h1 : (S_n.card : ℝ) ^ 4 ≤
              ∏ i : Fin 105, (16 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card := by
            have hcast : (S_n.card : ℝ) ≤
                ∏ i : Fin 105, (2 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card := by
              exact_mod_cast hSn_card
            calc
              (S_n.card : ℝ) ^ 4 ≤ (∏ i : Fin 105, (2 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card) ^ 4 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 4
              _ = ∏ i : Fin 105, ((2 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card) ^ 4 :=
                (Finset.prod_pow _ _ _).symm
              _ = ∏ i : Fin 105, (16 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card := by
                refine prod_congr rfl fun i _ => ?_
                rw [← pow_mul, mul_comm _ 4, pow_mul]; norm_num
          have h2 := prod_le_sum_pow_card
            (fun i : Fin 105 => (16 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card)
            (fun _ => by positivity)
          have h3 : (∑ i : Fin 105, ((16 : ℝ) ^ (36 ^ (i.val + 1) * n + 1).primeFactors.card) ^ Fintype.card (Fin 105)) =
              ∑ i ∈ Icc 1 105, ((16 ^ 105 : ℕ) : ℝ) ^ (if i = 0 then n else 36 ^ i * n + 1).primeFactors.card := by
            refine sum_nbij' (fun i => i.val + 1) (fun j => ⟨(j - 1) % 105, Nat.mod_lt _ (by decide)⟩)
              ?_ ?_ ?_ ?_ ?_
            · intro i _; exact mem_Icc.mpr ⟨by omega, by omega⟩
            · intro _ _; exact mem_univ _
            · intro i _; apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
            · intro j hj
              have h1 := (mem_Icc.mp hj).1; have h2 := (mem_Icc.mp hj).2
              change (j - 1) % 105 + 1 = j
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            · intro i _
              have hne : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
              rw [if_neg hne, Fintype.card_fin, ← pow_mul, mul_comm _ 105, pow_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hsub : Icc 1 105 ⊆ range 106 := fun j hj =>
            mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)
          exact h1.trans (h2.trans (h3 ▸ sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)))
        have hM4_le : M_coeff ^ 4 ≤ Real.log X ^ 425 := by
          have : 0 ≤ 6 * M_coeff ^ 4 + M_coeff ^ 2 :=
            add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hM_coeff_pos.le 4)) (sq_nonneg M_coeff)
          linarith
        exact hpow4.trans (mul_le_mul hM4_le hSn4 (pow_nonneg (Nat.cast_nonneg _) 4) (pow_nonneg hlogX_pos.le 425))
      · have hneg := brun_sum_nonpos_of_odd_of_nonempty (nonempty_iff_ne_empty.mpr hE) r
        have hwc : (∑ e ∈ E_n.powerset.filter (fun e => e.card ≤ M_neg), (-1 : ℝ) ^ e.card) *
            (∑ d ∈ S_n, coeff d) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)
        rw [max_eq_right hwc, zero_pow (by decide : 2 ≠ 0)]
        exact hrhs_nn
    · rw [if_neg hWmod, max_self, zero_pow (by decide : 2 ≠ 0)]
      exact hrhs_nn
  -- Condition (5): Row L¹/L² bound
  · intro i hi q hq
    have hq_pos : 0 < q := (mem_Icc.mp hq).1
    have hrow_sum : ∀ M : ℕ, (∑ b ∈ range q, |mkTable M q b|) ≤
        M_coeff ^ 2 * (22472 : ℝ) ^ q.primeFactors.card := by
      intro M
      let Fib := (Compat M).filter (fun x => modOf W x = q)
      have h1 : (∑ b ∈ range q, |mkTable M q b|) ≤ ∑ x ∈ Fib, |wtOf x| := by
        calc
          ∑ b ∈ range q, |mkTable M q b|
              ≤ ∑ b ∈ range q, ∑ x ∈ (Compat M).filter (fun x => modOf W x = q ∧ resOf W ν hW_pos x = b), |wtOf x| :=
                sum_le_sum fun b _ => abs_sum_le_sum_abs _ _
          _ = ∑ b ∈ range q, ∑ x ∈ Fib.filter (fun x => resOf W ν hW_pos x = b), |wtOf x| := by
                refine sum_congr rfl fun b _ => sum_congr (by ext x; simp [Fib, and_assoc]) (fun _ _ => rfl)
          _ = ∑ x ∈ Fib, |wtOf x| :=
                Finset.sum_fiberwise_of_maps_to (fun x hx => mem_range.mpr ((mem_filter.mp hx).2 ▸ resOf_lt hW_pos ν x)) _
      have h2 : ∑ x ∈ Fib, |wtOf x| ≤ (Fib.card : ℝ) * M_coeff ^ 2 := by
        calc
          ∑ x ∈ Fib, |wtOf x| ≤ ∑ _x ∈ Fib, M_coeff ^ 2 := by
            refine sum_le_sum fun x _ => ?_
            dsimp only [wtOf]
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, pow_two]
            exact mul_le_mul (hcoeff_le _) (hcoeff_le _) (abs_nonneg _) hM_coeff_pos.le
          _ = (Fib.card : ℝ) * M_coeff ^ 2 := by rw [sum_const, nsmul_eq_mul]
      -- Injective encoding of Fib into (q.primeFactors → Bool × Option (Fin 105) × Option (Fin 105))
      let enc : (Finset T × (T → Finset (Fin 105)) × (T → Finset (Fin 105))) →
          (q.primeFactors → Bool × Option (Fin 105) × Option (Fin 105)) :=
        fun x p =>
          (decide (∃ h : (p : ℕ) ∈ T, ⟨p, h⟩ ∈ x.1),
           if h : (p : ℕ) ∈ T then singletonToOption (x.2.1 ⟨p, h⟩) else none,
           if h : (p : ℕ) ∈ T then singletonToOption (x.2.2 ⟨p, h⟩) else none)
      have hinj : Set.InjOn enc (Fib : Set _) := by
        intro x hx y hy heq
        have hxmod : modOf W x = q := (mem_filter.mp hx).2
        have hymod : modOf W y = q := (mem_filter.mp hy).2
        have hxC : x ∈ Compat M := (mem_filter.mp hx).1
        have hyC : y ∈ Compat M := (mem_filter.mp hy).1
        have hx_supp1 : x.2.1 ∈ Supp := (mem_product.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hxC).1).2).1).1
        have hx_supp2 : x.2.2 ∈ Supp := (mem_product.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hxC).1).2).1).2
        have hy_supp1 : y.2.1 ∈ Supp := (mem_product.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hyC).1).2).1).1
        have hy_supp2 : y.2.2 ∈ Supp := (mem_product.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hyC).1).2).1).2
        have hmem_pf : ∀ (z : Finset T × (T → Finset (Fin 105)) × (T → Finset (Fin 105))),
            modOf W z = q → ∀ p ∈ triplePrimes z, (p : ℕ) ∈ q.primeFactors := by
          intro z hz p hp
          refine Nat.mem_primeFactors.mpr ⟨siftedPrimes_prime p.2, ?_, hq_pos.ne'⟩
          rw [← hz]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) W
        have he_eq : x.1 = y.1 := by
          ext p
          constructor
          · intro hp
            have hpq : (p : ℕ) ∈ q.primeFactors := hmem_pf x hxmod p (mem_union_left _ hp)
            have h1 := congrArg Prod.fst (congrFun heq ⟨p, hpq⟩)
            simp only [enc, decide_eq_decide] at h1
            obtain ⟨hT', hpy⟩ := h1.mp ⟨p.2, hp⟩
            exact hpy
          · intro hp
            have hpq : (p : ℕ) ∈ q.primeFactors := hmem_pf y hymod p (mem_union_left _ hp)
            have h1 := congrArg Prod.fst (congrFun heq ⟨p, hpq⟩)
            simp only [enc, decide_eq_decide] at h1
            obtain ⟨hT', hpx⟩ := h1.mpr ⟨p.2, hp⟩
            exact hpx
        have hd1_eq : x.2.1 = y.2.1 := by
          funext p
          by_cases hne : x.2.1 p ≠ ∅ ∨ y.2.1 p ≠ ∅
          · have hpq : (p : ℕ) ∈ q.primeFactors := by
              rcases hne with hxne | hyne
              · exact hmem_pf x hxmod p (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hxne⟩)))
              · exact hmem_pf y hymod p (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hyne⟩)))
            have h2 := congrArg (fun t => t.2.1) (congrFun heq ⟨p, hpq⟩)
            simp only [enc, dif_pos p.2] at h2
            exact singletonToOption_eq_of_card_le_one ((hSupp_prop _ hx_supp1).1 p) ((hSupp_prop _ hy_supp1).1 p) h2
          · push_neg at hne
            rw [hne.1, hne.2]
        have hd2_eq : x.2.2 = y.2.2 := by
          funext p
          by_cases hne : x.2.2 p ≠ ∅ ∨ y.2.2 p ≠ ∅
          · have hpq : (p : ℕ) ∈ q.primeFactors := by
              rcases hne with hxne | hyne
              · exact hmem_pf x hxmod p (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hxne⟩)))
              · exact hmem_pf y hymod p (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hyne⟩)))
            have h3 := congrArg (fun t => t.2.2) (congrFun heq ⟨p, hpq⟩)
            simp only [enc, dif_pos p.2] at h3
            exact singletonToOption_eq_of_card_le_one ((hSupp_prop _ hx_supp2).1 p) ((hSupp_prop _ hy_supp2).1 p) h3
          · push_neg at hne
            rw [hne.1, hne.2]
        rcases x with ⟨xe, xd1, xd2⟩; rcases y with ⟨ye, yd1, yd2⟩
        dsimp only at he_eq hd1_eq hd2_eq
        rw [he_eq, hd1_eq, hd2_eq]
      have hcard_le : Fib.card ≤ 22472 ^ q.primeFactors.card := by
        calc
          Fib.card ≤ (univ : Finset (q.primeFactors → Bool × Option (Fin 105) × Option (Fin 105))).card :=
            Finset.card_le_card_of_injOn enc (fun _ _ => mem_univ _) hinj
          _ = Fintype.card (q.primeFactors → Bool × Option (Fin 105) × Option (Fin 105)) := card_univ
          _ = (2 * ((105 + 1) * (105 + 1))) ^ q.primeFactors.card := by
            simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_option,
              Fintype.card_fin, Fintype.card_coe]
          _ = 22472 ^ q.primeFactors.card := by norm_num
      have hcard_cast : (Fib.card : ℝ) ≤ (22472 : ℝ) ^ q.primeFactors.card := by exact_mod_cast hcard_le
      exact h1.trans (h2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard_cast (sq_nonneg M_coeff)))
    have htot_bound : 2 + ((36 ^ i : ℕ) : ℝ) * (q : ℝ) / ((36 ^ i * q).totient : ℝ) ≤
        6 * (2 : ℝ) ^ q.primeFactors.card := by
      have hpos36q : 0 < 36 ^ i * q := Nat.mul_pos (pow_pos (by decide) i) hq_pos
      have h1 := nat_div_totient_le_two_pow hpos36q
      have hpf_sub : (36 ^ i * q).primeFactors ⊆ {2, 3} ∪ q.primeFactors := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp hdvd with h36 | hq'
        · have h36' : p ∣ 36 := hpr.dvd_of_dvd_pow h36
          have h36eq : 36 = 2 * 2 * 3 * 3 := by decide
          rw [h36eq] at h36'
          rcases hpr.dvd_mul.mp h36' with h12 | h3'
          · rcases hpr.dvd_mul.mp h12 with h4 | h3'
            · rcases hpr.dvd_mul.mp h4 with h2' | h2'
              · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2'
                subst this; simp
              · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2'
                subst this; simp
            · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h3'
              subst this; simp
          · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h3'
            subst this; simp
        · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hq', hq_pos.ne'⟩)
      have hpf_card : (36 ^ i * q).primeFactors.card ≤ q.primeFactors.card + 2 := by
        calc
          (36 ^ i * q).primeFactors.card ≤ ({2, 3} ∪ q.primeFactors).card := card_le_card hpf_sub
          _ ≤ ({2, 3} : Finset ℕ).card + q.primeFactors.card := card_union_le _ _
          _ = q.primeFactors.card + 2 := by norm_num; ring
      have h2pow : (2 : ℝ) ^ (36 ^ i * q).primeFactors.card ≤ 4 * (2 : ℝ) ^ q.primeFactors.card := by
        calc
          (2 : ℝ) ^ (36 ^ i * q).primeFactors.card
              ≤ (2 : ℝ) ^ (q.primeFactors.card + 2) := pow_le_pow_right₀ (by norm_num) hpf_card
          _ = 4 * (2 : ℝ) ^ q.primeFactors.card := by rw [pow_add]; ring
      rw [Nat.cast_mul] at h1
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ q.primeFactors.card := one_le_pow₀ (by norm_num)
      linarith
    have hc_sum := hrow_sum M_neg
    have hv_sum := hrow_sum M_pos
    have hbase : (22472 : ℝ) ^ 2 * 2 ≤ ((16 ^ 105 : ℕ) : ℝ) := by
      have h1 : (22472 : ℝ) ^ 2 * 2 ≤ (16 : ℝ) ^ 8 := by norm_num
      have h2 : (16 : ℝ) ^ 8 ≤ (16 : ℝ) ^ 105 := pow_le_pow_right₀ (by norm_num) (by decide)
      push_cast; linarith
    have hbase1 : (22472 : ℝ) ≤ ((16 ^ 105 : ℕ) : ℝ) := by nlinarith
    have hterm1 : (∑ b ∈ range q, |c q b|) ^ 2 *
        (2 + ((36 ^ i : ℕ) : ℝ) * (q : ℝ) / ((36 ^ i * q).totient : ℝ)) ≤
        6 * M_coeff ^ 4 * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) := by
      have hsq : (∑ b ∈ range q, |c q b|) ^ 2 ≤ (M_coeff ^ 2 * (22472 : ℝ) ^ q.primeFactors.card) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hc_sum 2
      have hmul := mul_le_mul hsq htot_bound
        (add_nonneg (by norm_num) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
        (sq_nonneg _)
      calc
        _ ≤ (M_coeff ^ 2 * (22472 : ℝ) ^ q.primeFactors.card) ^ 2 * (6 * (2 : ℝ) ^ q.primeFactors.card) := hmul
        _ = 6 * M_coeff ^ 4 * ((22472 : ℝ) ^ 2 * 2) ^ q.primeFactors.card := by
            rw [mul_pow (M_coeff ^ 2), ← pow_mul M_coeff 2 2, ← pow_mul (22472 : ℝ) _ 2,
              mul_comm q.primeFactors.card 2, pow_mul (22472 : ℝ) 2, mul_pow ((22472 : ℝ) ^ 2) (2 : ℝ)]
            ring
        _ ≤ 6 * M_coeff ^ 4 * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase _)
              (mul_nonneg (by norm_num) (pow_nonneg hM_coeff_pos.le 4))
    have hterm2 : (∑ b ∈ range q, |v q b|) ≤ M_coeff ^ 2 * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) :=
      hv_sum.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase1 _) (sq_nonneg M_coeff))
    calc
      (∑ b ∈ range q, |c q b|) ^ 2 * (2 + ((36 ^ i : ℕ) : ℝ) * (q : ℝ) / ((36 ^ i * q).totient : ℝ)) +
          ∑ b ∈ range q, |v q b|
          ≤ (6 * M_coeff ^ 4 + M_coeff ^ 2) * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) := by
            rw [add_mul]; exact add_le_add hterm1 hterm2
      _ ≤ (7 * M_coeff ^ 4 + M_coeff ^ 2) * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) := by
          nlinarith [pow_nonneg hM_coeff_pos.le 4, pow_nonneg (Nat.cast_nonneg (16 ^ 105 : ℕ) : (0 : ℝ) ≤ _) q.primeFactors.card]
      _ ≤ Real.log X ^ 425 * (((16 ^ 105 : ℕ) : ℝ) ^ q.primeFactors.card) :=
          mul_le_mul_of_nonneg_right hM_coeff4_le (by positivity)
  -- Shared Brun-Maynard factorization for Conditions (6) and (7)
  · let E₀ : ℝ := ∏ p ∈ T_R, (1 - ((p : ℕ) : ℝ)⁻¹)
    let E₁ : ℝ := ∏ p ∈ T_R, (1 - (((p : ℕ) : ℝ) - 1)⁻¹)
    have hE₀_pos : 0 < E₀ := Finset.prod_pos fun p _ => by
      have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
      have : ((p : ℕ) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hE₁_pos : 0 < E₁ := Finset.prod_pos fun p _ => by
      have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
      have : (((p : ℕ) : ℝ) - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hTR_sub : T_R.image Subtype.val ⊆ siftedPrimes W (R : ℝ) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      have hqR : (q : ℕ) < R := (mem_filter.mp hq).2
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(siftedPrimes_prime q.2).pos, ?_⟩,
        siftedPrimes_prime q.2, siftedPrimes_not_dvd q.2⟩
      rw [Nat.floor_natCast]
      exact hqR.le
    have hTR_EP_le : (∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ))) ≤ sieveEulerProduct W (R : ℝ) := by
      have himg : (∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ))) =
          ∏ q ∈ T_R.image Subtype.val, (1 + localPrimeWeight q) :=
        (prod_image (f := fun q : ℕ => 1 + localPrimeWeight q) (g := Subtype.val)
          (fun _ _ _ _ h => Subtype.ext h)).symm
      rw [himg]
      exact real_prod_le_prod_of_subset_of_one_le hTR_sub fun q hq =>
        by linarith [localPrimeWeight_nonneg (siftedPrimes_prime hq)]
    have hE₀_ge : (sieveEulerProduct W (R : ℝ))⁻¹ ≤ E₀ := by
      have hmul1 : E₀ * ∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ)) = 1 := by
        dsimp only [E₀]
        rw [← prod_mul_distrib]
        refine prod_eq_one fun p _ => ?_
        have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
        have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
        have hp1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
        unfold localPrimeWeight
        field_simp [hp0, hp1]
        ring
      have hPpos : 0 < ∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ)) :=
        Finset.prod_pos fun p _ => by linarith [localPrimeWeight_nonneg (siftedPrimes_prime p.2)]
      have hE₀_eq : E₀ = (∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ)))⁻¹ :=
        eq_inv_of_mul_eq_one_left hmul1
      rw [hE₀_eq]
      exact inv_anti₀ hPpos hTR_EP_le
    have hE₁_ge : ((999996 : ℝ) / 1000000) * E₀ ≤ E₁ := by
      have hfac : E₁ = E₀ * ∏ p ∈ T_R, (1 - (localPrimeWeight (p : ℕ)) ^ 2) := by
        dsimp only [E₀, E₁]
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun p _ => ?_
        have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
        have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
        have hp1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
        unfold localPrimeWeight
        field_simp [hp0, hp1]
        ring
      have hbern : 1 - ∑ p ∈ T_R, (localPrimeWeight (p : ℕ)) ^ 2 ≤
          ∏ p ∈ T_R, (1 - (localPrimeWeight (p : ℕ)) ^ 2) := by
        refine one_sub_sum_le_prod_one_sub T_R _ (fun _ _ => sq_nonneg _) (fun p _ => ?_)
        have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
        have hw1 : localPrimeWeight (p : ℕ) ≤ 1 := by
          unfold localPrimeWeight
          exact inv_le_one_of_one_le₀ (by linarith)
        have hw0 : 0 ≤ localPrimeWeight (p : ℕ) := localPrimeWeight_nonneg (siftedPrimes_prime p.2)
        nlinarith
      have htail : ∑ p ∈ T_R, (localPrimeWeight (p : ℕ)) ^ 2 ≤ (4 : ℝ) / 1000000 := by
        have himg : ∑ p ∈ T_R, (localPrimeWeight (p : ℕ)) ^ 2 =
            ∑ q ∈ T_R.image Subtype.val, (localPrimeWeight q) ^ 2 :=
          (sum_image (f := fun q : ℕ => (localPrimeWeight q) ^ 2) (g := Subtype.val)
            (fun _ _ _ _ h => Subtype.ext h)).symm
        have hsubT : T_R.image Subtype.val ⊆ T := fun q hq => by
          obtain ⟨p, _, rfl⟩ := mem_image.mp hq; exact p.2
        have hD1_le : (4 : ℝ) / (D₁ : ℝ) ≤ (4 : ℝ) / 1000000 := by
          have h1 : (1000000 : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁_ge_1e6
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
        rw [himg]
        exact (sum_le_sum_of_subset_of_nonneg hsubT (fun _ _ _ => sq_nonneg _)).trans
          ((siftedPrime_square_tail hD₁_pos hW_dvd R_s).trans hD1_le)
      rw [hfac, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) hE₀_pos.le
    -- Total Maynard pair weight S_tot and Brun truncation error
    let S_tot : ℝ := ∑ d ∈ PairCompat, |coeff d.1| * |coeff d.2| *
      ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)
    have hS_tot_nn : 0 ≤ S_tot := sum_nonneg fun d _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (prod_nonneg fun p _ => localPrimeWeight_nonneg (siftedPrimes_prime p.2))
    have hS_tot_le : S_tot ≤ M_coeff ^ 2 * (sieveEulerProduct W R_s) ^ 315 := by
      have h1 : S_tot ≤ M_coeff ^ 2 * ∑ d ∈ PairCompat,
          ∏ p : T, if (d.1 p ∪ d.2 p).card ≤ 1 then
            (if d.1 p ∪ d.2 p = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0 := by
        rw [mul_sum]
        refine sum_le_sum fun d hd => ?_
        have hcard := (mem_filter.mp hd).2
        have hprod_eq : (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) =
            ∏ p : T, if (d.1 p ∪ d.2 p).card ≤ 1 then
              (if d.1 p ∪ d.2 p = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0 := by
          rw [← prod_subset (s₁ := pairPrimes d.1 d.2) (s₂ := univ) (subset_univ _)]
          · refine prod_congr rfl fun p hp => ?_
            rw [if_pos (hcard p), if_neg ((mem_pairPrimes_iff _ _ p).mp hp)]
          · intro p _ hnp
            have hem : d.1 p ∪ d.2 p = ∅ := by
              by_contra hne; exact hnp ((mem_pairPrimes_iff _ _ p).mpr hne)
            rw [if_pos (hcard p), if_pos hem]
        rw [← hprod_eq]
        have hprod_nn : 0 ≤ ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ) :=
          prod_nonneg fun p _ => localPrimeWeight_nonneg (siftedPrimes_prime p.2)
        have hc2 : |coeff d.1| * |coeff d.2| ≤ M_coeff ^ 2 := by
          rw [pow_two]; exact mul_le_mul (hcoeff_le _) (hcoeff_le _) (abs_nonneg _) hM_coeff_pos.le
        exact mul_le_mul_of_nonneg_right hc2 hprod_nn
      have h2 : (∑ d ∈ PairCompat,
          ∏ p : T, if (d.1 p ∪ d.2 p).card ≤ 1 then
            (if d.1 p ∪ d.2 p = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0) ≤
          ∑ d : (T → Finset (Fin 105)) × (T → Finset (Fin 105)),
          ∏ p : T, if (d.1 p ∪ d.2 p).card ≤ 1 then
            (if d.1 p ∪ d.2 p = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0 := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ =>
          prod_nonneg fun p _ => by
            split_ifs
            · exact zero_le_one
            · exact localPrimeWeight_nonneg (siftedPrimes_prime p.2)
            · exact le_rfl
      have h3 : (∑ d : (T → Finset (Fin 105)) × (T → Finset (Fin 105)),
          ∏ p : T, if (d.1 p ∪ d.2 p).card ≤ 1 then
            (if d.1 p ∪ d.2 p = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0) =
          ∏ p : T, ∑ ab : Finset (Fin 105) × Finset (Fin 105),
            if (ab.1 ∪ ab.2).card ≤ 1 then
              (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0 := by
        let f_loc : T → Finset (Fin 105) × Finset (Fin 105) → ℝ := fun p ab =>
          if (ab.1 ∪ ab.2).card ≤ 1 then
            (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0
        exact (Fintype.sum_equiv (MaynardCore.sievePairEquiv T (Fin 105))
          (fun d => ∏ p : T, f_loc p (d.1 p, d.2 p))
          (fun a => ∏ p : T, f_loc p (a p)) (fun _ => rfl)).trans (Fintype.prod_sum f_loc).symm
      have h4 : (∏ p : T, ∑ ab : Finset (Fin 105) × Finset (Fin 105),
          if (ab.1 ∪ ab.2).card ≤ 1 then
            (if ab.1 ∪ ab.2 = ∅ then (1 : ℝ) else localPrimeWeight (p : ℕ)) else 0) ≤
          (sieveEulerProduct W R_s) ^ 315 := by
        rw [← sieveEulerProduct_subtype, ← Finset.prod_pow]
        refine prod_le_prod (fun p _ => sum_nonneg fun ab _ => by
          split_ifs
          · exact zero_le_one
          · exact localPrimeWeight_nonneg (siftedPrimes_prime p.2)
          · exact le_rfl) (fun p _ => by
            have hle := local_pair_sum_le_pow (ι := Fin 105) (localPrimeWeight_nonneg (siftedPrimes_prime p.2))
            rw [Fintype.card_fin] at hle
            exact hle)
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (h3 ▸ h4)) (sq_nonneg _))
    have hinv3_bound : (3 : ℝ)⁻¹ ^ (M_neg + 1) ≤ ((Real.log X) ^ 1200)⁻¹ := by
      have hge1200 : (1200 : ℝ) * Real.log (Real.log X) ≤ ((M_neg + 1 : ℕ) : ℝ) := by
        have hc := Nat.le_ceil (600 * Real.log (Real.log X))
        dsimp only [M_neg, r]; push_cast; linarith
      have he_le_3 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hpow_le : (Real.log X) ^ 1200 ≤ (3 : ℝ) ^ (M_neg + 1) := by
        calc
          (Real.log X) ^ 1200 = (Real.exp (Real.log (Real.log X))) ^ 1200 := by
            rw [Real.exp_log hlogX_pos]
          _ = Real.exp ((1200 : ℕ) * Real.log (Real.log X)) := (Real.exp_nat_mul _ 1200).symm
          _ ≤ Real.exp ((M_neg + 1 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by simpa using hge1200)
          _ = (Real.exp 1) ^ (M_neg + 1) := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ (3 : ℝ) ^ (M_neg + 1) := pow_le_pow_left₀ (Real.exp_pos 1).le he_le_3 _
      rw [inv_pow]
      exact inv_anti₀ (pow_pos hlogX_pos 1200) hpow_le
    have hBrun_err : S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 ≤ (1 : ℝ) / 1000 := by
      have hStot_log : S_tot * (sieveEulerProduct W (R : ℝ)) ^ 3 ≤ M_brun * (Real.log X) ^ 528 := by
        have hEP_nn : 0 ≤ sieveEulerProduct W R_s := by linarith [sieveEulerProduct_ge_one W R_s]
        have hEPR_nn : 0 ≤ sieveEulerProduct W (R : ℝ) := by linarith [sieveEulerProduct_ge_one W (R : ℝ)]
        have h1 : S_tot ≤ C_box ^ 2 * (A₀ * Real.log X) ^ 525 := by
          calc
            S_tot ≤ M_coeff ^ 2 * (sieveEulerProduct W R_s) ^ 315 := hS_tot_le
            _ = C_box ^ 2 * (sieveEulerProduct W R_s) ^ 525 := by
              dsimp only [M_coeff]; rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
            _ ≤ C_box ^ 2 * (A₀ * Real.log X) ^ 525 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hEP_nn hEP_Rs_le 525) (sq_nonneg _)
        have h2 : (sieveEulerProduct W (R : ℝ)) ^ 3 ≤ (A₀ * Real.log X) ^ 3 :=
          pow_le_pow_left₀ hEPR_nn hEP_R_le 3
        calc
          S_tot * (sieveEulerProduct W (R : ℝ)) ^ 3
              ≤ (C_box ^ 2 * (A₀ * Real.log X) ^ 525) * (A₀ * Real.log X) ^ 3 :=
                mul_le_mul h1 h2 (pow_nonneg hEPR_nn 3) (by positivity)
          _ = M_brun * (Real.log X) ^ 528 := by
                dsimp only [M_brun]
                rw [mul_assoc, ← pow_add, mul_pow]; ring
      have hl_ge : Real.log X ≤ (Real.log X) ^ 672 := by
        calc Real.log X = Real.log X ^ 1 := (pow_one _).symm
          _ ≤ Real.log X ^ 672 := pow_le_pow_right₀ (by linarith) (by decide)
      calc
        S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3
            = (S_tot * (sieveEulerProduct W (R : ℝ)) ^ 3) * (3 : ℝ)⁻¹ ^ (M_neg + 1) := by ring
        _ ≤ (M_brun * (Real.log X) ^ 528) * ((Real.log X) ^ 1200)⁻¹ :=
            mul_le_mul hStot_log hinv3_bound (by positivity) (by positivity)
        _ = M_brun / (Real.log X) ^ 672 := by
            have hl528 : (Real.log X) ^ 528 ≠ 0 := pow_ne_zero 528 hlogX_pos.ne'
            have hl672 : (Real.log X) ^ 672 ≠ 0 := pow_ne_zero 672 hlogX_pos.ne'
            rw [show (1200 : ℕ) = 528 + 672 by rfl, pow_add, mul_inv]
            field_simp [hl528, hl672]
        _ ≤ M_brun / Real.log X :=
            div_le_div_of_nonneg_left (by dsimp only [M_brun]; positivity) hlogX_pos hl_ge
        _ ≤ (1 : ℝ) / 1000 := by
            rw [div_le_iff₀ hlogX_pos]
            linarith
    -- Reindexing Compat M over PairCompat × (T_R \ pairPrimes)
    have hCompat_reindex : ∀ (M : ℕ)
        (F : Finset T → (T → Finset (Fin 105)) × (T → Finset (Fin 105)) → ℝ),
        (∑ x ∈ Compat M, F x.1 x.2) =
          ∑ d ∈ PairCompat, ∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M), F e d := by
      intro M F
      rw [← sum_sigma PairCompat
        (fun d => (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M))
        (fun p => F p.2 p.1)]
      refine sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hmem, hdisj⟩ := mem_filter.mp hx
        obtain ⟨he, hd⟩ := mem_product.mp hmem
        obtain ⟨hesub, hecard⟩ := mem_filter.mp he
        refine mem_sigma.mpr ⟨hd, mem_filter.mpr ⟨mem_powerset.mpr fun p hp => ?_, hecard⟩⟩
        exact mem_sdiff.mpr ⟨mem_powerset.mp hesub hp, fun hpU => ((mem_pairPrimes_iff _ _ p).mp hpU) (hdisj p hp)⟩
      · intro p hp
        obtain ⟨hd, he⟩ := mem_sigma.mp hp
        obtain ⟨hesub, hecard⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun q hq =>
          (mem_sdiff.mp (mem_powerset.mp hesub hq)).1, hecard⟩, hd⟩, fun q hq => ?_⟩
        by_contra hne
        exact (mem_sdiff.mp (mem_powerset.mp hesub hq)).2 ((mem_pairPrimes_iff _ _ q).mpr hne)
      · intro ⟨_, _⟩ _; rfl
      · intro ⟨_, _⟩ _; rfl
      · intro _ _; rfl
    -- Shifted local prime parameters q₀, q₁
    let q₀ : ℕ → ℝ := fun p => if p < R then (p : ℝ) - 1 else (p : ℝ)
    let q₁ : ℕ → ℝ := fun p => if p < R then (p : ℝ) - 2 else (p : ℝ) - 1
    have hq₀ : ∀ p ∈ T, (p : ℝ) - 2 ≤ q₀ p ∧ q₀ p ≤ (p : ℝ) := fun p _ => by
      dsimp only [q₀]; split_ifs <;> constructor <;> linarith
    have hq₁ : ∀ p ∈ T, (p : ℝ) - 2 ≤ q₁ p ∧ q₁ p ≤ (p : ℝ) := fun p _ => by
      dsimp only [q₁]; split_ifs <;> constructor <;> linarith
    -- Factor-by-factor identities for V_main and L_main
    let V_actual : ℝ := ∑ q ∈ D_set, ∑ b ∈ range q, v q b / (q : ℝ)
    let V_main : ℝ := (E₀ / (W : ℝ)) * sieveModelMomentGen W R_s q₀ y (none : Option (Fin 105))
    have hV_main_eq : V_main = (W : ℝ)⁻¹ * ∑ d ∈ PairCompat,
        (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
        (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) := by
      dsimp only [V_main, sieveModelMomentGen]
      rw [← expanded_modelMoment_gen_eq_kernel (fun p : T => (p : ℕ)) (fun p : T => q₀ (p : ℕ)) y none]
      have hrestrict : (∑ d₁ : T → Finset (Fin 105), ∑ d₂ : T → Finset (Fin 105),
          coeff d₁ * coeff d₂ * ∏ p : T, localPairMeanGen (q₀ (p : ℕ)) none (d₁ p) (d₂ p)) =
          ∑ d ∈ PairCompat, coeff d.1 * coeff d.2 * ∏ p : T, localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p) := by
        rw [← Fintype.sum_prod_type']
        symm
        refine sum_subset (subset_univ _) fun d _ hnd => ?_
        by_cases h1 : coeff d.1 = 0
        · rw [h1, zero_mul, zero_mul]
        · by_cases h2 : coeff d.2 = 0
          · rw [h2, mul_zero, zero_mul]
          · have hd1 : d.1 ∈ Supp := mem_filter.mpr ⟨mem_univ _, h1⟩
            have hd2 : d.2 ∈ Supp := mem_filter.mpr ⟨mem_univ _, h2⟩
            have hnotcard : ¬ ∀ p : T, (d.1 p ∪ d.2 p).card ≤ 1 := fun hc =>
              hnd (mem_filter.mpr ⟨mem_product.mpr ⟨hd1, hd2⟩, hc⟩)
            push Not at hnotcard
            obtain ⟨p, hp⟩ := hnotcard
            have h1c := (hSupp_prop _ hd1).1 p
            have h2c := (hSupp_prop _ hd2).1 p
            have h1ne : d.1 p ≠ ∅ := by intro h; rw [h, empty_union] at hp; omega
            have h2ne : d.2 p ≠ ∅ := by intro h; rw [h, union_empty] at hp; omega
            have h1eq : (d.1 p).card = 1 := by
              have := card_pos.mpr (nonempty_iff_ne_empty.mpr h1ne); omega
            have h2eq : (d.2 p).card = 1 := by
              have := card_pos.mpr (nonempty_iff_ne_empty.mpr h2ne); omega
            obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1eq
            obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h2eq
            have hij : i ≠ j := by intro h; subst h; rw [hi, hj, union_idempotent, card_singleton] at hp; omega
            have hzero : localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p) = 0 := by
              rw [hi, hj]; exact localPairMeanGen_two _ none hij
            rw [prod_eq_zero (mem_univ p) hzero, mul_zero]
      rw [hrestrict, div_eq_mul_inv, mul_comm E₀, mul_assoc, mul_sum]
      refine congrArg ((W : ℝ)⁻¹ * ·) (sum_congr rfl fun d hd => ?_)
      have hcard := (mem_filter.mp hd).2
      have hprod_id : E₀ * (∏ p : T, localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p)) =
          (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹ *
          (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) := by
        have hE₀_univ : E₀ = ∏ p : T, if p ∈ T_R then 1 - ((p : ℕ) : ℝ)⁻¹ else 1 := by
          dsimp only [E₀]; rw [prod_ite, prod_const_one, mul_one]; exact prod_congr (by ext p; simp) (fun _ _ => rfl)
        have hU_univ : (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹ =
            ∏ p : T, if p ∈ pairPrimes d.1 d.2 then ((p : ℕ) : ℝ)⁻¹ else 1 := by
          unfold primeSubsetValue
          rw [Nat.cast_prod, ← prod_inv_distrib, prod_ite, prod_const_one, mul_one]
          exact prod_congr (by ext p; simp) (fun _ _ => rfl)
        have hS_univ : (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) =
            ∏ p : T, if p ∈ T_R ∧ p ∉ pairPrimes d.1 d.2 then 1 - ((p : ℕ) : ℝ)⁻¹ else 1 := by
          rw [prod_ite, prod_const_one, mul_one]
          exact prod_congr (by ext p; simp [Finset.mem_sdiff]) (fun _ _ => rfl)
        rw [hE₀_univ, hU_univ, hS_univ, ← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun p _ => ?_
        by_cases hpU : p ∈ pairPrimes d.1 d.2
        · have hne : d.1 p ∪ d.2 p ≠ ∅ := (mem_pairPrimes_iff _ _ p).mp hpU
          have hu_eq : (d.1 p ∪ d.2 p).card = 1 := by
            have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne); have := hcard p; omega
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hu_eq
          have hloc : localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p) = (q₀ (p : ℕ))⁻¹ := by
            rw [localPairMeanGen_union_singleton _ none hj, if_neg (Option.some_ne_none j)]
          rw [hloc, if_pos hpU, if_neg (show ¬ (p ∈ T_R ∧ p ∉ pairPrimes d.1 d.2) from fun h => h.2 hpU), mul_one]
          have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
          by_cases hpR : p ∈ T_R
          · have hlt : (p : ℕ) < R := (mem_filter.mp hpR).2
            rw [if_pos hpR]; dsimp only [q₀]; rw [if_pos hlt]
            have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
            have hp1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp0, hp1]
          · have hnlt : ¬ (p : ℕ) < R := fun h => hpR (mem_filter.mpr ⟨mem_univ _, h⟩)
            rw [if_neg hpR, one_mul]; dsimp only [q₀]; rw [if_neg hnlt]
        · have hem : d.1 p ∪ d.2 p = ∅ := by by_contra h; exact hpU ((mem_pairPrimes_iff _ _ p).mpr h)
          have hd1e : d.1 p = ∅ := (union_eq_empty.mp hem).1
          have hd2e : d.2 p = ∅ := (union_eq_empty.mp hem).2
          rw [hd1e, hd2e, localPairMeanGen_empty, mul_one, if_neg hpU, one_mul]
          by_cases hpR : p ∈ T_R
          · rw [if_pos hpR, if_pos ⟨hpR, hpU⟩]
          · rw [if_neg hpR, if_neg (fun h => hpR h.1)]
      calc
        E₀ * (coeff d.1 * coeff d.2 * ∏ p : T, localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p))
            = coeff d.1 * coeff d.2 * (E₀ * ∏ p : T, localPairMeanGen (q₀ (p : ℕ)) none (d.1 p) (d.2 p)) := by ring
        _ = coeff d.1 * coeff d.2 * ((primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹ *
            ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) := by rw [hprod_id]
        _ = _ := by ring
    have hV_err : |V_actual - V_main| ≤ (1 : ℝ) / 1000 := by
      have hV_act : V_actual = (W : ℝ)⁻¹ * ∑ d ∈ PairCompat,
          (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
          (∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
            (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) := by
        dsimp only [V_actual]
        have hrw : (∑ q ∈ D_set, ∑ b ∈ range q, v q b / (q : ℝ)) =
            ∑ q ∈ D_set, ∑ b ∈ range q, mkTable M_pos q b * ((q : ℝ)⁻¹) :=
          sum_congr rfl fun q _ => sum_congr rfl fun b _ => div_eq_mul_inv _ _
        rw [hrw, hcollapse M_pos le_rfl (fun q _ => (q : ℝ)⁻¹)]
        rw [hCompat_reindex M_pos (fun e d => wtOf (e, d) * (modOf W (e, d) : ℝ)⁻¹), mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun e he => ?_
        have hdisj : Disjoint e (pairPrimes d.1 d.2) := by
          rw [Finset.disjoint_left]
          intro p hpe
          exact (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp he).1 hpe)).2
        have hmod : (modOf W (e, d) : ℝ)⁻¹ = (W : ℝ)⁻¹ *
            (∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹ := by
          unfold modOf triplePrimes
          dsimp only
          have hpu : primeSubsetValue (e ∪ pairPrimes d.1 d.2) =
              primeSubsetValue e * primeSubsetValue (pairPrimes d.1 d.2) := by
            unfold primeSubsetValue; exact prod_union hdisj
          rw [hpu, Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv]
          unfold primeSubsetValue
          rw [Nat.cast_prod, prod_inv_distrib]
          ring
        dsimp only [wtOf]
        rw [hmod]; ring
      rw [hV_act, hV_main_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (by exact_mod_cast hW_pos : (0 : ℝ) < W))]
      have hWinv : (W : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hW_pos)
      have hdiff_le : |∑ d ∈ PairCompat,
            (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
            ((∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) -
             ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹))| ≤
          S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 := by
        calc
          _ ≤ ∑ d ∈ PairCompat, |coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹| *
              |(∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
                (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) -
               ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)| := by
                refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
                rw [abs_mul]
          _ ≤ ∑ d ∈ PairCompat, (|coeff d.1| * |coeff d.2| * ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) *
              ((3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3) := by
                refine sum_le_sum fun d _ => ?_
                have hc_le : |coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹| ≤
                    |coeff d.1| * |coeff d.2| * ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ) := by
                  have hinv_nn : 0 ≤ (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹ :=
                    inv_nonneg.mpr (Nat.cast_nonneg _)
                  rw [abs_mul, abs_mul, abs_of_nonneg hinv_nn]
                  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  unfold primeSubsetValue
                  rw [Nat.cast_prod, ← prod_inv_distrib]
                  refine prod_le_prod (fun _ _ => by positivity) (fun p _ => ?_)
                  have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
                  unfold localPrimeWeight
                  exact inv_anti₀ (by linarith) (by linarith)
                have htail_d := brun_chernoff_tail (T_R \ pairPrimes d.1 d.2)
                  (fun p : T => ((p : ℕ) : ℝ)⁻¹) (fun _ _ => by positivity) M_pos
                have h3pow : (3 : ℝ)⁻¹ ^ (M_pos + 1) ≤ (3 : ℝ)⁻¹ ^ (M_neg + 1) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp only [M_pos, M_neg]; omega)
                have hEP_d : (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 + ((p : ℕ) : ℝ)⁻¹)) ≤ sieveEulerProduct W (R : ℝ) := by
                  calc
                    ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 + ((p : ℕ) : ℝ)⁻¹)
                        ≤ ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 + localPrimeWeight (p : ℕ)) := by
                          refine prod_le_prod (fun _ _ => by positivity) (fun p _ => ?_)
                          have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
                          unfold localPrimeWeight
                          have : ((p : ℕ) : ℝ)⁻¹ ≤ (((p : ℕ) : ℝ) - 1)⁻¹ := inv_anti₀ (by linarith) (by linarith)
                          linarith
                    _ ≤ ∏ p ∈ T_R, (1 + localPrimeWeight (p : ℕ)) :=
                          real_prod_le_prod_of_subset_of_one_le sdiff_subset fun p _ =>
                            by linarith [localPrimeWeight_nonneg (siftedPrimes_prime p.2)]
                    _ ≤ sieveEulerProduct W (R : ℝ) := hTR_EP_le
                have htail_d' : |(∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
                    (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) -
                    ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)| ≤
                    (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 :=
                  htail_d.trans (mul_le_mul h3pow (pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity) hEP_d 3)
                    (by positivity) (by positivity))
                exact mul_le_mul hc_le htail_d' (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  (prod_nonneg fun p _ => localPrimeWeight_nonneg (siftedPrimes_prime p.2)))
          _ = S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 := by
                rw [← sum_mul]; dsimp only [S_tot]; ring
      rw [← sum_sub_distrib]
      have hfactor : ∀ d : (T → Finset (Fin 105)) × (T → Finset (Fin 105)),
          (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
            (∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) -
          (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
            (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) =
          (coeff d.1 * coeff d.2 * (primeSubsetValue (pairPrimes d.1 d.2) : ℝ)⁻¹) *
            ((∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_pos),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, ((p : ℕ) : ℝ)⁻¹) -
             ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - ((p : ℕ) : ℝ)⁻¹)) := fun _ => by ring
      simp_rw [hfactor]
      calc
        (W : ℝ)⁻¹ * |_| ≤ 1 * (S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3) :=
          mul_le_mul hWinv hdiff_le (abs_nonneg _) zero_le_one
        _ ≤ (1 : ℝ) / 1000 := by rw [one_mul]; exact hBrun_err
    -- Same for L_actual m and L_main m
    let L_actual : Fin 105 → ℝ := fun m =>
      ∑ q ∈ D_set, ∑ b ∈ range q, c q b *
        (if (36 ^ (m.val + 1) * b + 1).Coprime (36 ^ (m.val + 1) * q)
         then ((36 ^ (m.val + 1) : ℕ) : ℝ) / ((36 ^ (m.val + 1) * q).totient : ℝ) else 0)
    let L_main : Fin 105 → ℝ := fun m =>
      (E₁ / (W.totient : ℝ)) * sieveModelMomentGen W R_s q₁ y (some m)
    have hL_err : ∀ m : Fin 105, |L_actual m - L_main m| ≤ (1 : ℝ) / 1000 := by
      intro m
      have hL_main_eq : L_main m = (W.totient : ℝ)⁻¹ * ∑ d ∈ PairCompat,
          (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
            coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
          (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) := by
        dsimp only [L_main, sieveModelMomentGen]
        rw [← expanded_modelMoment_gen_eq_kernel (fun p : T => (p : ℕ)) (fun p : T => q₁ (p : ℕ)) y (some m)]
        have hrestrict : (∑ d₁ : T → Finset (Fin 105), ∑ d₂ : T → Finset (Fin 105),
            coeff d₁ * coeff d₂ * ∏ p : T, localPairMeanGen (q₁ (p : ℕ)) (some m) (d₁ p) (d₂ p)) =
            ∑ d ∈ PairCompat, coeff d.1 * coeff d.2 *
              ∏ p : T, localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p) := by
          rw [← Fintype.sum_prod_type']
          symm
          refine sum_subset (subset_univ _) fun d _ hnd => ?_
          by_cases h1 : coeff d.1 = 0
          · rw [h1, zero_mul, zero_mul]
          · by_cases h2 : coeff d.2 = 0
            · rw [h2, mul_zero, zero_mul]
            · have hd1 : d.1 ∈ Supp := mem_filter.mpr ⟨mem_univ _, h1⟩
              have hd2 : d.2 ∈ Supp := mem_filter.mpr ⟨mem_univ _, h2⟩
              have hnotcard : ¬ ∀ p : T, (d.1 p ∪ d.2 p).card ≤ 1 := fun hc =>
                hnd (mem_filter.mpr ⟨mem_product.mpr ⟨hd1, hd2⟩, hc⟩)
              push Not at hnotcard
              obtain ⟨p, hp⟩ := hnotcard
              have h1c := (hSupp_prop _ hd1).1 p
              have h2c := (hSupp_prop _ hd2).1 p
              have h1ne : d.1 p ≠ ∅ := by intro h; rw [h, empty_union] at hp; omega
              have h2ne : d.2 p ≠ ∅ := by intro h; rw [h, union_empty] at hp; omega
              have h1eq : (d.1 p).card = 1 := by
                have := card_pos.mpr (nonempty_iff_ne_empty.mpr h1ne); omega
              have h2eq : (d.2 p).card = 1 := by
                have := card_pos.mpr (nonempty_iff_ne_empty.mpr h2ne); omega
              obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1eq
              obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h2eq
              have hij : i ≠ j := by intro h; subst h; rw [hi, hj, union_idempotent, card_singleton] at hp; omega
              have hzero : localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p) = 0 := by
                rw [hi, hj]; exact localPairMeanGen_two _ (some m) hij
              rw [prod_eq_zero (mem_univ p) hzero, mul_zero]
        rw [hrestrict, div_eq_mul_inv, mul_comm E₁, mul_assoc, mul_sum]
        refine congrArg ((W.totient : ℝ)⁻¹ * ·) (sum_congr rfl fun d hd => ?_)
        have hcard := (mem_filter.mp hd).2
        by_cases hnotm : ∀ p : T, m ∉ d.1 p ∪ d.2 p
        · rw [if_pos hnotm]
          have hprod_id : E₁ * (∏ p : T, localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p)) =
              (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) *
              (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) := by
            have hE₁_univ : E₁ = ∏ p : T, if p ∈ T_R then 1 - localPrimeWeight (p : ℕ) else 1 := by
              dsimp only [E₁, localPrimeWeight]
              rw [prod_ite, prod_const_one, mul_one]
              exact prod_congr (by ext p; simp) (fun _ _ => rfl)
            have hU_univ : (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) =
                ∏ p : T, if p ∈ pairPrimes d.1 d.2 then localPrimeWeight (p : ℕ) else 1 := by
              rw [prod_ite, prod_const_one, mul_one]
              exact prod_congr (by ext p; simp) (fun _ _ => rfl)
            have hS_univ : (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) =
                ∏ p : T, if p ∈ T_R ∧ p ∉ pairPrimes d.1 d.2 then 1 - localPrimeWeight (p : ℕ) else 1 := by
              rw [prod_ite, prod_const_one, mul_one]
              exact prod_congr (by ext p; simp [Finset.mem_sdiff]) (fun _ _ => rfl)
            rw [hE₁_univ, hU_univ, hS_univ, ← prod_mul_distrib, ← prod_mul_distrib]
            refine prod_congr rfl fun p _ => ?_
            by_cases hpU : p ∈ pairPrimes d.1 d.2
            · have hne : d.1 p ∪ d.2 p ≠ ∅ := (mem_pairPrimes_iff _ _ p).mp hpU
              have hu_eq : (d.1 p ∪ d.2 p).card = 1 := by
                have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne); have := hcard p; omega
              obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hu_eq
              have hjm : j ≠ m := fun h => hnotm p (hj ▸ h ▸ mem_singleton_self j)
              have hloc : localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p) = (q₁ (p : ℕ))⁻¹ := by
                rw [localPairMeanGen_union_singleton _ (some m) hj, if_neg (fun h => hjm (Option.some.inj h))]
              rw [hloc, if_pos hpU, if_neg (show ¬ (p ∈ T_R ∧ p ∉ pairPrimes d.1 d.2) from fun h => h.2 hpU), mul_one]
              have hp5 : (5 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT_ge5 p p.2
              by_cases hpR : p ∈ T_R
              · have hlt : (p : ℕ) < R := (mem_filter.mp hpR).2
                rw [if_pos hpR]; dsimp only [q₁, localPrimeWeight]; rw [if_pos hlt]
                have hp1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
                have hp2 : ((p : ℕ) : ℝ) - 2 ≠ 0 := by linarith
                field_simp [hp1, hp2]
                ring
              · have hnlt : ¬ (p : ℕ) < R := fun h => hpR (mem_filter.mpr ⟨mem_univ _, h⟩)
                rw [if_neg hpR, one_mul]; dsimp only [q₁, localPrimeWeight]; rw [if_neg hnlt]
            · have hem : d.1 p ∪ d.2 p = ∅ := by by_contra h; exact hpU ((mem_pairPrimes_iff _ _ p).mpr h)
              have hd1e : d.1 p = ∅ := (union_eq_empty.mp hem).1
              have hd2e : d.2 p = ∅ := (union_eq_empty.mp hem).2
              rw [hd1e, hd2e, localPairMeanGen_empty, mul_one, if_neg hpU, one_mul]
              by_cases hpR : p ∈ T_R
              · rw [if_pos hpR, if_pos ⟨hpR, hpU⟩]
              · rw [if_neg hpR, if_neg (fun h => hpR h.1)]
          calc
            E₁ * (coeff d.1 * coeff d.2 * ∏ p : T, localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p))
                = coeff d.1 * coeff d.2 * (E₁ * ∏ p : T, localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p)) := by ring
            _ = coeff d.1 * coeff d.2 * ((∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) *
                ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) := by rw [hprod_id]
            _ = _ := by ring
        · rw [if_neg hnotm, zero_mul]
          push Not at hnotm
          obtain ⟨p, hpm⟩ := hnotm
          have hsing : d.1 p ∪ d.2 p = {m} :=
            (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hpm) (by simpa using hcard p)).symm
          have hzero : localPairMeanGen (q₁ (p : ℕ)) (some m) (d.1 p) (d.2 p) = 0 := by
            rw [localPairMeanGen_union_singleton _ (some m) hsing, if_pos rfl]
          rw [prod_eq_zero (mem_univ p) hzero, mul_zero, mul_zero]
      have hL_act : L_actual m = (W.totient : ℝ)⁻¹ * ∑ d ∈ PairCompat,
          (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
            coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
          (∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_neg),
            (-1 : ℝ) ^ e.card * ∏ p ∈ e, localPrimeWeight (p : ℕ)) := by
        dsimp only [L_actual, c]
        rw [hcollapse M_neg (by dsimp only [M_neg, M_pos]; omega)]
        rw [hCompat_reindex M_neg (fun e d => wtOf (e, d) *
          (if (36 ^ (m.val + 1) * resOf W ν hW_pos (e, d) + 1).Coprime (36 ^ (m.val + 1) * modOf W (e, d))
           then ((36 ^ (m.val + 1) : ℕ) : ℝ) / ((36 ^ (m.val + 1) * modOf W (e, d)).totient : ℝ) else 0)),
          mul_sum]
        refine sum_congr rfl fun d hd => ?_
        have hcard := (mem_filter.mp hd).2
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun e he => ?_
        have hdisj_p : ∀ p ∈ e, d.1 p ∪ d.2 p = ∅ := fun p hpe => by
          by_contra hne
          exact (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp he).1 hpe)).2 ((mem_pairPrimes_iff _ _ p).mpr hne)
        have hdisj : Disjoint e (pairPrimes d.1 d.2) := by
          rw [Finset.disjoint_left]; intro p hpe
          exact (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp he).1 hpe)).2
        have hcop_iff := coprime_form_resOf_iff hW_pos hν_forms hT_gt36 (x := (e, d)) hcard hdisj_p m
        have h2d : 2 ∣ modOf W (e, d) := dvd_mul_of_dvd_left h2W _
        have h3d : 3 ∣ modOf W (e, d) := dvd_mul_of_dvd_left h3W _
        have htot_cancel : ((36 ^ (m.val + 1) : ℕ) : ℝ) / ((36 ^ (m.val + 1) * modOf W (e, d)).totient : ℝ) =
            ((modOf W (e, d)).totient : ℝ)⁻¹ := by
          rw [totient_mul_36_pow h2d h3d (m.val + 1), Nat.cast_mul,
            div_mul_eq_div_div, div_self (by positivity), one_div]
        have htot_split : ((modOf W (e, d)).totient : ℝ)⁻¹ =
            (W.totient : ℝ)⁻¹ * (∏ p ∈ e, localPrimeWeight (p : ℕ)) *
            (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) := by
          rw [totient_modOf_eq (e, d)]
          unfold triplePrimes
          dsimp only
          rw [prod_union hdisj, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod,
            mul_inv, mul_inv, ← prod_inv_distrib, ← prod_inv_distrib]
          have hcast_sub : ∀ s : Finset T, (∏ p ∈ s, (((p : ℕ) - 1 : ℕ) : ℝ)⁻¹) =
              ∏ p ∈ s, localPrimeWeight (p : ℕ) := fun s =>
            prod_congr rfl fun p _ => by
              unfold localPrimeWeight
              rw [Nat.cast_sub (siftedPrimes_prime p.2).one_le, Nat.cast_one]
          rw [hcast_sub e, hcast_sub (pairPrimes d.1 d.2)]
          ring
        by_cases hnotm : ∀ p : T, m ∉ d.1 p ∪ d.2 p
        · rw [if_pos (hcop_iff.mpr hnotm), if_pos hnotm, htot_cancel, htot_split]
          dsimp only [wtOf]; ring
        · rw [if_neg (fun h => hnotm (hcop_iff.mp h)), if_neg hnotm, mul_zero, zero_mul, mul_zero]
      rw [hL_act, hL_main_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hW_pos : (0 : ℝ) < W.totient))]
      have hWtinv : (W.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hW_pos)
      rw [← sum_sub_distrib]
      have hfactor : ∀ d : (T → Finset (Fin 105)) × (T → Finset (Fin 105)),
          (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
            coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
            (∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_neg),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, localPrimeWeight (p : ℕ)) -
          (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
            coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
            (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) =
          (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
            coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
            ((∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_neg),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, localPrimeWeight (p : ℕ)) -
             ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))) := fun _ => by ring
      simp_rw [hfactor]
      have hdiff_le : |∑ d ∈ PairCompat,
            (if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
              coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0) *
            ((∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_neg),
              (-1 : ℝ) ^ e.card * ∏ p ∈ e, localPrimeWeight (p : ℕ)) -
             ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ)))| ≤
          S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 := by
        calc
          _ ≤ ∑ d ∈ PairCompat,
              |(if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
                coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0)| *
              |(∑ e ∈ (T_R \ pairPrimes d.1 d.2).powerset.filter (fun e => e.card ≤ M_neg),
                (-1 : ℝ) ^ e.card * ∏ p ∈ e, localPrimeWeight (p : ℕ)) -
               ∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 - localPrimeWeight (p : ℕ))| := by
                refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
                rw [abs_mul]
          _ ≤ ∑ d ∈ PairCompat, (|coeff d.1| * |coeff d.2| * ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) *
              ((3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3) := by
                refine sum_le_sum fun d _ => ?_
                have hprod_nn : 0 ≤ ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ) :=
                  prod_nonneg fun p _ => localPrimeWeight_nonneg (siftedPrimes_prime p.2)
                have hcoef : |(if ∀ p : T, m ∉ d.1 p ∪ d.2 p then
                    coeff d.1 * coeff d.2 * (∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ)) else 0)| ≤
                    |coeff d.1| * |coeff d.2| * ∏ p ∈ pairPrimes d.1 d.2, localPrimeWeight (p : ℕ) := by
                  split_ifs
                  · rw [abs_mul, abs_mul, abs_of_nonneg hprod_nn]
                  · rw [abs_zero]; exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hprod_nn
                have htail_d := brun_chernoff_tail (T_R \ pairPrimes d.1 d.2)
                  (fun p : T => localPrimeWeight (p : ℕ))
                  (fun p _ => localPrimeWeight_nonneg (siftedPrimes_prime p.2)) M_neg
                have hEP_d : (∏ p ∈ T_R \ pairPrimes d.1 d.2, (1 + localPrimeWeight (p : ℕ))) ≤
                    sieveEulerProduct W (R : ℝ) :=
                  (real_prod_le_prod_of_subset_of_one_le sdiff_subset fun p _ =>
                    by linarith [localPrimeWeight_nonneg (siftedPrimes_prime p.2)]).trans hTR_EP_le
                have htail_d' := htail_d.trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (prod_nonneg fun p _ => by linarith [localPrimeWeight_nonneg (siftedPrimes_prime p.2)]) hEP_d 3)
                  (by positivity))
                exact mul_le_mul hcoef htail_d' (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hprod_nn)
          _ = S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3 := by
                rw [← sum_mul]; dsimp only [S_tot]; ring
      calc
        (W.totient : ℝ)⁻¹ * |_| ≤ 1 * (S_tot * (3 : ℝ)⁻¹ ^ (M_neg + 1) * (sieveEulerProduct W (R : ℝ)) ^ 3) :=
          mul_le_mul hWtinv hdiff_le (abs_nonneg _) zero_le_one
        _ ≤ (1 : ℝ) / 1000 := by rw [one_mul]; exact hBrun_err
    -- Apply MaynardCore model approximation to q₀ and q₁
    let U_sc : ℝ := boxScale W L R_s
    have hU_eq : U_sc = c_U * Real.log X := by
      dsimp only [U_sc, boxScale, c_U]
      rw [hlogRs_eq]; ring
    have hU_pos : 0 < U_sc := boxScale_pos hW_pos hL (by linarith)
    have hdeg_none : sieveDegree (none : Option (Fin 105)) = 105 := by
      simp [sieveDegree, Fintype.card_fin]
    have hdeg_some : ∀ m : Fin 105, sieveDegree (some m) = 106 := fun _ => by
      simp [sieveDegree, Fintype.card_fin]
    have hV_main_le : V_main ≤ (E₀ / (W : ℝ)) * ((I_box + ε) * U_sc ^ 105) := by
      have ha := happroxX none q₀ hq₀
      rw [hdeg_none, boxMomentPolynomial_one_none] at ha
      have hle : sieveModelMomentGen W R_s q₀ y none / U_sc ^ 105 ≤ I_box + ε := by
        linarith [(abs_le.mp ha).2]
      have hmul := (div_le_iff₀ (pow_pos hU_pos 105)).mp hle
      exact mul_le_mul_of_nonneg_left hmul (div_nonneg hE₀_pos.le (Nat.cast_nonneg W))
    have hL_main_ge : ∀ m : Fin 105, (E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106) ≤ L_main m := by
      intro m
      have ha := happroxX (some m) q₁ hq₁
      rw [hdeg_some m, boxMomentPolynomial_some_eq_of_perm hL c_box hc_perm m] at ha
      have hge : J₀_box - ε ≤ sieveModelMomentGen W R_s q₁ y (some m) / U_sc ^ 106 := by
        linarith [(abs_le.mp ha).1]
      have hmul := (le_div_iff₀ (pow_pos hU_pos 106)).mp hge
      exact mul_le_mul_of_nonneg_left hmul (div_nonneg hE₁_pos.le (Nat.cast_nonneg W.totient))
    have hE₀_lb : (A₀ * Real.log X)⁻¹ ≤ E₀ :=
      (inv_anti₀ (by linarith [sieveEulerProduct_ge_one W (R : ℝ)]) hEP_R_le).trans hE₀_ge
    have hscale_lb : c_scale * Real.log X ≤ (E₀ / (W : ℝ)) * U_sc ^ 105 := by
      have hlog104 : Real.log X ≤ Real.log X ^ 104 := by
        calc Real.log X = Real.log X ^ 1 := (pow_one _).symm
          _ ≤ Real.log X ^ 104 := pow_le_pow_right₀ (by linarith) (by decide)
      have h1 : c_scale * Real.log X ^ 104 ≤ (E₀ / (W : ℝ)) * U_sc ^ 105 := by
        rw [hU_eq, mul_pow]
        have hW' : (0 : ℝ) < W := by exact_mod_cast hW_pos
        have heq : c_scale * Real.log X ^ 104 = ((A₀ * Real.log X)⁻¹ / (W : ℝ)) * (c_U ^ 105 * Real.log X ^ 105) := by
          dsimp only [c_scale]
          rw [show (105 : ℕ) = 104 + 1 by rfl, pow_succ]
          field_simp [hW'.ne', hA₀_pos.ne', hlogX_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hE₀_lb hW'.le)
          (mul_nonneg (pow_nonneg hc_U_pos.le 105) (pow_nonneg hlogX_pos.le 105))
      exact (mul_le_mul_of_nonneg_left hlog104 hc_scale_pos.le).trans h1
    constructor
    -- Condition (6): ∀ i ∈ Icc 1 105, 0 ≤ L i
    · intro i hi
      dsimp only
      have hi1 := (mem_Icc.mp hi).1
      have hi2 := (mem_Icc.mp hi).2
      let m : Fin 105 := ⟨i - 1, by omega⟩
      have hm_eq : m.val + 1 = i := by dsimp only [m]; omega
      have hLm_ge : (2 : ℝ) ≤ L_main m := by
        have hlog105 : Real.log X ≤ Real.log X ^ 105 := by
          calc Real.log X = Real.log X ^ 1 := (pow_one _).symm
            _ ≤ Real.log X ^ 105 := pow_le_pow_right₀ (by linarith) (by decide)
        have hWt' : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW_pos
        have h1 : c_Lmain * Real.log X ^ 105 ≤ (E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106) := by
          rw [hU_eq, mul_pow]
          have hE1_lb : ((999996 : ℝ) / 1000000) * (A₀ * Real.log X)⁻¹ ≤ E₁ :=
            (mul_le_mul_of_nonneg_left hE₀_lb (by norm_num)).trans hE₁_ge
          have heq : c_Lmain * Real.log X ^ 105 =
              (((999996 : ℝ) / 1000000) * (A₀ * Real.log X)⁻¹ / (W.totient : ℝ)) *
                ((J₀_box - ε) * (c_U ^ 106 * Real.log X ^ 106)) := by
            dsimp only [c_Lmain]
            rw [show (106 : ℕ) = 105 + 1 by rfl, pow_succ]
            field_simp [hWt'.ne', hA₀_pos.ne', hlogX_pos.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hE1_lb hWt'.le)
            (mul_nonneg (by linarith) (mul_nonneg (pow_nonneg hc_U_pos.le 106) (pow_nonneg hlogX_pos.le 106)))
        have h2 : (2 : ℝ) ≤ c_Lmain * Real.log X := by
          have := (div_le_iff₀ hc_Lmain_pos).mp hlog_ge_Lmain
          linarith
        exact h2.trans ((mul_le_mul_of_nonneg_left hlog105 hc_Lmain_pos.le).trans (h1.trans (hL_main_ge m)))
      have hact_eq : (∑ d ∈ D_set, ∑ b ∈ range d, c d b *
          (if (36 ^ i * b + 1).Coprime (36 ^ i * d) then ((36 ^ i : ℕ) : ℝ) / ((36 ^ i * d).totient : ℝ) else 0)) =
          L_actual m := by
        dsimp only [L_actual]; rw [hm_eq]
      rw [hact_eq]
      have herr_m := (abs_le.mp (hL_err m)).1
      linarith
    -- Condition (7): (∑ v d b / d) + 3 ≤ (99999/100000 / log X) * ∑ i ∈ Icc 1 105, L i
    · dsimp only
      have hsum_L_eq : (∑ i ∈ Icc 1 105, ∑ d ∈ D_set, ∑ b ∈ range d, c d b *
          (if (36 ^ i * b + 1).Coprime (36 ^ i * d) then ((36 ^ i : ℕ) : ℝ) / ((36 ^ i * d).totient : ℝ) else 0)) =
          ∑ m : Fin 105, L_actual m := by
        refine sum_nbij' (fun i => ⟨(i - 1) % 105, Nat.mod_lt _ (by decide)⟩) (fun m => m.val + 1)
          ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro m _; exact mem_Icc.mpr ⟨by omega, by omega⟩
        · intro i hi
          have h1 := (mem_Icc.mp hi).1; have h2 := (mem_Icc.mp hi).2
          change (i - 1) % 105 + 1 = i
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · intro m _; apply Fin.ext; exact Nat.mod_eq_of_lt m.isLt
        · intro i hi
          have h1 := (mem_Icc.mp hi).1; have h2 := (mem_Icc.mp hi).2
          have hm_eq : (i - 1) % 105 + 1 = i := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          dsimp only [L_actual]; rw [hm_eq]
      change V_actual + 3 ≤ ((99999 : ℝ) / 100000 / Real.log X) * _
      rw [hsum_L_eq]
      have hsum_L_ge : (∑ m : Fin 105, L_main m) - 105 / 1000 ≤ ∑ m : Fin 105, L_actual m := by
        have hpt : ∀ m : Fin 105, L_main m - 1 / 1000 ≤ L_actual m := fun m => by
          linarith [(abs_le.mp (hL_err m)).1]
        calc
          (∑ m : Fin 105, L_main m) - 105 / 1000
              = ∑ m : Fin 105, (L_main m - 1 / 1000) := by
                rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ m : Fin 105, L_actual m := sum_le_sum fun m _ => hpt m
      have hfactor_pos : 0 < ((99999 : ℝ) / 100000 / Real.log X) := by positivity
      have hsmall_err : ((99999 : ℝ) / 100000 / Real.log X) * (105 / 1000) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hlogX_pos]
        linarith
      have hRHS_ge : ((99999 : ℝ) / 100000 / Real.log X) * (∑ m : Fin 105, L_main m) - 1 ≤
          ((99999 : ℝ) / 100000 / Real.log X) * (∑ m : Fin 105, L_actual m) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_L_ge hfactor_pos.le
        rw [mul_sub] at h1
        linarith
      have hsum_main_ge : (105 : ℝ) * ((E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106)) ≤
          ∑ m : Fin 105, L_main m := by
        calc
          (105 : ℝ) * ((E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106))
              = ∑ _m : Fin 105, ((E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106)) := by
                rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
          _ ≤ ∑ m : Fin 105, L_main m := sum_le_sum fun m _ => hL_main_ge m
      have hmain_cancel : ((99999 : ℝ) / 100000 / Real.log X) *
          ((105 : ℝ) * ((E₁ / (W.totient : ℝ)) * ((J₀_box - ε) * U_sc ^ 106))) =
          (E₁ / (W : ℝ)) * U_sc ^ 105 *
            (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by
        have hWt0 : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hW_pos).ne'
        have hW0 : (W : ℝ) ≠ 0 := by exact_mod_cast hW_pos.ne'
        have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
        rw [show (106 : ℕ) = 105 + 1 by rfl, pow_succ U_sc 105]
        generalize U_sc ^ 105 = U105
        rw [hU_eq]
        dsimp only [c_U]
        field_simp [hWt0, hW0, hL0, hlogX_pos.ne']
      have hcoeff_gap : (I_box + ε) + ((1 : ℝ) / 10000) * I_box ≤
          ((999996 : ℝ) / 1000000) *
            (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by
        have hJ_lb : ((999999 : ℝ) / 1000000) * ((40018 : ℝ) / 10000 * I_box) ≤
            ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε) := by
          have h1 : ((999999 : ℝ) / 1000000) * J₀_box ≤ J₀_box - ε := by linarith
          calc
            ((999999 : ℝ) / 1000000) * ((40018 : ℝ) / 10000 * I_box)
                ≤ ((999999 : ℝ) / 1000000) * (((105 : ℝ) / (L : ℝ)) * J₀_box) :=
                  mul_le_mul_of_nonneg_left hgap_box'.le (by norm_num)
            _ = ((105 : ℝ) / (L : ℝ)) * (((999999 : ℝ) / 1000000) * J₀_box) := by ring
            _ ≤ ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
        have hnum : (1000001 : ℝ) / 1000000 + (1 : ℝ) / 10000 ≤
            ((999996 : ℝ) / 1000000) * ((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) *
              ((999999 : ℝ) / 1000000) * ((40018 : ℝ) / 10000) := by norm_num
        have hI_ub : I_box + ε + (1 : ℝ) / 10000 * I_box ≤
            ((1000001 : ℝ) / 1000000 + (1 : ℝ) / 10000) * I_box := by linarith
        calc
          I_box + ε + (1 : ℝ) / 10000 * I_box
              ≤ ((1000001 : ℝ) / 1000000 + (1 : ℝ) / 10000) * I_box := hI_ub
          _ ≤ (((999996 : ℝ) / 1000000) * ((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) *
                ((999999 : ℝ) / 1000000) * ((40018 : ℝ) / 10000)) * I_box :=
                mul_le_mul_of_nonneg_right hnum hI_pos'.le
          _ = ((999996 : ℝ) / 1000000) * ((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) *
                (((999999 : ℝ) / 1000000) * ((40018 : ℝ) / 10000 * I_box)) := by ring
          _ ≤ ((999996 : ℝ) / 1000000) * ((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) *
                (((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) :=
                mul_le_mul_of_nonneg_left hJ_lb (by norm_num)
          _ = ((999996 : ℝ) / 1000000) *
                (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by ring
      have hsurplus : (10 : ℝ) ≤ (E₀ / (W : ℝ)) * U_sc ^ 105 * (((1 : ℝ) / 10000) * I_box) := by
        have h1 : (10 : ℝ) ≤ c_scale * Real.log X * (((1 : ℝ) / 10000) * I_box) := by
          have hmul := (div_le_iff₀ (mul_pos hI_pos' hc_scale_pos)).mp hlog_ge_scale
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right hscale_lb (by positivity))
      have hmain_diff : V_main + 10 ≤
          ((99999 : ℝ) / 100000 / Real.log X) * (∑ m : Fin 105, L_main m) := by
        have hstep1 : V_main + 10 ≤ (E₀ / (W : ℝ)) * U_sc ^ 105 * (I_box + ε + (1 : ℝ) / 10000 * I_box) := by
          have : (E₀ / (W : ℝ)) * ((I_box + ε) * U_sc ^ 105) +
              (E₀ / (W : ℝ)) * U_sc ^ 105 * (((1 : ℝ) / 10000) * I_box) =
              (E₀ / (W : ℝ)) * U_sc ^ 105 * (I_box + ε + (1 : ℝ) / 10000 * I_box) := by ring
          linarith
        have hstep2 : (E₀ / (W : ℝ)) * U_sc ^ 105 * (I_box + ε + (1 : ℝ) / 10000 * I_box) ≤
            (E₁ / (W : ℝ)) * U_sc ^ 105 *
              (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by
          calc
            (E₀ / (W : ℝ)) * U_sc ^ 105 * (I_box + ε + (1 : ℝ) / 10000 * I_box)
                ≤ (E₀ / (W : ℝ)) * U_sc ^ 105 * (((999996 : ℝ) / 1000000) *
                    (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε))) :=
                  mul_le_mul_of_nonneg_left hcoeff_gap
                    (mul_nonneg (div_nonneg hE₀_pos.le (Nat.cast_nonneg W)) (pow_nonneg hU_pos.le 105))
            _ = (((999996 : ℝ) / 1000000) * E₀ / (W : ℝ)) * U_sc ^ 105 *
                  (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by ring
            _ ≤ (E₁ / (W : ℝ)) * U_sc ^ 105 *
                  (((99999 : ℝ) / 100000) * ((249945 : ℝ) / 1000000) * ((105 : ℝ) / (L : ℝ)) * (J₀_box - ε)) := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hE₁_ge (Nat.cast_nonneg W))
                      (pow_nonneg hU_pos.le 105))
                    (by
                      have hJpos : 0 < J₀_box - ε := by linarith
                      have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
                      positivity)
        have hstep3 := mul_le_mul_of_nonneg_left hsum_main_ge hfactor_pos.le
        rw [hmain_cancel] at hstep3
        exact hstep1.trans (hstep2.trans hstep3)
      have hV_ub : V_actual ≤ V_main + 1 / 1000 := by linarith [(abs_le.mp hV_err).2]
      linarith

end MaynardBrun

theorem UniquenessProof.case7 : OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H4 :=
  MaynardBrun.main_H4
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404467 (@kent234535)
section
open Nat Erdos456

namespace UniqueTotient

def SieveBound : Prop :=
  ∀ B : ℕ, ∃ (X R : ℕ) (T : Finset ℕ), B < X ∧ 36 ^ 105 * (2 * X) < T.card * R ∧
    ∀ n ∈ T, X < n ∧ n ≤ 2 * X ∧
      (∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 105 ∧
        Nat.Prime (36 ^ i * n + 1) ∧ Nat.Prime (36 ^ j * n + 1)

open Finset Filter

/- 先把斜率 A 的线性式在剩余类上的计数换成普通素数在模 A * d 的计数。 -/
def ap (X A q a : ℕ) : ℕ :=
  ((Ioc (A * X + 1) (A * (2 * X) + 1)).filter
    fun p => p.Prime ∧ p ≡ a [MOD q]).card

lemma ap_reindex (X A d b : ℕ) (ha : 0 < A) :
    ((Ioc X (2 * X)).filter (fun n =>
      (A * n + 1).Prime ∧ n ≡ b [MOD d])).card =
      ap X A (A * d) (A * b + 1) := by
  unfold ap
  apply Finset.card_bij (fun n _ => A * n + 1)
  · intro n hn
    rcases mem_filter.mp hn with ⟨h, hp, hb⟩
    obtain ⟨hl, hu⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left hl ha) _, Nat.add_le_add_right
      (Nat.mul_le_mul_left _ hu) _⟩, hp, (hb.mul_left' A).add_right 1⟩
  · intro n _ m _ he
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel he)
  · intro p hp
    rcases mem_filter.mp hp with ⟨h, hprime, hb⟩
    obtain ⟨hl, hu⟩ := mem_Ioc.mp h
    have hc : p ≡ 1 [MOD A] :=
      (hb.of_dvd (dvd_mul_right A d)).trans Nat.ModEq.modulus_mul_add
    obtain ⟨n, hn⟩ := hc.symm.dvd'
    have he : A * n + 1 = p := by omega
    rw [← he] at hl hu hprime hb
    have hnb : n ≡ b [MOD d] := Nat.ModEq.mul_left_cancel' ha.ne'
      (Nat.ModEq.add_right_cancel Nat.ModEq.rfl hb)
    exact ⟨n, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.lt_of_mul_lt_mul_left (by omega : A * X < A * n),
      Nat.le_of_mul_le_mul_left (by omega : A * n ≤ A * (2 * X)) ha⟩, hprime, hnb⟩, he⟩

lemma ap_zero {X A d b : ℕ} (ha : 0 < A) (hd : d ∈ Icc 1 X)
    (h : ¬ (A * b + 1).Coprime (A * d)) : ap X A (A * d) (A * b + 1) = 0 := by
  obtain ⟨h1, h2⟩ := mem_Icc.mp hd
  apply Finset.card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hI, hpr, hr⟩ := mem_filter.mp hp
  have hlt := (mem_Ioc.mp hI).1
  apply h
  rw [Nat.coprime_iff_gcd_eq_one, ← hr.gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
  exact hpr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos ha h1) (by
      have := Nat.mul_le_mul_left A h2
      omega))

noncomputable def weight (D : ℕ) (c : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, ∑ b ∈ range d, if n ≡ b [MOD d] then c d b else 0

noncomputable def hit (A n : ℕ) : ℝ := if (A * n + 1).Prime then 1 else 0

lemma reindex_weight (X A D : ℕ) (ha : 0 < A) (c : ℕ → ℕ → ℝ) :
    (∑ n ∈ Ioc X (2 * X), weight D c n * hit A n) =
      ∑ d ∈ Icc 1 D, ∑ b ∈ range d, c d b * ap X A (A * d) (A * b + 1) := by
  unfold weight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← ap_reindex X A d b ha, mul_comm (c d b), ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hp : (A * n + 1).Prime <;> simp [hit, hp]

def levels := Finset.Icc 1 105

lemma levels_card : levels.card = 105 := by decide

def good (R n : ℕ) : Prop :=
  (∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
  ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 105 ∧
    (36 ^ i * n + 1).Prime ∧ (36 ^ j * n + 1).Prime

noncomputable def hits (n : ℕ) : ℝ := ∑ i ∈ levels, hit (36 ^ i) n

lemma hits_eq (n : ℕ) : hits n =
    ((levels.filter fun i => (36 ^ i * n + 1).Prime).card : ℝ) := by
  simp [hits, hit]

lemma many_hits (n R : ℕ) (hr : ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r)
    (h : 1 < hits n) : good R n := by
  rw [hits_eq] at h
  have hh : 1 < (levels.filter fun i => (36 ^ i * n + 1).Prime).card := by
    exact_mod_cast h
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hh
  simp only [Finset.mem_filter, levels, Finset.mem_Icc] at hi hj
  refine ⟨hr, ?_⟩
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact ⟨i, j, hi.1.1, h', hj.1.2, hi.2, hj.2⟩
  · exact ⟨j, i, hj.1.1, h', hi.1.2, hj.2, hi.2⟩

/- 允许下界权重取负值。第二矩只需控制其正部。 -/
lemma extract (X R : ℕ) (hx : 0 < X) (w : ℕ → ℝ)
    (hr : ∀ n ∈ Ioc X (2 * X), 0 < w n → ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r)
    (hm : (∑ n ∈ Ioc X (2 * X), max (w n) 0) + X ≤
      ∑ n ∈ Ioc X (2 * X), w n * hits n)
    (hv : (36 : ℝ) ^ 105 * 2 * 105 ^ 2 * (∑ n ∈ Ioc X (2 * X), max (w n) 0 ^ 2) <
      (R : ℝ) * X) :
    ∃ T : Finset ℕ, 36 ^ 105 * (2 * X) < T.card * R ∧
      ∀ n ∈ T, X < n ∧ n ≤ 2 * X ∧ good R n := by
  classical
  let U := Ioc X (2 * X)
  let T := U.filter (good R)
  let v := fun n => max (w n) 0
  have hgap : (X : ℝ) ≤ ∑ n ∈ T, 105 * v n := by
    rw [show T = U.filter (good R) from rfl, sum_filter]
    rw [← le_sub_iff_add_le', ← sum_sub_distrib] at hm
    refine hm.trans (sum_le_sum fun n hn => ?_)
    have h0 : 0 ≤ hits n := by rw [hits_eq]; positivity
    have hlevels : hits n ≤ 105 := by
      rw [hits_eq]
      exact_mod_cast (card_filter_le _ _).trans_eq levels_card
    have hv0 : 0 ≤ v n := le_max_right _ _
    change w n * hits n - v n ≤ _
    split
    · exact (sub_le_self _ hv0).trans
        ((mul_le_mul (le_max_left _ _) hlevels h0 hv0).trans_eq (mul_comm _ _))
    · rename_i hbad
      by_cases hw : 0 < w n
      · have h1 := le_of_not_gt fun hg => hbad (many_hits n R (hr n hn hw) hg)
        exact sub_nonpos.mpr ((mul_le_of_le_one_right hw.le h1).trans (le_max_left _ _))
      · exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hw) h0).trans hv0)
  have hsq : (X : ℝ) ^ 2 ≤ (T.card : ℝ) * (105 ^ 2 * ∑ n ∈ U, v n ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) hgap 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp_rw [mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (by norm_num)
  have hx' : 0 < (X : ℝ) := by exact_mod_cast hx
  have ht : 0 < (T.card : ℝ) := by
    by_contra! h
    exact (not_le.mpr (pow_pos hx' 2)) (hsq.trans (mul_nonpos_of_nonpos_of_nonneg h
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))))
  have hreal : (36 : ℝ) ^ 105 * (2 * X) < T.card * (R : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hx'.le
    calc
      _ = 36 ^ 105 * 2 * (X : ℝ) ^ 2 := by ring
      _ ≤ 36 ^ 105 * 2 * (T.card * (105 ^ 2 * ∑ n ∈ U, v n ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = T.card * (36 ^ 105 * 2 * 105 ^ 2 * ∑ n ∈ U, v n ^ 2) := by ring
      _ < T.card * ((R : ℝ) * X) := mul_lt_mul_of_pos_left hv ht
      _ = _ := by ring
  refine ⟨T, by exact_mod_cast hreal, fun n hn => ?_⟩
  obtain ⟨h, hg⟩ := mem_filter.mp hn
  exact ⟨(mem_Ioc.mp h).1, (mem_Ioc.mp h).2, hg⟩

noncomputable def row (c : ℕ → ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ b ∈ range d, |c d b|

noncomputable def expected (A d b : ℕ) (Y : ℝ) : ℝ :=
  if (A * b + 1).Coprime (A * d) then Y / (A * d).totient else 0

noncomputable def model (D A : ℕ) (c : ℕ → ℕ → ℝ) (Y : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 D, ∑ b ∈ range d, c d b * expected A d b Y

noncomputable def cap (X A d : ℕ) : ℝ :=
  1 + (X : ℝ) / d + (A : ℝ) * X / (A * d).totient

lemma transfer_row {X A D d : ℕ} (ha : 0 < A) (hd : d ∈ Icc 1 D) (hdx : D ≤ X)
    (c : ℕ → ℕ → ℝ) {Y E : ℝ} (he : 0 ≤ E)
    (herr : ∀ a : ℕ, a.Coprime (A * d) →
      |(ap X A (A * d) a : ℝ) - Y / (A * d).totient| ≤ E) :
    (∑ b ∈ range d, c d b * expected A d b Y) -
      (∑ b ∈ range d, c d b * ap X A (A * d) (A * b + 1)) ≤ row c d * E := by
  unfold row
  rw [← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_sub_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold expected
  split
  · exact herr _ (by assumption)
  · rename_i h
    have hd' := mem_Icc.mp hd
    rw [ap_zero ha (mem_Icc.mpr ⟨hd'.1, hd'.2.trans hdx⟩) h]
    simpa using he

lemma transfer {X A D : ℕ} (ha : 0 < A) (hdx : D ≤ X)
    (c : ℕ → ℕ → ℝ) (E : ℕ → ℝ) (Y M : ℝ) (hM : 0 < M)
    (he : ∀ d ∈ Icc 1 D, 0 ≤ E d ∧ E d ≤ cap X A d)
    (herr : ∀ d ∈ Icc 1 D, ∀ a : ℕ, a.Coprime (A * d) →
      |(ap X A (A * d) a : ℝ) - Y / (A * d).totient| ≤ E d)
    (hs : M * (∑ d ∈ Icc 1 D, E d) ≤ X / (210 : ℝ))
    (hr : (∑ d ∈ Icc 1 D, row c d ^ 2 * cap X A d) ≤ M * X / 210) :
    model D A c Y - (∑ n ∈ Ioc X (2 * X), weight D c n * hit A n) ≤ (X : ℝ) / 105 := by
  rw [reindex_weight X A D ha, model, ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun d hd =>
    transfer_row ha hd hdx c (he d hd).1 (herr d hd)) ?_
  apply le_of_mul_le_mul_left _ hM
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (row c d ^ 2 * cap X A d + M * (M * E d)) := by
      refine sum_le_sum fun d hd => ?_
      have h := mul_le_mul_of_nonneg_left (he d hd).2 (sq_nonneg (row c d))
      have hh := mul_nonneg (sq_nonneg (row c d - M)) (he d hd).1
      nlinarith only [h, hh, mul_nonneg (sq_nonneg M) (he d hd).1,
        mul_nonneg (sq_nonneg (row c d)) (he d hd).1]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [hr, mul_le_mul_of_nonneg_left hs hM.le]

/- 以下两个命题互相独立。前者只涉及单个剩余类的素数分布，后者的主项
   只依赖模数、剩余类和欧拉函数，无需计算任何线性式是否为素数。 -/
noncomputable def level (X : ℕ) : ℕ := ⌊(X : ℝ) ^ ((4999 : ℝ) / 10000)⌋₊

def density (X A : ℕ) (Y : ℝ) : Prop :=
  (99999 : ℝ) / 100000 * (A * (X : ℝ) / Real.log X) ≤ Y ∧ Y ≤ (A : ℝ) * X

def Distribution : Prop :=
  ∀ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ i ∈ levels,
    let A := 36 ^ i
    ∃ (Y : ℝ) (E : ℕ → ℝ), density X A Y ∧
      (∀ d ∈ Icc 1 (level X), 0 ≤ E d ∧ E d ≤ cap X A d) ∧
      (∀ d ∈ Icc 1 (level X), ∀ a : ℕ, a.Coprime (A * d) →
        |(ap X A (A * d) a : ℝ) - Y / (A * d).totient| ≤ E d) ∧
      Real.log X ^ K * (∑ d ∈ Icc 1 (level X), E d) ≤ X / (210 : ℝ)

def LocalWeights : Prop :=
  ∃ K : ℕ, ∃ᶠ X : ℕ in atTop,
    ∃ (R : ℕ) (c : ℕ → ℕ → ℝ),
      let w := weight (level X) c
      (∀ n ∈ Ioc X (2 * X), 0 < w n → ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
      ((36 : ℝ) ^ 105 * 2 * 105 ^ 2 * (∑ n ∈ Ioc X (2 * X), max (w n) 0 ^ 2) <
          (R : ℝ) * X) ∧
      (∀ i ∈ levels, (∑ d ∈ Icc 1 (level X), row c d ^ 2 * cap X (36 ^ i) d) ≤
          Real.log X ^ K * X / 210) ∧
      (∀ Y : ℕ → ℝ, (∀ i ∈ levels, density X (36 ^ i) (Y i)) →
        (∑ n ∈ Ioc X (2 * X), max (w n) 0) + 2 * X ≤
          ∑ i ∈ levels, model (level X) (36 ^ i) c (Y i))

theorem of_distribution_and_weights (hd : Distribution) (hl : LocalWeights) :
    SieveBound := by
  intro B
  obtain ⟨K, hK⟩ := hl
  obtain ⟨X, ⟨R, c, hr, hv, hrow, hmain⟩, hbig, hdist⟩ :=
    (hK.and_eventually ((eventually_gt_atTop (B + 1)).and (hd K))).exists
  have hx : 1 < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hD : level X ≤ X := by
    apply Nat.floor_le_of_le
    exact Real.rpow_le_self_of_one_le hx.le (by norm_num)
  have hM := pow_pos (Real.log_pos hx) K
  dsimp only at hdist
  choose! Y E hY he herr hs using hdist
  have hb := sum_le_sum (s := levels) (fun i hi =>
    transfer (A := 36 ^ i) (by positivity) hD c (E i) (Y i) _ hM
      (he i hi) (herr i hi) (hs i hi) (hrow i hi))
  rw [sum_sub_distrib, sum_const, levels_card, nsmul_eq_mul, sum_comm (s := levels)
    (t := Ioc X (2 * X))] at hb
  simp_rw [← mul_sum] at hb
  have hm : (∑ n ∈ Ioc X (2 * X), max (weight (level X) c n) 0) + X ≤
      ∑ n ∈ Ioc X (2 * X), weight (level X) c n * hits n := by
    unfold hits
    push_cast at hb
    linarith only [hb, hmain Y hY]
  obtain ⟨T, hsize, hT⟩ := extract X R (by omega) _ hr hm hv
  exact ⟨X, R, T, by omega, hsize, hT⟩


/- 从普通的 Bombieri–Vinogradov 估计转到各斜率的剩余类。
   将端点取作 N+1，使区间与 A*n+1 的像完全一致。 -/
def cutSet (N q a : ℕ) :=
  (range (N + 2)).filter fun p => p.Prime ∧ p ≡ a [MOD q]

lemma cut_diff (X A q a : ℕ) : (ap X A q a : ℝ) =
    ((cutSet (A * (2 * X)) q a).card : ℝ) - (cutSet (A * X) q a).card := by
  have h : A * X ≤ A * (2 * X) := Nat.mul_le_mul_left A (by omega)
  have hsub : cutSet (A * X) q a ⊆ cutSet (A * (2 * X)) q a := by
    intro p hp
    simp only [cutSet, mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have he : (Ioc (A * X + 1) (A * (2 * X) + 1)).filter
      (fun p => p.Prime ∧ p ≡ a [MOD q]) =
      cutSet (A * (2 * X)) q a \ cutSet (A * X) q a := by
    ext p
    simp only [mem_filter, mem_Ioc, cutSet]
    grind
  rw [ap, he, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]

lemma ap_cap {X A d : ℕ} (ha : 0 < A) (hd : 0 < d) (a : ℕ) :
    (ap X A (A * d) a : ℝ) ≤ 1 + (X : ℝ) / d := by
  let q := A * d
  let u := A * X + 1
  have hm : ap X A q a ≤ (range (X / d + 1)).card := by
    unfold ap
    apply Finset.card_le_card_of_injOn (fun p => (p - u) / q)
    · intro p hp
      have hpu := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hdiff : p - u ≤ A * X := by
        dsimp [u]
        rw [show A * (2 * X) = A * X + A * X by ring] at hpu
        omega
      apply mem_range.mpr
      exact Nat.lt_succ_of_le ((Nat.div_le_div_right hdiff).trans_eq
        (Nat.mul_div_mul_left X d ha))
    · intro p hp t ht he
      obtain ⟨hI, _, hp'⟩ := mem_filter.mp hp
      obtain ⟨hJ, _, ht'⟩ := mem_filter.mp ht
      have hu : u ≤ p := (mem_Ioc.mp hI).1.le
      have hv : u ≤ t := (mem_Ioc.mp hJ).1.le
      have hm : (p-u) % q = (t-u) % q := (hp'.trans ht'.symm).sub_right hu hv
      dsimp only at he
      have eq : p-u = t-u := by
        calc
          _ = (p-u) % q + q * ((p-u) / q) := (Nat.mod_add_div _ _).symm
          _ = (t-u) % q + q * ((t-u) / q) := by rw [hm, he]
          _ = _ := Nat.mod_add_div _ _
      omega
  rw [card_range] at hm
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdiv : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := by
    apply (le_div_iff₀ hd').2
    exact_mod_cast Nat.div_mul_le_self X d
  rw [add_comm]
  calc
    _ ≤ ((X / d + 1 : ℕ) : ℝ) := by exact_mod_cast hm
    _ ≤ _ := by push_cast; gcongr

noncomputable def wide (N : ℕ) := ⌊(N : ℝ) ^ ((49995 : ℝ) / 100000)⌋₊

/-- 以 π(N+1) 为中心的估计，只用一个固定的分布水平。 -/
def BV : Prop :=
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ E : ℕ → ℝ,
    (∀ q : ℕ, 0 ≤ E q) ∧
    (∀ q ∈ Icc 1 (wide N), ∀ a : ℕ, a.Coprime q →
      |((cutSet N q a).card : ℝ) - (primeCounting (N+1) : ℝ) / q.totient| ≤ E q) ∧
    Real.log N ^ k * (∑ q ∈ Icc 1 (wide N), E q) ≤ N

def PrimeDensity : Prop :=
  ∀ᶠ N : ℕ in atTop,
    (999999 : ℝ) / 1000000 * (N / Real.log N) ≤
      (primeCounting (2*N+1) : ℝ) - primeCounting (N+1)

lemma level_dilation (A : ℕ) (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, A * level X ≤ wide (A * X) := by
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 20000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (A : ℝ))] with X h
  unfold wide
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (X : ℝ) ^ ((1 : ℝ) / 20000) * (X : ℝ) ^ ((4999 : ℝ) / 10000) :=
      mul_le_mul h (Nat.floor_le (by positivity)) (by positivity) (by positivity)
    _ = (X : ℝ) ^ ((49995 : ℝ) / 100000) := by
      rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (Nat.le_mul_of_pos_left X ha)) (by norm_num)

lemma dilate_sum {D N A : ℕ} (ha : 0 < A) (hb : A * D ≤ N)
    (E : ℕ → ℝ) (h : ∀ q, 0 ≤ E q) :
    (∑ d ∈ Icc 1 D, E (A * d)) ≤ ∑ q ∈ Icc 1 N, E q := by
  have hi : Set.InjOn (fun d => A * d) (↑(Icc 1 D) : Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ha he
  rw [← Finset.sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => h q)
  intro q hq
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
  exact mem_Icc.mpr ⟨mul_pos ha (mem_Icc.mp hd).1,
    (Nat.mul_le_mul_left A (mem_Icc.mp hd).2).trans hb⟩

lemma one_cut (hb : BV) (K A : ℕ) (ha : 0 < A) (S : ℕ) (hs : 0 < S) (hsa : S ≤ A) :
    ∀ᶠ X : ℕ in atTop, ∃ E : ℕ → ℝ, (∀ q, 0 ≤ E q) ∧
      (∀ q ∈ Icc 1 (A * level X), ∀ a : ℕ, a.Coprime q →
        |((cutSet (A * X) q a).card : ℝ) -
          (primeCounting (A * X + 1) : ℝ) / q.totient| ≤ E q) ∧
      Real.log X ^ K * (∑ d ∈ Icc 1 (level X), E (S * d)) ≤ X / (840 : ℝ) := by
  have ht : Tendsto (fun x : ℕ => A * x) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun x => Nat.le_mul_of_pos_left x ha) tendsto_id
  have ht' : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (hb (K+1)), level_dilation A ha, eventually_gt_atTop 1,
    ht'.eventually (eventually_ge_atTop (840 * A : ℝ))] with X hp hlev hx hl
  obtain ⟨E, he, he1, he2⟩ := hp
  refine ⟨E, he, fun q hq => he1 q (Icc_subset_Icc le_rfl hlev hq), ?_⟩
  have hx' : 1 < (X : ℝ) := by exact_mod_cast hx
  have lx := Real.log_pos hx'
  have lz : Real.log X ≤ Real.log ((A * X : ℕ) : ℝ) := Real.log_le_log (by positivity)
    (by exact_mod_cast Nat.le_mul_of_pos_left X ha)
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 840 * A)
  calc
    _ ≤ Real.log ((A * X : ℕ) : ℝ) *
        (Real.log ((A * X : ℕ) : ℝ) ^ K * ∑ q ∈ Icc 1 (wide (A * X)), E q) := by
      have hsum := dilate_sum hs ((Nat.mul_le_mul_right (level X) hsa).trans hlev) E he
      have ep : 0 ≤ ∑ d ∈ Icc 1 (level X), E (S * d) := sum_nonneg fun d _ => he _
      have lp : 0 < Real.log ((A * X : ℕ) : ℝ) := lx.trans_le lz
      exact mul_le_mul (hl.trans lz) (mul_le_mul (pow_le_pow_left₀ lx.le lz K)
        hsum ep (by positivity)) (by positivity) lp.le
    _ = Real.log ((A * X : ℕ) : ℝ) ^ (K+1) * ∑ q ∈ Icc 1 (wide (A * X)), E q :=
      by ring
    _ ≤ _ := he2.trans (by push_cast; exact le_of_eq (by ring))

lemma count_bound (N : ℕ) :
    (primeCounting (2*N+1) : ℝ) - primeCounting (N+1) ≤ N := by
  have h : primesLE (N+1) ⊆ primesLE (2*N+1) := by
    intro p hp
    rw [mem_primesLE] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hc : (primesLE (2*N+1) \ primesLE (N+1)).card ≤ (Ioc (N+1) (2*N+1)).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hhi, hprime⟩ := Nat.mem_primesLE.mp hp₁
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun hle => hp₂ (Nat.mem_primesLE.mpr ⟨hle, hprime⟩), hhi⟩
  rw [card_sdiff_of_subset h, Nat.card_Ioc, primesLE_card_eq_primeCounting,
    primesLE_card_eq_primeCounting] at hc
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : primeCounting (2*N+1) ≤ N + primeCounting (N+1))

lemma density_dilation (hp : PrimeDensity) (A : ℕ) (ha : 0 < A) :
    ∀ᶠ X : ℕ in atTop, density X A
      ((primeCounting (2*A*X+1) : ℝ) - primeCounting (A*X+1)) := by
  have ht : Tendsto (fun x : ℕ => A * x) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun x => Nat.le_mul_of_pos_left x ha) tendsto_id
  have ht' : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hp, eventually_gt_atTop 1,
    ht'.eventually (eventually_ge_atTop (1000000 * Real.log A))] with X hp' hx hl
  rw [mul_assoc]
  constructor
  · refine le_trans ?_ hp'
    have hx' : 1 < (X : ℝ) := by exact_mod_cast hx
    have lx := Real.log_pos hx'
    have lz : 0 < Real.log ((A * X : ℕ) : ℝ) :=
      lx.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left X ha))
    rw [Nat.cast_mul] at lz ⊢
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ lx lz,
      Real.log_mul (by positivity) (by positivity)]
    have hid : (99999 : ℝ) / 100000 * (Real.log A + Real.log X) ≤
        999999 / 1000000 * Real.log X := by linarith only [lx, hl]
    convert mul_le_mul_of_nonneg_left hid (by positivity : (0 : ℝ) ≤ A * (X : ℝ)) using 1 <;> ring
  · simpa only [Nat.cast_mul] using count_bound (A*X)

theorem distribution (hb : BV) (hp : PrimeDensity) : Distribution := by
  intro K
  apply (eventually_all_finset levels).mpr
  intro i _
  let A := 36 ^ i
  have ha : 0 < A := by unfold A; positivity
  have ha2 : A ≤ 2 * A := by omega
  filter_upwards [one_cut hb K A ha A ha le_rfl, one_cut hb K (2*A) (by omega) A ha ha2,
    density_dilation hp A ha, eventually_gt_atTop 1] with X h1 h2 hY hx
  obtain ⟨E, he, he1, he2⟩ := h1
  obtain ⟨F, hf, hf1, hf2⟩ := h2
  let Y := (primeCounting (2*A*X+1) : ℝ) - primeCounting (A*X+1)
  have hx' : 1 < (X : ℝ) := by exact_mod_cast hx
  have lx := Real.log_pos hx'
  have hy : 0 ≤ Y := le_trans (by positivity) hY.1
  let G := fun d => min (F (A*d) + E (A*d)) (cap X A d)
  refine ⟨Y, G, hY, ?_, ?_, ?_⟩
  · intro d _
    exact ⟨le_min (add_nonneg (hf _) (he _)) (by unfold cap; positivity), min_le_right _ _⟩
  · intro d hd a hac
    have hd' := mem_Icc.mp hd
    have hq : A*d ∈ Icc 1 (A * level X) :=
      mem_Icc.mpr ⟨mul_pos ha hd'.1, Nat.mul_le_mul_left A hd'.2⟩
    have hq2 := Icc_subset_Icc le_rfl (Nat.mul_le_mul_right (level X) ha2) hq
    apply le_min
    · change |(ap X A (A*d) a : ℝ) - Y / (A*d).totient| ≤ _
      rw [cut_diff, show A * (2 * X) = 2 * A * X by ring]
      unfold Y
      rw [sub_div, sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add (hf1 _ hq2 a hac) (he1 _ hq a hac))
    · change |(ap X A (A*d) a : ℝ) - Y / (A*d).totient| ≤ cap X A d
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
      exact add_le_add (ap_cap ha hd'.1 a) (div_le_div_of_nonneg_right hY.2 (by positivity))
  · have hG : (∑ d ∈ Icc 1 (level X), G d) ≤
        (∑ d ∈ Icc 1 (level X), F (A*d)) + ∑ d ∈ Icc 1 (level X), E (A*d) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun _ _ => min_le_left _ _
    refine (mul_le_mul_of_nonneg_left hG (pow_nonneg lx.le K)).trans ?_
    rw [mul_add]
    linarith only [he2, hf2, hx']

end UniqueTotient

open UniqueTotient

theorem UniquenessProof.case8 : OMA.R_Erdos456_erdos_456_parts_iii_R3.H4 := by
  intro hb hp hw
  exact of_distribution_and_weights (distribution hb hp) hw
end

private theorem unique_both : type_of% @Erdos456.erdos_456.parts.iii :=
  OMA.R_Erdos456_erdos_456_parts_iii_R3.main UniquenessProof.case2 UniquenessProof.case3
    (OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.main UniquenessProof.case4
      UniquenessProof.case5 UniquenessProof.case6 UniquenessProof.case7) UniquenessProof.case8

private theorem smaller_totient_witnesses
    (h : type_of% @Erdos456.erdos_456.parts.iii) : OMA.R_Erdos456_erdos_456_parts_iii_R1.H2 := by
  intro N
  obtain ⟨q, hq, hlarge⟩ := h.exists_gt (max N 2)
  have hprime := hq.1
  have hq3 : 3 ≤ q := (le_max_right N 2).trans_lt hlarge
  refine ⟨q, (le_max_left N 2).trans hlarge.le, hprime, hq3, ?_⟩
  intro r hr hdr
  let n := (q - 1) / r
  have hn : n ∣ q - 1 := Nat.div_dvd_of_dvd hdr
  have hlt : n < q - 1 := Nat.div_lt_self (by omega) hr.one_lt
  let S := {k : ℕ | 0 < k ∧ n ∣ Nat.totient k}
  have hqS : q ∈ S := ⟨hprime.pos, by simpa only [Nat.totient_prime hprime] using hn⟩
  have hmS : Erdos456.m n ∈ S := Nat.sInf_mem ⟨q, hqS⟩
  have hmle : Erdos456.m n ≤ q := Nat.sInf_le hqS
  have hmne : Erdos456.m n ≠ q := fun heq => hlt.ne ((hq.2 n).mp heq)
  exact ⟨Erdos456.m n, hmS.1, lt_of_le_of_ne hmle hmne, hmS.2⟩

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R1.H2 :=
  smaller_totient_witnesses unique_both
