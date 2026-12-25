-- Credit: @waleed91919

import OMAReductions.R_oeis_a121082_R1
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.SumTwoSquares

/-!
# A121082: Reduction via Jacobi's two-square theorem and Pell's equation

We prove:
1. Primitivity `gcd(gcd(a, b), c) = 1` is automatic from `a² + b² + 1 = c²`.
2. Parity forces `c = 2m + 1`, `a = 2x`, `b = 2y` with `x² + y² = m(m + 1)`.
3. `m(m + 1)` is never a square, and `m(m + 1) = 2t²` is equivalent to the Pell equation
   `(2m + 1)² - 8t² = 1`, whose solution count up to `M` satisfies `pellCount M ≤ k` whenever
   `2M + 1 < 3^k` (hence `pellCount (10^n) ≤ 3n + 1`).
4. Letting `q1Count n = #{(x, y) ∈ [1, n] × [0, n] : x² + y² = n}` (Gaussian integers of norm `n`
   in the canonical first quadrant `re > 0, im ≥ 0`), we have the exact identity
   `2 * tripleCount B = (∑ m ∈ Icc 1 ((B - 1) / 2), q1Count (m * (m + 1))) + pellCount ((B - 1) / 2)`.
5. Using unique factorization in `GaussianInt` (`GaussianInt`), we prove Jacobi's two-square theorem
   `(q1Count n : ℤ) = f n := ∑ d ∈ n.divisors, chi4 d` for all `n ≥ 1`, and multiplicativity
   `f (m * n) = f m * f n` for coprime `m, n`.
6. Therefore `oeis-a121082.R1.H2` reduces cleanly to the shifted-convolution asymptotic `H1`:
   `∑_{m=1}^M f(m) * f(m + 1) = (1/2) * M + o(M)`.
-/

namespace OMA.R_oeis_a121082_R1_H2_R1

open Finset GaussianInt
open scoped GaussianInt

/-- The non-principal Dirichlet character modulo 4 (as an integer-valued function on `ℕ`). -/
def chi4 (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

/-- The multiplicative function `f(n) = ∑_{d ∣ n} χ₄(d) = r₂(n) / 4`. -/
def f (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, chi4 d

/-- First-quadrant representations `n = x² + y²` with `1 ≤ x` and `0 ≤ y`. -/
def q1Finset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 0 n).filter fun p => p.1 ^ 2 + p.2 ^ 2 = n

def q1Count (n : ℕ) : ℕ := (q1Finset n).card

/-- Count of `m ∈ [1, M]` such that `m(m + 1) = 2t²` for some `t` (equivalently `(2m+1)² - 8t² = 1`). -/
noncomputable def pellCount (M : ℕ) : ℕ :=
  open scoped Classical in
  ((Icc 1 M).filter fun m => ∃ t : ℕ, 2 * t ^ 2 = m * (m + 1)).card

/-- The single remaining analytic core: `∑_{m=1}^M f(m) f(m+1) = M/2 + o(M)`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
    ((k : ℤ) + 1) * |2 * ∑ m ∈ Icc 1 M, f m * f (m + 1) - (M : ℤ)| < 2 * (M : ℤ)

/-! ### Part 1: Properties of `chi4` and `f` -/

lemma chi4_one : chi4 1 = 1 := by decide

lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have hab2 : (a * b) % 2 = ((a % 4) * (b % 4)) % 2 := by
    rw [Nat.mul_mod, show a % 2 = (a % 4) % 2 by omega, show b % 2 = (b % 4) % 2 by omega,
        ← Nat.mul_mod]
  have hab4 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have ha2 : a % 2 = (a % 4) % 2 := by omega
  have hb2 : b % 2 = (b % 4) % 2 := by omega
  have ha4 : a % 4 < 4 := Nat.mod_lt a (by omega)
  have hb4 : b % 4 < 4 := Nat.mod_lt b (by omega)
  rw [hab2, hab4, ha2, hb2]
  interval_cases h1 : a % 4 <;> interval_cases h2 : b % 4 <;> decide

lemma f_one : f 1 = 1 := by
  simp [f, chi4_one]

lemma coprime_gcd_mul_gcd_eq {m n d : ℕ} (h : m.Coprime n) (hd : d ∣ m * n) :
    Nat.gcd d m * Nat.gcd d n = d := by
  by_cases hm0 : m = 0
  · subst hm0; simp at h; subst h; simp
  have hd_dvd : d ∣ Nat.gcd d m * Nat.gcd d n := by
    obtain ⟨d', hd'⟩ := Nat.gcd_dvd_left d m
    obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right d m
    have hg_pos : 0 < Nat.gcd d m := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hm0)
    have hcop_dm : d'.Coprime m' := by
      rw [Nat.Coprime]
      have hgm := Nat.gcd_mul_left (Nat.gcd d m) d' m'
      rw [← hd', ← hm'] at hgm
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgm.symm)
    have h1 : d' ∣ m' * n := by
      have : Nat.gcd d m * d' ∣ Nat.gcd d m * (m' * n) := by
        rw [← hd', ← mul_assoc, ← hm']; exact hd
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp this
    have hd'_n : d' ∣ n := hcop_dm.dvd_of_dvd_mul_left h1
    have hd'_gn : d' ∣ Nat.gcd d n :=
      Nat.dvd_gcd (hd' ▸ dvd_mul_left d' _) hd'_n
    calc d = Nat.gcd d m * d' := hd'
      _ ∣ Nat.gcd d m * Nat.gcd d n := Nat.mul_dvd_mul_left _ hd'_gn
  have hprod_dvd : Nat.gcd d m * Nat.gcd d n ∣ d :=
    (h.coprime_dvd_left (Nat.gcd_dvd_right d m) |>.coprime_dvd_right (Nat.gcd_dvd_right d n)).mul_dvd_of_dvd_of_dvd
      (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
  exact Nat.dvd_antisymm hprod_dvd hd_dvd

lemma f_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : f (m * n) = f m * f n := by
  unfold f
  rw [sum_mul_sum]
  by_cases hm0 : m = 0
  · subst hm0; simp at h; subst h; simp
  by_cases hn0 : n = 0
  · subst hn0; simp at h; subst h; simp
  rw [← sum_product']
  refine (sum_bij' (fun d _ => (Nat.gcd d m, Nat.gcd d n)) (fun p _ => p.1 * p.2)
    ?_ ?_ ?_ ?_ ?_)
  · intro d hd
    rw [mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right d m, hm0⟩, ⟨Nat.gcd_dvd_right d n, hn0⟩⟩
  · intro p hp
    rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, Nat.mul_ne_zero hm0 hn0⟩
  · intro d hd
    exact coprime_gcd_mul_gcd_eq h (Nat.mem_divisors.mp hd).1
  · intro p hp
    rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    have h1 : p.1.Coprime n := h.coprime_dvd_left hp.1.1
    have h2 : p.2.Coprime m := h.symm.coprime_dvd_left hp.2.1
    have hgm : Nat.gcd (p.1 * p.2) m = p.1 := by
      rw [Nat.Coprime.gcd_mul_right_cancel p.1 h2, Nat.gcd_eq_left hp.1.1]
    have hgn : Nat.gcd (p.1 * p.2) n = p.2 := by
      rw [mul_comm p.1 p.2, Nat.Coprime.gcd_mul_right_cancel p.2 h1, Nat.gcd_eq_left hp.2.1]
    exact Prod.ext hgm hgn
  · intro d hd
    rw [← chi4_mul, coprime_gcd_mul_gcd_eq h (Nat.mem_divisors.mp hd).1]

lemma f_two_pow (e : ℕ) : f (2 ^ e) = 1 := by
  unfold f
  rw [Nat.divisors_prime_pow Nat.prime_two, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ j : ℕ, chi4 (2 ^ j) = if j = 0 then 1 else 0 := by
    intro j; cases j with
    | zero => simp [chi4]
    | succ k => unfold chi4; simp [pow_succ]
  simp [hterm]

lemma chi4_pow_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) (j : ℕ) : chi4 (p ^ j) = 1 := by
  induction j with
  | zero => simp [chi4]
  | succ k ih =>
    rw [pow_succ, chi4_mul, ih]
    unfold chi4
    have : p % 2 = 1 := by omega
    simp [this, hp]

lemma f_prime_pow_one {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) (e : ℕ) :
    f (p ^ e) = (e : ℤ) + 1 := by
  unfold f
  rw [Nat.divisors_prime_pow hp, sum_map]
  simp [chi4_pow_of_mod_four_eq_one hm]

lemma chi4_pow_of_mod_four_eq_three {p : ℕ} (hp : p % 4 = 3) (j : ℕ) :
    chi4 (p ^ j) = (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp [chi4]
  | succ k ih =>
    rw [pow_succ, chi4_mul, ih, pow_succ]
    congr 1
    unfold chi4
    have : p % 2 = 1 := by omega
    simp [this, hp]

lemma f_prime_pow_three {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3) (e : ℕ) :
    f (p ^ e) = if Even e then 1 else 0 := by
  unfold f
  rw [Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk, chi4_pow_of_mod_four_eq_three hm]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    by_cases hk : Even k
    · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have hneg : (-1 : ℤ) ^ (k + 1) = -1 := by
        obtain ⟨t, rfl⟩ := hk
        rw [show t + t + 1 = 2 * t + 1 by omega, pow_add, pow_mul]; norm_num
      simp [hk, hodd, hneg]
    · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have hpos : (-1 : ℤ) ^ (k + 1) = 1 := by
        obtain ⟨t, ht⟩ := hev
        rw [ht, show t + t = 2 * t by omega, pow_mul]; norm_num
      simp [hk, hev, hpos]

/-! ### Part 2: Canonical first-quadrant Gaussian integers and Jacobi's theorem -/

def IsQ1 (z : GaussianInt) : Prop := 0 < z.re ∧ 0 ≤ z.im

lemma isQ1_ne_zero {z : GaussianInt} (h : IsQ1 z) : z ≠ 0 := by
  intro hz; rw [hz] at h; exact lt_irrefl 0 h.1

lemma isUnit_iff_norm_eq_one (u : GaussianInt) : IsUnit u ↔ u.norm = 1 := by
  constructor
  · intro hu
    have hd : u.norm ∣ 1 := by
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      exact ⟨v.norm, by rw [← Zsqrtd.norm_mul, hv]; simp⟩
    exact Int.eq_one_of_dvd_one (GaussianInt.norm_nonneg u) hd
  · intro hn
    have hmul : u * star u = 1 := by
      ext <;> simp [Zsqrtd.norm_def] at hn ⊢ <;> linarith
    exact IsUnit.of_mul_eq_one (star u) hmul

lemma unit_eq_four {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have hn : u.norm = 1 := (isUnit_iff_norm_eq_one u).mp hu
  have h1 : u.re * u.re + u.im * u.im = 1 := by
    simpa [Zsqrtd.norm_def] using hn
  have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
    have : u.re * u.re ≤ 1 := by nlinarith
    have : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
    have : u.im * u.im ≤ 1 := by nlinarith
    have : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi
  all_goals (try nlinarith)
  · exact Or.inr (Or.inl (by ext <;> simp [hr, hi]))
  · exact Or.inr (Or.inr (Or.inr (by ext <;> simp [hr, hi])))
  · exact Or.inr (Or.inr (Or.inl (by ext <;> simp [hr, hi])))
  · exact Or.inl (by ext <;> simp [hr, hi])

lemma norm_natAbs_eq_of_associated {x y : GaussianInt} (h : Associated x y) :
    x.norm.natAbs = y.norm.natAbs := by
  obtain ⟨u, hu⟩ := h
  rw [← hu, Zsqrtd.norm_mul, (isUnit_iff_norm_eq_one u.val).mp u.isUnit, mul_one]

lemma norm_eq_of_natAbs_eq (z : GaussianInt) {n : ℕ} (h : z.norm.natAbs = n) : z.norm = (n : ℤ) := by
  have hnn := GaussianInt.norm_nonneg z
  omega

lemma norm_natCast (n : ℕ) : (n : GaussianInt).norm = (n : ℤ) * (n : ℤ) := by
  simp [Zsqrtd.norm_def]

lemma norm_dvd_of_dvd {a b : GaussianInt} (h : a ∣ b) : a.norm.natAbs ∣ b.norm.natAbs := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  exact dvd_mul_right _ _

lemma star_dvd_star' {a b : GaussianInt} (h : a ∣ b) : star a ∣ star b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨star c, by rw [star_mul, mul_comm]⟩

lemma exists_unique_q1_associate {z : GaussianInt} (hz : z ≠ 0) :
    ∃! w : GaussianInt, Associated z w ∧ IsQ1 w := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra h; push Not at h; apply hz; ext <;> simp [h.1, h.2]
  have huniq : ∀ w₁ w₂ : GaussianInt, Associated z w₁ → IsQ1 w₁ → Associated z w₂ → IsQ1 w₂ → w₁ = w₂ := by
    intro w₁ w₂ ha1 h1 ha2 h2
    obtain ⟨u, hu⟩ := ha1.symm.trans ha2
    rcases unit_eq_four u.isUnit with heq | heq | heq | heq
    · rw [← hu, heq, mul_one]
    · exfalso; have : w₂.re = -w₁.re := by rw [← hu, heq]; simp
      linarith [h1.1, h2.1]
    · exfalso; have : w₂.re = -w₁.im := by rw [← hu, heq]; simp
      linarith [h1.2, h2.1]
    · exfalso; have : w₂.im = -w₁.re := by rw [← hu, heq]; simp
      linarith [h1.1, h2.2]
  have huI : IsUnit (⟨0, 1⟩ : GaussianInt) := (isUnit_iff_norm_eq_one _).mpr (by decide)
  have huNI : IsUnit (⟨0, -1⟩ : GaussianInt) := (isUnit_iff_norm_eq_one _).mpr (by decide)
  have huN1 : IsUnit (-1 : GaussianInt) := (isUnit_iff_norm_eq_one _).mpr (by decide)
  have hex : ∃ w : GaussianInt, Associated z w ∧ IsQ1 w := by
    by_cases hr : 0 < z.re
    · by_cases hi : 0 ≤ z.im
      · exact ⟨z, Associated.refl z, hr, hi⟩
      · refine ⟨z * ⟨0, 1⟩, ⟨huI.unit, by simp⟩, ?_⟩
        constructor <;> (simp; try omega)
    · by_cases hr0 : z.re < 0
      · by_cases hi : 0 < z.im
        · refine ⟨z * ⟨0, -1⟩, ⟨huNI.unit, by simp⟩, ?_⟩
          constructor <;> (simp; try omega)
        · refine ⟨z * (-1), ⟨huN1.unit, by simp⟩, ?_⟩
          constructor <;> (simp; try omega)
      · have hrz : z.re = 0 := by omega
        have hiz : z.im ≠ 0 := hne.resolve_left (by omega)
        by_cases hi : 0 < z.im
        · refine ⟨z * ⟨0, -1⟩, ⟨huNI.unit, by simp⟩, ?_⟩
          constructor <;> (simp [hrz]; try omega)
        · refine ⟨z * ⟨0, 1⟩, ⟨huI.unit, by simp⟩, ?_⟩
          constructor <;> (simp [hrz]; try omega)
  obtain ⟨w, hw1, hw2⟩ := hex
  exact ⟨w, ⟨hw1, hw2⟩, fun y hy => huniq y w hy.1 hy.2 hw1 hw2⟩

lemma mem_q1Finset_iff_isQ1 (n : ℕ) (hn : 1 ≤ n) (z : GaussianInt) :
    (IsQ1 z ∧ z.norm.natAbs = n) ↔ ∃ p ∈ q1Finset n, z = ⟨(p.1 : ℤ), (p.2 : ℤ)⟩ := by
  constructor
  · rintro ⟨⟨hre, him⟩, hnorm⟩
    have hzn : z.norm = (n : ℤ) := norm_eq_of_natAbs_eq z hnorm
    have hre1 : 1 ≤ z.re.toNat := by omega
    have hsum : z.re.toNat ^ 2 + z.im.toNat ^ 2 = n := by
      have hr : (z.re.toNat : ℤ) = z.re := Int.toNat_of_nonneg (by omega)
      have hi : (z.im.toNat : ℤ) = z.im := Int.toNat_of_nonneg him
      zify; rw [hr, hi]; rw [Zsqrtd.norm_def] at hzn; linarith
    refine ⟨(z.re.toNat, z.im.toNat), ?_, ?_⟩
    · simp only [q1Finset, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨hre1, by nlinarith⟩, ⟨Nat.zero_le _, by nlinarith⟩⟩, hsum⟩
    · ext
      · exact (Int.toNat_of_nonneg (by omega)).symm
      · exact (Int.toNat_of_nonneg him).symm
  · rintro ⟨⟨x, y⟩, hp, rfl⟩
    simp only [q1Finset, mem_filter, mem_product, mem_Icc] at hp
    refine ⟨⟨by simp; omega, by simp⟩, ?_⟩
    have hn' : (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt).norm = (n : ℤ) := by
      simp [Zsqrtd.norm_def]; zify at hp; nlinarith [hp.2]
    show (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt).norm.natAbs = n
    rw [hn']; exact Int.natAbs_natCast n

lemma q1Count_eq_card_q1 {n : ℕ} (hn : 1 ≤ n) (S : Finset GaussianInt)
    (hS : ∀ z : GaussianInt, z ∈ S ↔ IsQ1 z ∧ z.norm.natAbs = n) :
    q1Count n = S.card := by
  unfold q1Count
  refine card_nbij' (fun p => (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt))
    (fun z => (z.re.toNat, z.im.toNat)) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_coe.mpr ((hS _).mpr ((mem_q1Finset_iff_isQ1 n hn _).mpr ⟨p, mem_coe.mp hp, rfl⟩))
  · intro z hz
    obtain ⟨p, hp, heq⟩ := (mem_q1Finset_iff_isQ1 n hn z).mp ((hS z).mp (mem_coe.mp hz))
    exact mem_coe.mpr (by simpa [heq] using hp)
  · intro p _; ext <;> simp
  · intro z hz
    have hq := ((hS z).mp (mem_coe.mp hz)).1
    ext
    · exact Int.toNat_of_nonneg (le_of_lt hq.1)
    · exact Int.toNat_of_nonneg hq.2

lemma q1Count_eq_card_canon {n : ℕ} (hn : 1 ≤ n) (A : Finset GaussianInt)
    (hA_norm : ∀ a ∈ A, a.norm.natAbs = n)
    (hA_nonassoc : ∀ a ∈ A, ∀ b ∈ A, Associated a b → a = b)
    (hA_cover : ∀ z : GaussianInt, z.norm.natAbs = n → ∃ a ∈ A, Associated z a) :
    q1Count n = A.card := by
  classical
  have hne : ∀ a ∈ A, a ≠ 0 := by
    intro a ha h0; rw [h0] at ha; have := hA_norm 0 ha; simp at this; omega
  let canon : GaussianInt → GaussianInt := fun z =>
    if hz : z ≠ 0 then (exists_unique_q1_associate hz).choose else 0
  have hcanon : ∀ {z : GaussianInt} (hz : z ≠ 0), Associated z (canon z) ∧ IsQ1 (canon z) := by
    intro z hz; simp only [canon, dif_pos hz]
    exact (exists_unique_q1_associate hz).choose_spec.1
  have hcanon_uniq : ∀ {z w : GaussianInt} (hz : z ≠ 0), Associated z w → IsQ1 w → w = canon z := by
    intro z w hz ha hw; simp only [canon, dif_pos hz]
    exact (exists_unique_q1_associate hz).choose_spec.2 w ⟨ha, hw⟩
  let S : Finset GaussianInt := A.image canon
  have hScard : S.card = A.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact hA_nonassoc a ha b hb
      ((hcanon (hne a ha)).1.trans (hab ▸ (hcanon (hne b hb)).1.symm))
  rw [← hScard]
  refine q1Count_eq_card_q1 hn S fun z => ?_
  constructor
  · intro hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    have hc := hcanon (hne a ha)
    exact ⟨hc.2, (norm_natAbs_eq_of_associated hc.1).symm.trans (hA_norm a ha)⟩
  · intro ⟨hq, hzn⟩
    obtain ⟨a, ha, has⟩ := hA_cover z hzn
    exact mem_image.mpr ⟨a, ha, (hcanon_uniq (hne a ha) has.symm hq).symm⟩

lemma isCoprime_natCast_gi {m n : ℕ} (h : m.Coprime n) : IsCoprime (m : GaussianInt) (n : GaussianInt) := by
  have hbez := Nat.gcd_eq_gcd_ab m n
  rw [h.gcd_eq_one] at hbez
  refine ⟨(Nat.gcdA m n : GaussianInt), (Nat.gcdB m n : GaussianInt), ?_⟩
  have h1 : (Nat.gcdA m n * (m : ℤ) + Nat.gcdB m n * (n : ℤ)) = 1 := by
    rw [mul_comm (Nat.gcdA m n), mul_comm (Nat.gcdB m n)]; exact_mod_cast hbez.symm
  have h2 := congrArg (fun k : ℤ => (k : GaussianInt)) h1
  simpa using h2

lemma isCoprime_of_coprime_norm {w z : GaussianInt} (h : w.norm.natAbs.Coprime z.norm.natAbs) :
    IsCoprime w z := by
  have hbez := Nat.gcd_eq_gcd_ab w.norm.natAbs z.norm.natAbs
  rw [h.gcd_eq_one] at hbez
  refine ⟨(Nat.gcdA w.norm.natAbs z.norm.natAbs : GaussianInt) * star w,
          (Nat.gcdB w.norm.natAbs z.norm.natAbs : GaussianInt) * star z, ?_⟩
  have hw : star w * w = (w.norm.natAbs : GaussianInt) := by
    have := norm_eq_of_natAbs_eq w rfl
    ext <;> simp [Zsqrtd.norm_def] at this ⊢ <;> linarith
  have hz : star z * z = (z.norm.natAbs : GaussianInt) := by
    have := norm_eq_of_natAbs_eq z rfl
    ext <;> simp [Zsqrtd.norm_def] at this ⊢ <;> linarith
  calc (Nat.gcdA w.norm.natAbs z.norm.natAbs : GaussianInt) * star w * w +
        (Nat.gcdB w.norm.natAbs z.norm.natAbs : GaussianInt) * star z * z
      = (Nat.gcdA w.norm.natAbs z.norm.natAbs : GaussianInt) * (w.norm.natAbs : GaussianInt) +
        (Nat.gcdB w.norm.natAbs z.norm.natAbs : GaussianInt) * (z.norm.natAbs : GaussianInt) := by
          rw [mul_assoc, hw, mul_assoc, hz]
    _ = 1 := by
        have h1 : (Nat.gcdA w.norm.natAbs z.norm.natAbs * (w.norm.natAbs : ℤ) +
            Nat.gcdB w.norm.natAbs z.norm.natAbs * (z.norm.natAbs : ℤ)) = 1 := by
          rw [mul_comm (Nat.gcdA _ _), mul_comm (Nat.gcdB _ _)]; exact_mod_cast hbez.symm
        have h2 := congrArg (fun k : ℤ => (k : GaussianInt)) h1
        simpa using h2

lemma q1Count_one : q1Count 1 = 1 := by
  have := q1Count_eq_card_canon (n := 1) le_rfl {1}
    (by simp)
    (by simp)
    (fun z hz => ⟨1, mem_singleton_self 1,
      associated_one_iff_isUnit.mpr ((isUnit_iff_norm_eq_one z).mpr
        (norm_eq_of_natAbs_eq z hz))⟩)
  simpa using this

lemma q1Count_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : m.Coprime n) :
    q1Count (m * n) = q1Count m * q1Count n := by
  classical
  let Sm : Finset GaussianInt := (q1Finset m).image fun p => (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt)
  let Sn : Finset GaussianInt := (q1Finset n).image fun p => (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt)
  have hSm_iff : ∀ z, z ∈ Sm ↔ IsQ1 z ∧ z.norm.natAbs = m := by
    intro z; simp only [Sm, mem_image, mem_q1Finset_iff_isQ1 m hm]; tauto
  have hSn_iff : ∀ z, z ∈ Sn ↔ IsQ1 z ∧ z.norm.natAbs = n := by
    intro z; simp only [Sn, mem_image, mem_q1Finset_iff_isQ1 n hn]; tauto
  rw [q1Count_eq_card_q1 hm Sm hSm_iff, q1Count_eq_card_q1 hn Sn hSn_iff, ← card_product]
  let A : Finset GaussianInt := (Sm ×ˢ Sn).image fun p => p.1 * p.2
  have hpair_eq : ∀ w₁ z₁ w₂ z₂ : GaussianInt,
      w₁ ∈ Sm → z₁ ∈ Sn → w₂ ∈ Sm → z₂ ∈ Sn →
      Associated (w₁ * z₁) (w₂ * z₂) → w₁ = w₂ ∧ z₁ = z₂ := by
    intro w₁ z₁ w₂ z₂ hw1 hz1 hw2 hz2 hab
    have ⟨hqw1, hnw1⟩ := (hSm_iff w₁).mp hw1
    have ⟨hqz1, hnz1⟩ := (hSn_iff z₁).mp hz1
    have ⟨hqw2, hnw2⟩ := (hSm_iff w₂).mp hw2
    have ⟨hqz2, hnz2⟩ := (hSn_iff z₂).mp hz2
    have hcop : IsCoprime w₁ z₂ := isCoprime_of_coprime_norm (by rwa [hnw1, hnz2])
    have hdvd : w₁ ∣ w₂ := hcop.dvd_of_dvd_mul_right (hab.dvd_iff_dvd_right.mp (dvd_mul_right w₁ z₁))
    obtain ⟨u, hu⟩ := hdvd
    have hun : u.norm = 1 := by
      have hnm : w₂.norm = w₁.norm * u.norm := by rw [hu, Zsqrtd.norm_mul]
      rw [norm_eq_of_natAbs_eq w₁ hnw1, norm_eq_of_natAbs_eq w₂ hnw2] at hnm
      nlinarith
    have hwa : Associated w₁ w₂ := ⟨(isUnit_iff_norm_eq_one u).mpr hun |>.unit, by simpa using hu.symm⟩
    have hw_eq : w₁ = w₂ :=
      (exists_unique_q1_associate (isQ1_ne_zero hqw1)).unique ⟨Associated.refl w₁, hqw1⟩ ⟨hwa, hqw2⟩
    have hza : Associated z₁ z₂ := by
      rw [hw_eq] at hab
      obtain ⟨v, hv⟩ := hab
      exact ⟨v, mul_left_cancel₀ (isQ1_ne_zero hqw2) (by linear_combination hv)⟩
    have hz_eq : z₁ = z₂ :=
      (exists_unique_q1_associate (isQ1_ne_zero hqz1)).unique ⟨Associated.refl z₁, hqz1⟩ ⟨hza, hqz2⟩
    exact ⟨hw_eq, hz_eq⟩
  have hA_inj : Set.InjOn (fun p : GaussianInt × GaussianInt => p.1 * p.2) (↑(Sm ×ˢ Sn) : Set (GaussianInt × GaussianInt)) := by
    rintro ⟨w₁, z₁⟩ h1 ⟨w₂, z₂⟩ h2 heq
    have h1' := mem_product.mp (mem_coe.mp h1)
    have h2' := mem_product.mp (mem_coe.mp h2)
    have heq' : w₁ * z₁ = w₂ * z₂ := heq
    have := hpair_eq w₁ z₁ w₂ z₂ h1'.1 h1'.2 h2'.1 h2'.2 (by rw [heq'])
    exact Prod.ext this.1 this.2
  rw [← card_image_of_injOn hA_inj]
  refine q1Count_eq_card_canon (Nat.mul_pos hm hn) A ?_ ?_ ?_
  · intro a ha
    obtain ⟨⟨w, z⟩, hp, rfl⟩ := mem_image.mp ha
    rw [Zsqrtd.norm_mul, Int.natAbs_mul,
        ((hSm_iff w).mp (mem_product.mp hp).1).2,
        ((hSn_iff z).mp (mem_product.mp hp).2).2]
  · intro a ha b hb hab
    obtain ⟨⟨w₁, z₁⟩, hp1, rfl⟩ := mem_image.mp ha
    obtain ⟨⟨w₂, z₂⟩, hp2, rfl⟩ := mem_image.mp hb
    have ⟨hw, hz⟩ := hpair_eq w₁ z₁ w₂ z₂ (mem_product.mp hp1).1 (mem_product.mp hp1).2
      (mem_product.mp hp2).1 (mem_product.mp hp2).2 hab
    rw [hw, hz]
  · intro t ht
    let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
    have hcop_mn : IsCoprime (m : GaussianInt) (n : GaussianInt) := isCoprime_natCast_gi h
    let w₀ : GaussianInt := GCDMonoid.gcd t (m : GaussianInt)
    let z₀ : GaussianInt := GCDMonoid.gcd t (n : GaussianInt)
    have hw_dvd_m : w₀ ∣ (m : GaussianInt) := GCDMonoid.gcd_dvd_right t (m : GaussianInt)
    have hw_dvd_t : w₀ ∣ t := GCDMonoid.gcd_dvd_left t (m : GaussianInt)
    have hz_dvd_n : z₀ ∣ (n : GaussianInt) := GCDMonoid.gcd_dvd_right t (n : GaussianInt)
    have hz_dvd_t : z₀ ∣ t := GCDMonoid.gcd_dvd_left t (n : GaussianInt)
    have hcop_wz : IsCoprime w₀ z₀ :=
      (hcop_mn.of_isCoprime_of_dvd_left hw_dvd_m).of_isCoprime_of_dvd_right hz_dvd_n
    have hwz_dvd_t : w₀ * z₀ ∣ t := hcop_wz.mul_dvd hw_dvd_t hz_dvd_t
    have ht_dvd_mn : t ∣ (m : GaussianInt) * (n : GaussianInt) := by
      refine ⟨star t, ?_⟩
      have htn := norm_eq_of_natAbs_eq t ht
      ext <;> simp [Zsqrtd.norm_def] at htn ⊢ <;> linarith
    have ht_dvd_wz : t ∣ w₀ * z₀ := by
      have hw0_ne : w₀ ≠ 0 := by
        intro h0; rw [h0, zero_dvd_iff] at hw_dvd_m
        have : (m : GaussianInt).re = 0 := by rw [hw_dvd_m]; simp
        simp at this; omega
      obtain ⟨t', ht'⟩ := hw_dvd_t
      obtain ⟨m', hm'⟩ := hw_dvd_m
      have hcop_t'm' : IsCoprime t' m' := by
        have hd_g : ∀ d : GaussianInt, d ∣ t' → d ∣ m' → IsUnit d := by
          intro d hdt hdm
          have hd_w : w₀ * d ∣ w₀ := dvd_gcd (ht' ▸ mul_dvd_mul_left w₀ hdt) (hm' ▸ mul_dvd_mul_left w₀ hdm)
          obtain ⟨v, hv⟩ := hd_w
          have : w₀ * (d * v) = w₀ * 1 := by rw [← mul_assoc, ← hv, mul_one]
          exact IsUnit.of_mul_eq_one v (mul_left_cancel₀ hw0_ne this)
        have h1 : IsUnit (EuclideanDomain.gcd t' m') :=
          hd_g _ (EuclideanDomain.gcd_dvd_left t' m') (EuclideanDomain.gcd_dvd_right t' m')
        have hbez := EuclideanDomain.gcd_eq_gcd_ab t' m'
        obtain ⟨v, hv⟩ := h1.exists_right_inv
        refine ⟨v * EuclideanDomain.gcdA t' m', v * EuclideanDomain.gcdB t' m', ?_⟩
        calc v * EuclideanDomain.gcdA t' m' * t' + v * EuclideanDomain.gcdB t' m' * m'
            = v * (t' * EuclideanDomain.gcdA t' m' + m' * EuclideanDomain.gcdB t' m') := by ring
          _ = v * EuclideanDomain.gcd t' m' := by rw [← hbez]
          _ = 1 := by rw [mul_comm, hv]
      have ht'_dvd_n : t' ∣ (n : GaussianInt) := by
        have h1 : w₀ * t' ∣ w₀ * (m' * (n : GaussianInt)) := by
          rw [← ht', ← mul_assoc, ← hm']; exact ht_dvd_mn
        have h2 : t' ∣ m' * (n : GaussianInt) := by
          obtain ⟨c, hc⟩ := h1
          exact ⟨c, mul_left_cancel₀ hw0_ne (by linear_combination hc)⟩
        exact hcop_t'm'.dvd_of_dvd_mul_left h2
      have ht'_dvd_z : t' ∣ z₀ := GCDMonoid.dvd_gcd ⟨w₀, by rw [ht', mul_comm]⟩ ht'_dvd_n
      rw [ht']
      exact mul_dvd_mul_left w₀ ht'_dvd_z
    have hassoc_wz : Associated (w₀ * z₀) t := associated_of_dvd_dvd hwz_dvd_t ht_dvd_wz
    have hnw_dvd_m : w₀.norm.natAbs ∣ m := by
      have h1 : w₀.norm.natAbs ∣ m * m := by
        have := norm_dvd_of_dvd hw_dvd_m; rw [norm_natCast] at this
        have hnm : ((m : ℤ) * (m : ℤ)).natAbs = m * m := by exact_mod_cast Int.natAbs_natCast (m * m)
        rwa [hnm] at this
      have h2 : w₀.norm.natAbs ∣ m * n := by simpa [ht] using norm_dvd_of_dvd hw_dvd_t
      rw [← (show Nat.gcd (m * m) (m * n) = m by rw [Nat.gcd_mul_left, h.gcd_eq_one, mul_one])]
      exact Nat.dvd_gcd h1 h2
    have hnz_dvd_n : z₀.norm.natAbs ∣ n := by
      have h1 : z₀.norm.natAbs ∣ n * n := by
        have := norm_dvd_of_dvd hz_dvd_n; rw [norm_natCast] at this
        have hnn : ((n : ℤ) * (n : ℤ)).natAbs = n * n := by exact_mod_cast Int.natAbs_natCast (n * n)
        rwa [hnn] at this
      have h2 : z₀.norm.natAbs ∣ m * n := by simpa [ht] using norm_dvd_of_dvd hz_dvd_t
      rw [← (show Nat.gcd (n * n) (m * n) = n by
        rw [Nat.gcd_comm, Nat.mul_comm m n, Nat.gcd_mul_left, h.gcd_eq_one, mul_one])]
      exact Nat.dvd_gcd h1 h2
    have hprod : w₀.norm.natAbs * z₀.norm.natAbs = m * n := by
      simpa [Zsqrtd.norm_mul, Int.natAbs_mul, ht] using norm_natAbs_eq_of_associated hassoc_wz
    have hnw_eq : w₀.norm.natAbs = m := by
      have h1 := Nat.le_of_dvd hm hnw_dvd_m
      have h2 := Nat.le_of_dvd hn hnz_dvd_n
      have h1p : 1 ≤ w₀.norm.natAbs := Nat.pos_of_dvd_of_pos hnw_dvd_m hm
      have h2p : 1 ≤ z₀.norm.natAbs := Nat.pos_of_dvd_of_pos hnz_dvd_n hn
      nlinarith
    have hnz_eq : z₀.norm.natAbs = n := by nlinarith
    have hw_ne : w₀ ≠ 0 := by intro h0; rw [h0] at hnw_eq; simp at hnw_eq; omega
    have hz_ne : z₀ ≠ 0 := by intro h0; rw [h0] at hnz_eq; simp at hnz_eq; omega
    obtain ⟨w, ⟨hwa, hwq⟩, _⟩ := exists_unique_q1_associate hw_ne
    obtain ⟨z, ⟨hza, hzq⟩, _⟩ := exists_unique_q1_associate hz_ne
    have hwn : w.norm.natAbs = m := (norm_natAbs_eq_of_associated hwa).symm.trans hnw_eq
    have hzn : z.norm.natAbs = n := (norm_natAbs_eq_of_associated hza).symm.trans hnz_eq
    exact ⟨w * z, mem_image.mpr ⟨(w, z), mem_product.mpr
      ⟨(hSm_iff w).mpr ⟨hwq, hwn⟩, (hSn_iff z).mpr ⟨hzq, hzn⟩⟩, rfl⟩,
      hassoc_wz.symm.trans (Associated.mul_mul hwa hza)⟩

lemma prime_of_prime_norm {π : GaussianInt} (hp : π.norm.natAbs.Prime) : Prime π := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have := (isUnit_iff_norm_eq_one π).mp hu
    have : π.norm.natAbs = 1 := by omega
    exact hp.ne_one this
  · intro a b hab
    have hm : a.norm.natAbs * b.norm.natAbs = π.norm.natAbs := by
      simpa [Zsqrtd.norm_mul, Int.natAbs_mul] using congrArg (fun x : GaussianInt => x.norm.natAbs) hab.symm
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp a.norm.natAbs ⟨b.norm.natAbs, hm.symm⟩) with h1 | hself
    · left; exact (isUnit_iff_norm_eq_one a).mpr (norm_eq_of_natAbs_eq a h1)
    · right
      have hb1 : b.norm.natAbs = 1 := by nlinarith [hp.pos]
      exact (isUnit_iff_norm_eq_one b).mpr (norm_eq_of_natAbs_eq b hb1)

lemma q1Count_two_pow (e : ℕ) : q1Count (2 ^ e) = 1 := by
  let π : GaussianInt := ⟨1, 1⟩
  have hπ_norm : π.norm.natAbs = 2 := by decide
  have hπ_prime : Prime π := prime_of_prime_norm (by rw [hπ_norm]; exact Nat.prime_two)
  have hpow_norm : (π ^ e).norm.natAbs = 2 ^ e := by
    induction e with
    | zero => simp
    | succ k ih => rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, hπ_norm, pow_succ]
  have hcov : ∀ m (z : GaussianInt), z.norm.natAbs = 2 ^ m → Associated z (π ^ m) := by
    intro m; induction m with
    | zero =>
      intro z hz; simp only [pow_zero] at hz ⊢
      exact associated_one_iff_isUnit.mpr ((isUnit_iff_norm_eq_one z).mpr (norm_eq_of_natAbs_eq z hz))
    | succ k ih =>
      intro z hz
      have h2_dvd : (2 : ℤ) ∣ z.norm := by
        have hzn := norm_eq_of_natAbs_eq z hz
        rw [hzn, pow_succ]; exact_mod_cast dvd_mul_left 2 (2 ^ k)
      have hπ_dvd : π ∣ z := by
        have hsq : z.re * z.re + z.im * z.im = z.norm := by simp [Zsqrtd.norm_def]
        have hpar : 2 ∣ (z.re + z.im) := by
          have : (z.re + z.im) * (z.re + z.im) = z.norm + 2 * z.re * z.im := by linarith
          have hd2 : (2 : ℤ) ∣ (z.re + z.im) ^ 2 := by
            rw [sq, this]; exact dvd_add h2_dvd ⟨z.re * z.im, by ring⟩
          exact Int.prime_two.dvd_of_dvd_pow hd2
        obtain ⟨q, hq⟩ := hpar
        refine ⟨⟨q, q - z.re⟩, ?_⟩
        ext <;> (simp [π]; try omega)
      obtain ⟨z', rfl⟩ := hπ_dvd
      have hz'n : z'.norm.natAbs = 2 ^ k := by
        have : π.norm.natAbs * z'.norm.natAbs = 2 ^ k * 2 := by
          simpa [Zsqrtd.norm_mul, Int.natAbs_mul, pow_succ] using hz
        rw [hπ_norm] at this; omega
      simpa [pow_succ, mul_comm] using Associated.mul_left π (ih z' hz'n)
  have := q1Count_eq_card_canon (Nat.one_le_pow e 2 (by omega)) {π ^ e}
    (by simp [hpow_norm])
    (by simp)
    (fun z hz => ⟨π ^ e, mem_singleton_self _, hcov e z hz⟩)
  simpa using this

lemma q1Count_prime_pow_three {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3) (e : ℕ) :
    q1Count (p ^ e) = if Even e then 1 else 0 := by
  have hp_prime_gi : Prime (p : GaussianInt) := by
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    refine ⟨?_, ?_⟩
    · intro hu
      have := (isUnit_iff_norm_eq_one (p : GaussianInt)).mp hu
      rw [norm_natCast] at this
      have := hp.two_le; nlinarith
    · intro a b hab
      have hn : a.norm.natAbs * b.norm.natAbs = p * p := by
        simpa [Zsqrtd.norm_mul, Int.natAbs_mul, norm_natCast] using
          congrArg (fun x : GaussianInt => x.norm.natAbs) hab.symm
      have hne_p : a.norm.natAbs ≠ p := by
        intro ha
        have hsq := norm_eq_of_natAbs_eq a ha
        rw [Zsqrtd.norm_def] at hsq
        have hmod : (a.re * a.re + a.im * a.im) % 4 = 3 := by
          have : a.re * a.re + a.im * a.im = (p : ℤ) := by linarith
          rw [this]; omega
        have hsq4 : ∀ t : ℤ, (t * t) % 4 = 0 ∨ (t * t) % 4 = 1 := by
          intro t
          have ht : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
          rw [Int.mul_emod]
          rcases ht with h | h | h | h <;> simp [h]
        have hr4 := hsq4 a.re
        have hi4 := hsq4 a.im
        rw [Int.add_emod] at hmod
        rcases hr4 with h1 | h1 <;> rcases hi4 with h2 | h2 <;> simp [h1, h2] at hmod
      have ha_dvd : a.norm.natAbs ∣ p ^ 2 := ⟨b.norm.natAbs, by rw [sq]; exact hn.symm⟩
      have hcases := (Nat.dvd_prime_pow hp).mp ha_dvd
      obtain ⟨j, hj, hja⟩ := hcases
      interval_cases j
      · left; exact (isUnit_iff_norm_eq_one a).mpr (norm_eq_of_natAbs_eq a (by simpa using hja))
      · exact absurd (by simpa using hja) hne_p
      · right
        have hb1 : b.norm.natAbs = 1 := by
          have : p * p * b.norm.natAbs = p * p := by simpa [hja, sq] using hn
          nlinarith [hp.pos]
        exact (isUnit_iff_norm_eq_one b).mpr (norm_eq_of_natAbs_eq b hb1)
  have hcover_even : ∀ k (z : GaussianInt), z.norm.natAbs = p ^ (2 * k) → Associated z ((p : GaussianInt) ^ k) := by
    intro k
    induction k with
    | zero =>
      intro z hz; simp at hz ⊢
      exact (isUnit_iff_norm_eq_one z).mpr (norm_eq_of_natAbs_eq z hz)
    | succ k ih =>
      intro z hz
      have hpd : (p : GaussianInt) ∣ z * star z := by
        have hzn := norm_eq_of_natAbs_eq z hz
        have hmul : z * star z = (z.norm : GaussianInt) := by ext <;> (simp [Zsqrtd.norm_def]; try ring)
        rw [hmul, hzn, show 2 * (k + 1) = 1 + (2 * k + 1) by omega, pow_add, pow_one]
        push_cast; exact dvd_mul_right _ _
      have hpdz : (p : GaussianInt) ∣ z := by
        rcases hp_prime_gi.dvd_or_dvd hpd with h | h
        · exact h
        · have : star (p : GaussianInt) ∣ star (star z) := star_dvd_star' h
          simpa using this
      obtain ⟨z', rfl⟩ := hpdz
      have hz'n : z'.norm.natAbs = p ^ (2 * k) := by
        have : p * p * z'.norm.natAbs = p * p * p ^ (2 * k) := by
          have h1 := hz
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, norm_natCast] at h1
          have : ((p : ℤ) * (p : ℤ)).natAbs = p * p := by exact_mod_cast Int.natAbs_natCast (p * p)
          rw [this] at h1
          rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, sq] at h1
          exact h1
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos) this
      simpa [pow_succ, mul_comm] using Associated.mul_left (p : GaussianInt) (ih z' hz'n)
  by_cases he : Even e
  · simp only [he, ↓reduceIte]
    obtain ⟨k, hk⟩ := he
    have he_eq : e = 2 * k := by omega
    subst he_eq
    have := q1Count_eq_card_canon (Nat.one_le_pow _ p hp.pos) {(p : GaussianInt) ^ k}
      (by
        simp only [mem_singleton, forall_eq]
        have hpow_p : ∀ j : ℕ, ((p : GaussianInt) ^ j).norm.natAbs = p ^ (2 * j) := by
          intro j; induction j with
          | zero => simp
          | succ j ih =>
            rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, norm_natCast]
            have : ((p : ℤ) * (p : ℤ)).natAbs = p * p := by exact_mod_cast Int.natAbs_natCast (p * p)
            rw [this, show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, sq]
        exact hpow_p k)
      (by simp)
      (fun z hz => ⟨(p : GaussianInt) ^ k, mem_singleton_self _, hcover_even k z hz⟩)
    simpa using this
  · simp only [he, ↓reduceIte]
    rw [q1Count_eq_card_q1 (Nat.one_le_pow e p hp.pos) ∅]
    · simp
    · intro z; simp only [notMem_empty, false_iff, not_and]
      intro _ hzn
      have : ∀ m (w : GaussianInt), w.norm.natAbs = p ^ m → Even m := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro w hw
          cases m with
          | zero => exact ⟨0, rfl⟩
          | succ m' =>
            have hpd : (p : GaussianInt) ∣ w * star w := by
              have hwn := norm_eq_of_natAbs_eq w hw
              have hmul : w * star w = (w.norm : GaussianInt) := by ext <;> (simp [Zsqrtd.norm_def]; try ring)
              rw [hmul, hwn, pow_succ]; push_cast; exact dvd_mul_left _ _
            have hpdw : (p : GaussianInt) ∣ w := by
              rcases hp_prime_gi.dvd_or_dvd hpd with h | h
              · exact h
              · simpa using star_dvd_star' h
            obtain ⟨w', rfl⟩ := hpdw
            have hm' : 1 ≤ m' := by
              by_contra h0; push Not at h0
              have hm0 : m' = 0 := by omega
              subst hm0
              have hpp : p * p * w'.norm.natAbs = p := by
                rw [Zsqrtd.norm_mul, Int.natAbs_mul, norm_natCast] at hw
                have hnat : ((p : ℤ) * (p : ℤ)).natAbs = p * p := by exact_mod_cast Int.natAbs_natCast (p * p)
                simpa [hnat] using hw
              have hwn1 : 1 ≤ w'.norm.natAbs := by
                by_contra hzz; have : w'.norm.natAbs = 0 := by omega
                rw [this, mul_zero] at hpp; exact hp.ne_zero hpp.symm
              have := hp.two_le; nlinarith
            have hw'n : w'.norm.natAbs = p ^ (m' - 1) := by
              have h1 := hw
              rw [Zsqrtd.norm_mul, Int.natAbs_mul, norm_natCast] at h1
              have : ((p : ℤ) * (p : ℤ)).natAbs = p * p := by exact_mod_cast Int.natAbs_natCast (p * p)
              rw [this, show m' + 1 = 2 + (m' - 1) by omega, pow_add, sq] at h1
              exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos) h1
            have hev' := ih (m' - 1) (by omega) w' hw'n
            obtain ⟨t, ht⟩ := hev'
            exact ⟨t + 1, by omega⟩
      exact he (this e z hzn)

lemma q1Count_prime_pow_one {p : ℕ} (hp : p.Prime) (hm : p % 4 = 1) (e : ℕ) :
    q1Count (p ^ e) = e + 1 := by
  classical
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := @Nat.Prime.sq_add_sq p hfact (by omega)
  let π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  let πb : GaussianInt := star π
  have hπ_norm : π.norm.natAbs = p := by
    have : π.norm = (p : ℤ) := by simp [π, Zsqrtd.norm_def]; zify at hab; nlinarith
    omega
  have hπb_norm : πb.norm.natAbs = p := by
    have : πb.norm = π.norm := by simp [πb, Zsqrtd.norm_def]
    rw [this, hπ_norm]
  have hπ_prime : Prime π := prime_of_prime_norm (by rw [hπ_norm]; exact hp)
  have hπb_prime : Prime πb := prime_of_prime_norm (by rw [hπb_norm]; exact hp)
  have hnot_dvd : ¬ π ∣ πb := by
    intro hd
    obtain ⟨u, hu⟩ := hd
    have hun : u.norm = 1 := by
      have : πb.norm = π.norm * u.norm := by rw [hu, Zsqrtd.norm_mul]
      rw [norm_eq_of_natAbs_eq π hπ_norm, norm_eq_of_natAbs_eq πb hπb_norm] at this
      nlinarith [hp.pos]
    rcases unit_eq_four ((isUnit_iff_norm_eq_one u).mpr hun) with h | h | h | h
    · have : (b : ℤ) = -(b : ℤ) := by
        have := congrArg Zsqrtd.im hu; simp [π, πb, h] at this; exact congrArg (fun x : ℕ => (x : ℤ)) this |>.trans (by simp [this])
      have hb0 : b = 0 := by omega
      rw [hb0] at hab; simp at hab
      exact hp.not_isSquare ⟨a, by simpa [sq] using hab.symm⟩
    · have : (a : ℤ) = -(a : ℤ) := by
        have := congrArg Zsqrtd.re hu; simp [π, πb, h] at this; exact congrArg (fun x : ℕ => (x : ℤ)) this |>.trans (by simp [this])
      have ha0 : a = 0 := by omega
      rw [ha0] at hab; simp at hab
      exact hp.not_isSquare ⟨b, by simpa [sq] using hab.symm⟩
    · have h1 := congrArg Zsqrtd.re hu
      have h2 := congrArg Zsqrtd.im hu
      simp [π, πb, h] at h1 h2
      have : a = b := by omega
      rw [this] at hab
      have : 2 ∣ p := ⟨b * b, by linarith⟩
      have := hp.two_le; omega
    · have h1 := congrArg Zsqrtd.re hu
      have h2 := congrArg Zsqrtd.im hu
      simp [π, πb, h] at h1 h2
      have : a = b := by omega
      rw [this] at hab
      have : 2 ∣ p := ⟨b * b, by linarith⟩
      have := hp.two_le; omega
  have hnot_dvd_sym : ¬ πb ∣ π := by
    intro hd
    exact hnot_dvd (by simpa [πb] using star_dvd_star' hd)
  have hprod_p : π * πb = (p : GaussianInt) := by
    ext
    · simp [π, πb]; zify at hab; nlinarith
    · simp [π, πb]; ring
  have hnorm_mon : ∀ j : ℕ, j ≤ e → (π ^ j * πb ^ (e - j)).norm.natAbs = p ^ e := by
    intro j hj
    have hpow : ∀ (x : GaussianInt) (m : ℕ), x.norm.natAbs = p → (x ^ m).norm.natAbs = p ^ m := by
      intro x m hx; induction m with
      | zero => simp
      | succ k ih => rw [pow_succ, Zsqrtd.norm_mul, Int.natAbs_mul, ih, hx, pow_succ]
    rw [Zsqrtd.norm_mul, Int.natAbs_mul, hpow π j hπ_norm, hpow πb (e - j) hπb_norm, ← pow_add,
        Nat.add_sub_cancel' hj]
  have hnonassoc : ∀ i j : ℕ, i ≤ e → j ≤ e →
      Associated (π ^ i * πb ^ (e - i)) (π ^ j * πb ^ (e - j)) → i = j := by
    have haux : ∀ i j : ℕ, i < j → j ≤ e →
        ¬ π ^ j * πb ^ (e - j) ∣ π ^ i * πb ^ (e - i) := by
      intro i j hij hje hd
      have h1 : π ^ j ∣ π ^ i * πb ^ (e - i) := dvd_trans (dvd_mul_right _ _) hd
      have h2 : π ^ i * π ^ (j - i) ∣ π ^ i * πb ^ (e - i) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hij)]; exact h1
      have hπ_ne : π ≠ 0 := by intro h0; rw [h0] at hπ_norm; simp at hπ_norm; exact hp.ne_zero hπ_norm.symm
      have h3 : π ^ (j - i) ∣ πb ^ (e - i) := by
        obtain ⟨c, hc⟩ := h2
        exact ⟨c, mul_left_cancel₀ (pow_ne_zero i hπ_ne) (by linear_combination hc)⟩
      have h4 : π ∣ πb ^ (e - i) := dvd_trans (dvd_pow_self π (by omega)) h3
      exact hnot_dvd (hπ_prime.dvd_of_dvd_pow h4)
    intro i j hi hj has
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux i j hlt hj has.symm.dvd
    · exact haux j i hgt hi has.dvd
  let A : Finset GaussianInt := (range (e + 1)).image fun j => π ^ j * πb ^ (e - j)
  have hAcard : A.card = e + 1 := by
    rw [card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      have hij' : π ^ i * πb ^ (e - i) = π ^ j * πb ^ (e - j) := hij
      exact hnonassoc i j (Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hi)))
        (Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hj))) (by rw [hij'])
  rw [← hAcard]
  refine q1Count_eq_card_canon (Nat.one_le_pow e p hp.pos) A ?_ ?_ ?_
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact hnorm_mon j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    rw [hnonassoc i j (Nat.lt_succ_iff.mp (mem_range.mp hi))
      (Nat.lt_succ_iff.mp (mem_range.mp hj)) hxy]
  · intro z hz
    have hcov : ∀ m (w : GaussianInt), w.norm.natAbs = p ^ m →
        ∃ j ≤ m, Associated w (π ^ j * πb ^ (m - j)) := by
      intro m
      induction m with
      | zero =>
        intro w hw; simp at hw
        exact ⟨0, le_rfl, by
          simp only [Nat.sub_zero, pow_zero, mul_one]
          exact associated_one_iff_isUnit.mpr ((isUnit_iff_norm_eq_one w).mpr
            (norm_eq_of_natAbs_eq w hw))⟩
      | succ k ih =>
        intro w hw
        have hpd : π ∣ w * star w := by
          have hwn := norm_eq_of_natAbs_eq w hw
          have hmul : w * star w = (w.norm : GaussianInt) := by ext <;> (simp [Zsqrtd.norm_def]; try ring)
          rw [hmul, hwn, pow_succ]; push_cast
          have hp_eq : (p : GaussianInt) = π * πb := hprod_p.symm
          rw [hp_eq]; exact dvd_trans (dvd_mul_right π πb) (dvd_mul_left _ _)
        rcases hπ_prime.dvd_or_dvd hpd with h1 | h2
        · obtain ⟨w', rfl⟩ := h1
          have hw'n : w'.norm.natAbs = p ^ k := by
            have := hw
            rw [Zsqrtd.norm_mul, Int.natAbs_mul, hπ_norm, pow_succ] at this
            exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
          obtain ⟨j, hj, has⟩ := ih w' hw'n
          refine ⟨j + 1, by omega, ?_⟩
          have : π * (π ^ j * πb ^ (k - j)) = π ^ (j + 1) * πb ^ (k + 1 - (j + 1)) := by
            rw [show k + 1 - (j + 1) = k - j by omega, pow_succ]; ring
          simpa [this] using Associated.mul_left π has
        · have hπb_dvd : πb ∣ w := by simpa [πb] using star_dvd_star' h2
          obtain ⟨w', rfl⟩ := hπb_dvd
          have hw'n : w'.norm.natAbs = p ^ k := by
            have := hw
            rw [Zsqrtd.norm_mul, Int.natAbs_mul, hπb_norm, pow_succ] at this
            exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
          obtain ⟨j, hj, has⟩ := ih w' hw'n
          refine ⟨j, by omega, ?_⟩
          have : πb * (π ^ j * πb ^ (k - j)) = π ^ j * πb ^ (k + 1 - j) := by
            rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]; ring
          simpa [this] using Associated.mul_left πb has
    obtain ⟨j, hj, has⟩ := hcov e z hz
    exact ⟨π ^ j * πb ^ (e - j), mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩, has⟩

/-- Jacobi's two-square theorem: for all `n ≥ 1`, `q1Count n = ∑_{d ∣ n} χ₄(d)`. -/
theorem q1Count_eq_f (n : ℕ) (hn : 1 ≤ n) : (q1Count n : ℤ) = f n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1; simp [q1Count_one, f_one]
    · have hp_mem := Nat.exists_prime_and_dvd h1
      obtain ⟨p, hp, hpd⟩ := hp_mem
      let e := n.factorization p
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpd
      let m := n / p ^ e
      have hm_eq : p ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hm_pos : 1 ≤ m := by
        apply Nat.pos_of_ne_zero
        intro h0; rw [h0, mul_zero] at hm_eq; omega
      have hcop : (p ^ e).Coprime m := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left e
        intro hpm
        have hpe1 : p ^ (e + 1) ∣ n := by
          rw [← hm_eq, pow_succ]; exact mul_dvd_mul_left (p ^ e) hpm
        have hle : e + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
        omega
      have hpp : (q1Count (p ^ e) : ℤ) = f (p ^ e) := by
        have hmod := Nat.Prime.eq_two_or_odd hp
        rcases hmod with rfl | hodd
        · simp [q1Count_two_pow, f_two_pow]
        · have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases h4 with hm1 | hm3
          · simp [q1Count_prime_pow_one hp hm1 e, f_prime_pow_one hp hm1 e]
          · simp [q1Count_prime_pow_three hp hm3 e, f_prime_pow_three hp hm3 e]
      rw [← hm_eq, q1Count_mul_of_coprime (Nat.one_le_pow e p hp.pos) hm_pos hcop,
          Nat.cast_mul, f_mul_of_coprime hcop, hpp]
      have hm_lt : m < n := by
        have hgt : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
        nlinarith
      rw [ih m hm_lt hm_pos]

/-! ### Part 3: Primitivity, parity, non-squareness, Pell bound, and exact count identity -/

lemma gcd_auto {a b c : ℕ} (h : a ^ 2 + b ^ 2 + 1 = c ^ 2) :
    Nat.gcd (Nat.gcd a b) c = 1 := by
  let g := Nat.gcd (Nat.gcd a b) c
  have ha : g ∣ a := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hb : g ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hc : g ∣ c := Nat.gcd_dvd_right _ _
  have h1 : g ∣ 1 := by
    have : a ^ 2 + b ^ 2 + 1 = c ^ 2 := h
    have hd_lhs : g ∣ a ^ 2 + b ^ 2 := dvd_add (dvd_pow ha (by omega)) (dvd_pow hb (by omega))
    have hd_rhs : g ∣ c ^ 2 := dvd_pow hc (by omega)
    have hsub : c ^ 2 - (a ^ 2 + b ^ 2) = 1 := by omega
    rw [← hsub]; exact Nat.dvd_sub hd_rhs hd_lhs
  exact Nat.dvd_one.mp h1

lemma parity_of_sq_add_sq_add_one {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : a ^ 2 + b ^ 2 + 1 = c ^ 2) :
    ∃ m x y : ℕ, 1 ≤ m ∧ 1 ≤ x ∧ 1 ≤ y ∧ c = 2 * m + 1 ∧ a = 2 * x ∧ b = 2 * y ∧
      x ^ 2 + y ^ 2 = m * (m + 1) := by
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hmod4 : ∀ u : ℕ, (u ^ 2) % 4 = if u % 2 = 0 then 0 else 1 := by
    intro u; by_cases hu : u % 2 = 0
    · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hu; simp; ring_nf; omega
    · have : u = 2 * (u / 2) + 1 := by omega
      rw [this]; simp; ring_nf; omega
  have ha4 := hmod4 a
  have hb4 := hmod4 b
  have hc4 := hmod4 c
  have h4eq : (a ^ 2 + b ^ 2 + 1) % 4 = (c ^ 2) % 4 := congrArg (· % 4) h
  rcases ha2 with hae | hao <;> rcases hb2 with hbe | hbo <;> rcases hc2 with hce | hco
  · simp [hae, hbe, hce] at ha4 hb4 hc4; omega
  · simp [hae, hbe, hco] at ha4 hb4 hc4
    let x := a / 2; let y := b / 2; let m := c / 2
    have ha' : a = 2 * x := by omega
    have hb' : b = 2 * y := by omega
    have hc' : c = 2 * m + 1 := by omega
    refine ⟨m, x, y, ?_, ?_, ?_, hc', ha', hb', ?_⟩
    · by_contra hm0; have : m = 0 := by omega
      rw [ha', hb', hc', this] at h; nlinarith
    · omega
    · omega
    · rw [ha', hb', hc'] at h; nlinarith
  · simp [hae, hbo, hce] at ha4 hb4 hc4; omega
  · simp [hae, hbo, hco] at ha4 hb4 hc4; omega
  · simp [hao, hbe, hce] at ha4 hb4 hc4; omega
  · simp [hao, hbe, hco] at ha4 hb4 hc4; omega
  · simp [hao, hbo, hce] at ha4 hb4 hc4; omega
  · simp [hao, hbo, hco] at ha4 hb4 hc4; omega

lemma not_sq_eq_mul_succ {m y : ℕ} (hm : 1 ≤ m) : y ^ 2 ≠ m * (m + 1) := by
  intro h
  have h1 : m ^ 2 < y ^ 2 := by rw [h]; nlinarith
  have h2 : y ^ 2 < (m + 1) ^ 2 := by rw [h]; nlinarith
  have : m < y := by nlinarith
  have : y < m + 1 := by nlinarith
  omega

/-- For `m ≥ 1`, `2 * #{1 ≤ x ≤ y : x² + y² = m(m+1)} = q1Count (m(m+1)) + [∃ t, 2t² = m(m+1)]`. -/
lemma two_mul_ordered_eq_q1Count_add_diag {m : ℕ} (hm : 1 ≤ m) :
    let N := m * (m + 1)
    2 * ((Icc 1 N ×ˢ Icc 1 N).filter fun p => p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = N).card =
      q1Count N + open scoped Classical in if ∃ t : ℕ, 2 * t ^ 2 = N then 1 else 0 := by
  classical
  intro N
  let ord := (Icc 1 N ×ˢ Icc 1 N).filter fun p => p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = N
  let ltSet := ord.filter fun p => p.1 < p.2
  let eqSet := ord.filter fun p => p.1 = p.2
  have hord : ord.card = ltSet.card + eqSet.card := by
    have := card_filter_add_card_filter_not (s := ord) (p := fun p : ℕ × ℕ => p.1 < p.2)
    have hnot : ord.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2) = eqSet := by
      ext p; simp only [eqSet, mem_filter, ord]; constructor
      · rintro ⟨hp, hnl⟩; exact ⟨hp, by omega⟩
      · rintro ⟨hp, he⟩; exact ⟨hp, by omega⟩
    rw [hnot] at this; exact this.symm
  let gtSet := (q1Finset N).filter fun p => p.2 < p.1
  let leSet := (q1Finset N).filter fun p => p.1 ≤ p.2
  have hq1 : q1Count N = leSet.card + gtSet.card := by
    unfold q1Count
    have := card_filter_add_card_filter_not (s := q1Finset N) (p := fun p : ℕ × ℕ => p.1 ≤ p.2)
    have hnot : (q1Finset N).filter (fun p : ℕ × ℕ => ¬ p.1 ≤ p.2) = gtSet := by
      ext p; simp only [gtSet, mem_filter]; constructor
      · rintro ⟨hp, hnl⟩; exact ⟨hp, by omega⟩
      · rintro ⟨hp, hlt⟩; exact ⟨hp, by omega⟩
    rw [hnot] at this; exact this.symm
  have hle_eq : leSet = ord := by
    ext ⟨x, y⟩
    simp only [leSet, ord, q1Finset, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hsq⟩, hle⟩
      refine ⟨⟨hx, ⟨by omega, hy.2⟩⟩, hle, hsq⟩
    · rintro ⟨⟨hx, hy⟩, hle, hsq⟩
      exact ⟨⟨⟨hx, ⟨by omega, hy.2⟩⟩, hsq⟩, hle⟩
  have hgt_eq : gtSet.card = ltSet.card := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      have hp' := mem_coe.mp hp
      simp only [gtSet, q1Finset, mem_filter, mem_product, mem_Icc] at hp'
      have hy_pos : 1 ≤ y := by
        by_contra h0; push Not at h0
        have hy0 : y = 0 := by omega
        rw [hy0] at hp'; simp at hp'
        exact not_sq_eq_mul_succ hm hp'.1.2
      exact mem_coe.mpr (by
        simp only [ltSet, ord, mem_filter, mem_product, mem_Icc, Prod.swap]
        exact ⟨⟨⟨⟨hy_pos, hp'.1.1.2.2⟩, ⟨hp'.1.1.1.1, hp'.1.1.1.2⟩⟩, le_of_lt hp'.2, by linarith [hp'.1.2]⟩, hp'.2⟩)
    · rintro ⟨x, y⟩ hp
      have hp' := mem_coe.mp hp
      simp only [ltSet, ord, mem_filter, mem_product, mem_Icc] at hp'
      exact mem_coe.mpr (by
        simp only [gtSet, q1Finset, mem_filter, mem_product, mem_Icc, Prod.swap]
        exact ⟨⟨⟨hp'.1.1.2, ⟨by omega, hp'.1.1.1.2⟩⟩, by linarith [hp'.1.2]⟩, hp'.2⟩)
    · intro p _; simp
    · intro p _; simp
  have heq_card : eqSet.card = if ∃ t : ℕ, 2 * t ^ 2 = N then 1 else 0 := by
    by_cases h : ∃ t : ℕ, 2 * t ^ 2 = N
    · simp only [h, ↓reduceIte]
      obtain ⟨t, ht⟩ := h
      have ht_pos : 1 ≤ t := by
        by_contra h0; have : t = 0 := by omega
        rw [this] at ht; simp [N] at ht; omega
      have ht_le : t ≤ N := by nlinarith
      have : eqSet = {(t, t)} := by
        ext ⟨x, y⟩
        simp only [eqSet, ord, mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _, hsq⟩, rfl⟩
          have htx : x = t := by nlinarith
          exact ⟨htx, htx⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨⟨⟨ht_pos, ht_le⟩, ⟨ht_pos, ht_le⟩⟩, le_rfl, by linarith⟩, rfl⟩
      rw [this, card_singleton]
    · simp only [h, ↓reduceIte]
      have : eqSet = ∅ := by
        ext ⟨x, y⟩
        simp only [eqSet, ord, mem_filter, mem_product, mem_Icc, notMem_empty, iff_false]
        rintro ⟨⟨_, _, hsq⟩, rfl⟩
        exact h ⟨x, by linarith⟩
      rw [this, card_empty]
  classical
  rw [hord, hq1, hle_eq, hgt_eq, heq_card]; omega

/-- Exact identity relating `tripleCount B` to `q1Count (m * (m + 1))` and `pellCount`. -/
theorem two_mul_tripleCount_eq (B : ℕ) :
    2 * OMA.S_oeis_a121082.tripleCount B =
      (∑ m ∈ Icc 1 ((B - 1) / 2), q1Count (m * (m + 1))) + pellCount ((B - 1) / 2) := by
  classical
  let M := (B - 1) / 2
  let src := ((Icc 1 B ×ˢ (Icc 1 B ×ˢ Icc 1 B)).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 1 = t.2.2 ^ 2 ∧
      Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)
  let fiber : ℕ → Finset (ℕ × ℕ) := fun m =>
    (Icc 1 (m * (m + 1)) ×ˢ Icc 1 (m * (m + 1))).filter fun p =>
      p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m * (m + 1)
  let dst := (Icc 1 M).sigma fiber
  have hbij : src.card = dst.card := by
    refine card_nbij' (fun t => ⟨t.2.2 / 2, (t.1 / 2, t.2.1 / 2)⟩)
      (fun q => (2 * q.2.1, 2 * q.2.2, 2 * q.1 + 1)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ ht
      have ht' := mem_coe.mp ht
      simp only [src, mem_filter, mem_product, mem_Icc] at ht'
      obtain ⟨m, x, y, hm, hx, hy, hc, ha, hb, hsq⟩ :=
        parity_of_sq_add_sq_add_one ht'.1.1.1 ht'.1.2.1.1 ht'.1.2.2.1 ht'.2.2.1
      have hm_le : m ≤ M := by
        have : c ≤ B := ht'.1.2.2.2
        show m ≤ (B - 1) / 2; omega
      have hxm : x ≤ m * (m + 1) := by nlinarith
      have hym : y ≤ m * (m + 1) := by nlinarith
      have hdiv_c : c / 2 = m := by omega
      have hdiv_a : a / 2 = x := by omega
      have hdiv_b : b / 2 = y := by omega
      exact mem_coe.mpr (by
        simp only [dst, fiber, mem_sigma, mem_Icc, mem_filter, mem_product, hdiv_c, hdiv_a, hdiv_b]
        exact ⟨⟨hm, hm_le⟩, ⟨⟨hx, hxm⟩, ⟨hy, hym⟩⟩, by omega, hsq⟩)
    · rintro ⟨m, x, y⟩ hq
      have hq' := mem_coe.mp hq
      simp only [dst, fiber, mem_sigma, mem_Icc, mem_filter, mem_product] at hq'
      have hsq : (2 * x) ^ 2 + (2 * y) ^ 2 + 1 = (2 * m + 1) ^ 2 := by nlinarith [hq'.2.2.2]
      have h2m : 2 * m + 1 ≤ B := by
        have : m ≤ (B - 1) / 2 := hq'.1.2
        have : 1 ≤ m := hq'.1.1
        omega
      have h2x : 2 * x ≤ B := by nlinarith [hq'.2.2.2]
      have h2y : 2 * y ≤ B := by nlinarith [hq'.2.2.2]
      exact mem_coe.mpr (by
        simp only [src, mem_filter, mem_product, mem_Icc]
        exact ⟨⟨⟨by have := hq'.2.1.1.1; omega, h2x⟩, ⟨by have := hq'.2.1.2.1; omega, h2y⟩,
                ⟨by omega, h2m⟩⟩, by have := hq'.2.2.1; omega, hsq, gcd_auto hsq⟩)
    · rintro ⟨a, b, c⟩ ht
      have ht' := mem_coe.mp ht
      simp only [src, mem_filter, mem_product, mem_Icc] at ht'
      obtain ⟨m, x, y, _, _, _, hc, ha, hb, _⟩ :=
        parity_of_sq_add_sq_add_one ht'.1.1.1 ht'.1.2.1.1 ht'.1.2.2.1 ht'.2.2.1
      simp only [Prod.mk.injEq]
      omega
    · rintro ⟨m, x, y⟩ _
      ext <;> simp; omega
  have hT : OMA.S_oeis_a121082.tripleCount B = ∑ m ∈ Icc 1 M, (fiber m).card := by
    have : OMA.S_oeis_a121082.tripleCount B = src.card := rfl
    rw [this, hbij, card_sigma]
  rw [hT, mul_sum]
  have hsum : ∑ m ∈ Icc 1 M, 2 * (fiber m).card =
      ∑ m ∈ Icc 1 M, (q1Count (m * (m + 1)) + if ∃ t : ℕ, 2 * t ^ 2 = m * (m + 1) then 1 else 0) :=
    sum_congr rfl fun m hm => two_mul_ordered_eq_q1Count_add_diag (mem_Icc.mp hm).1
  rw [hsum, sum_add_distrib]
  congr 1
  simp only [pellCount, sum_boole, M]; rfl

open scoped Classical in
/-- Exponential bound on Pell solutions `c² - 8t² = 1` with `3 ≤ c ≤ C`. -/
lemma pell_solutions_card_le (k C : ℕ) (hC : C < 3 ^ k) :
    ((Icc 3 C).filter fun c => ∃ t : ℕ, c ^ 2 = 8 * t ^ 2 + 1).card ≤ k := by
  induction k generalizing C with
  | zero =>
    simp only [pow_zero] at hC
    have hemp : (Icc 3 C).filter (fun c => ∃ t : ℕ, c ^ 2 = 8 * t ^ 2 + 1) = ∅ := by
      ext c; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]; omega
    rw [hemp, card_empty]
  | succ k ih =>
    let S := (Icc 3 C).filter fun c => ∃ t : ℕ, c ^ 2 = 8 * t ^ 2 + 1
    let S_small := S.filter fun c => c ≤ 3
    let S_big := S.filter fun c => 3 < c
    have hsplit : S.card = S_small.card + S_big.card := by
      have := card_filter_add_card_filter_not (s := S) (p := fun c => c ≤ 3)
      simpa [S_small, S_big, not_le] using this.symm
    have hsmall : S_small.card ≤ 1 := by
      have hsub : S_small ⊆ {3} := by
        intro c hc; simp only [S_small, S, mem_filter, mem_Icc, mem_singleton] at hc ⊢; omega
      exact le_trans (card_le_card hsub) (by simp)
    have hstep : ∀ c ∈ S_big, ∃ c' ∈ (Icc 3 (C / 3)).filter (fun x => ∃ t' : ℕ, x ^ 2 = 8 * t' ^ 2 + 1),
        c = 3 * c' + 8 * ((c' ^ 2 - 1) / 8).sqrt := by
      intro c hc
      simp only [S_big, S, mem_filter, mem_Icc] at hc
      obtain ⟨⟨⟨hc3, hcC⟩, t, ht⟩, hgt3⟩ := hc
      have ht_ge2 : 2 ≤ t := by nlinarith
      -- Inverse Pell step: c' = 3c - 8t, t' = 3t - c
      have h8t_lt : 8 * t < 3 * c := by nlinarith
      have hc_lt_3t : c < 3 * t := by nlinarith
      let c' := 3 * c - 8 * t
      let t' := 3 * t - c
      have hPell' : c' ^ 2 = 8 * t' ^ 2 + 1 := by
        have hz : (c : ℤ) ^ 2 = 8 * (t : ℤ) ^ 2 + 1 := by exact_mod_cast ht
        have hcz : (c' : ℤ) = 3 * (c : ℤ) - 8 * (t : ℤ) := by dsimp [c']; omega
        have htz : (t' : ℤ) = 3 * (t : ℤ) - (c : ℤ) := by dsimp [t']; omega
        have : (c' : ℤ) ^ 2 = 8 * (t' : ℤ) ^ 2 + 1 := by nlinarith
        exact_mod_cast this
      have hc'_ge3 : 3 ≤ c' := by
        by_contra hlt
        have h012 : c' = 0 ∨ c' = 1 ∨ c' = 2 := by omega
        rcases h012 with h0 | h1 | h2
        · rw [h0] at hPell'; omega
        · rw [h1] at hPell'
          have ht'0 : t' = 0 := by nlinarith
          omega
        · rw [h2] at hPell'; omega
      have hc'_le : c' ≤ C / 3 := by
        have h3c' : 3 * c' ≤ c := by
          have hz : (c : ℤ) ^ 2 = 8 * (t : ℤ) ^ 2 + 1 := by exact_mod_cast ht
          have hcz : (c' : ℤ) = 3 * (c : ℤ) - 8 * (t : ℤ) := by dsimp [c']; omega
          have : 3 * (c' : ℤ) ≤ (c : ℤ) := by nlinarith
          exact_mod_cast this
        omega
      have ht'_eq : c' ^ 2 - 1 = 8 * t' ^ 2 := by omega
      have hdiv : (c' ^ 2 - 1) / 8 = t' ^ 2 := by omega
      have hsqrt : ((c' ^ 2 - 1) / 8).sqrt = t' := by rw [hdiv, Nat.sqrt_eq']
      have hrec : c = 3 * c' + 8 * t' := by
        have hcz : (c' : ℤ) = 3 * (c : ℤ) - 8 * (t : ℤ) := by dsimp [c']; omega
        have htz : (t' : ℤ) = 3 * (t : ℤ) - (c : ℤ) := by dsimp [t']; omega
        have : (c : ℤ) = 3 * (c' : ℤ) + 8 * (t' : ℤ) := by linarith
        exact_mod_cast this
      exact ⟨c', mem_filter.mpr ⟨mem_Icc.mpr ⟨hc'_ge3, hc'_le⟩, t', hPell'⟩, by rw [hsqrt]; exact hrec⟩
    let T := (Icc 3 (C / 3)).filter (fun x => ∃ t' : ℕ, x ^ 2 = 8 * t' ^ 2 + 1)
    have hbig : S_big.card ≤ T.card := by
      let g : ℕ → ℕ := fun c' => 3 * c' + 8 * ((c' ^ 2 - 1) / 8).sqrt
      have hsub : S_big ⊆ T.image g := by
        intro c hc
        obtain ⟨c', hc', heq⟩ := hstep c hc
        exact mem_image.mpr ⟨c', hc', heq.symm⟩
      exact le_trans (card_le_card hsub) card_image_le
    have hC3 : C / 3 < 3 ^ k := by
      rw [pow_succ] at hC; omega
    have hT : T.card ≤ k := by convert ih (C / 3) hC3
    show S.card ≤ k + 1
    rw [hsplit]; omega

lemma pellCount_le (k M : ℕ) (hM : 2 * M + 1 < 3 ^ k) : pellCount M ≤ k := by
  classical
  have hinj : pellCount M ≤ ((Icc 3 (2 * M + 1)).filter fun c => ∃ t : ℕ, c ^ 2 = 8 * t ^ 2 + 1).card := by
    unfold pellCount
    let g : ℕ → ℕ := fun m => 2 * m + 1
    have hsub : ((Icc 1 M).filter fun m => ∃ t : ℕ, 2 * t ^ 2 = m * (m + 1)).image g ⊆
        (Icc 3 (2 * M + 1)).filter fun c => ∃ t : ℕ, c ^ 2 = 8 * t ^ 2 + 1 := by
      intro c hc
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hc
      simp only [mem_filter, mem_Icc] at hm ⊢
      obtain ⟨⟨hm1, hmM⟩, t, ht⟩ := hm
      dsimp [g]; exact ⟨⟨by omega, by omega⟩, t, by nlinarith⟩
    have hg_inj : Function.Injective g := by intro a b h; dsimp [g] at h; omega
    calc ((Icc 1 M).filter fun m => ∃ t : ℕ, 2 * t ^ 2 = m * (m + 1)).card
        = (((Icc 1 M).filter fun m => ∃ t : ℕ, 2 * t ^ 2 = m * (m + 1)).image g).card :=
            (card_image_of_injective _ hg_inj).symm
      _ ≤ _ := card_le_card hsub
  exact le_trans hinj (pell_solutions_card_le k (2 * M + 1) hM)

/-! ### Part 4: Main reduction theorem -/

theorem main : H1 → OMA.R_oeis_a121082_R1.H2 := by
  intro h1 k
  -- Choose k' = 2*k + 1 so (k+1) * |2*(2S - M)| < 4*M ≤ 2*10^n
  obtain ⟨N₀, hN₀⟩ := h1 (2 * k + 1)
  -- Need (k+1) * (12*n + 6) < 6 * 10^n, i.e., (k+1)*(2*n+1) < 10^n
  -- Use simple exponential growth: 2^n > n for all n, so for n ≥ 10 + 4*k, 10^n > (k+1)*(2n+1)
  refine ⟨max (2 * N₀ + 2) (10 + 4 * k), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have h10n_ge : 2 * N₀ + 2 ≤ 10 ^ n := by
    have hlin : n < 10 ^ n := Nat.lt_pow_self (by omega : 1 < 10)
    omega
  let B := 10 ^ n
  let M := (B - 1) / 2
  have hB_even : B = 2 * M + 2 := by
    have : 2 ∣ B := dvd_pow_self 2 (by omega) |>.trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) n)
    omega
  have hM_ge : N₀ ≤ M := by omega
  have hT := two_mul_tripleCount_eq B
  have hsum_eq : (∑ m ∈ Icc 1 M, q1Count (m * (m + 1)) : ℤ) = ∑ m ∈ Icc 1 M, f m * f (m + 1) := by
    refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hm_pos : 1 ≤ m * (m + 1) := Nat.mul_pos hm1 (by omega)
    rw [q1Count_eq_f (m * (m + 1)) hm_pos, f_mul_of_coprime (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m))]
  set S : ℤ := ∑ m ∈ Icc 1 M, f m * f (m + 1)
  have hH1M : ((2 * k + 1 : ℤ) + 1) * |2 * S - (M : ℤ)| < 2 * (M : ℤ) := by
    simpa [S] using hN₀ M hM_ge
  have hpell_lt : 2 * M + 1 < 3 ^ (3 * n + 1) := by
    have h3 : 10 ^ n ≤ 27 ^ n := Nat.pow_le_pow_left (by omega) n
    have h27 : 27 ^ n = 3 ^ (3 * n) := by rw [show 27 = 3 ^ 3 by norm_num, ← pow_mul]
    rw [pow_succ, ← h27]
    have : 2 * M + 1 < 10 ^ n := by omega
    nlinarith
  have hpell : pellCount M ≤ 3 * n + 1 := pellCount_le (3 * n + 1) M hpell_lt
  have h8T : 8 * (OMA.S_oeis_a121082.tripleCount B : ℤ) - (B : ℤ) =
      2 * (2 * S - (M : ℤ)) + (4 * (pellCount M : ℤ) - 2) := by
    have hTz : 2 * (OMA.S_oeis_a121082.tripleCount B : ℤ) = S + (pellCount M : ℤ) := by
      have hT' : 2 * OMA.S_oeis_a121082.tripleCount B = (∑ m ∈ Icc 1 M, q1Count (m * (m + 1))) + pellCount M := hT
      have := congrArg (fun x : ℕ => (x : ℤ)) hT'
      linarith [hsum_eq]
    have hBz : (B : ℤ) = 2 * (M : ℤ) + 2 := by exact_mod_cast hB_even
    linarith
  have hterm1 : ((k : ℤ) + 1) * |2 * (2 * S - (M : ℤ))| < 2 * (B : ℤ) := by
    have h1' : |2 * (2 * S - (M : ℤ))| = 2 * |2 * S - (M : ℤ)| := by
      rw [abs_mul]; norm_num
    rw [h1']
    have h2 : 2 * (M : ℤ) ≤ (B : ℤ) := by exact_mod_cast (by omega : 2 * M ≤ B)
    linarith
  have hterm2 : ((k : ℤ) + 1) * |4 * (pellCount M : ℤ) - 2| < 6 * (B : ℤ) := by
    have habs : |4 * (pellCount M : ℤ) - 2| ≤ 4 * (pellCount M : ℤ) + 2 := by
      rcases abs_cases (4 * (pellCount M : ℤ) - 2) with ⟨he, _⟩ | ⟨he, _⟩ <;> omega
    have hlin : (k + 1) * (2 * n + 1) < 10 ^ n := by
      have hpow2 : ∀ t : ℕ, t + 1 ≤ 2 ^ t := fun t => by
        induction t with
        | zero => simp
        | succ t ih => rw [pow_succ]; omega
      have hpow10 : 10 ^ n = 2 ^ n * 5 ^ n := by rw [← mul_pow]; norm_num
      have hk_lt : k + 1 ≤ 2 ^ (k + 1) := by have := hpow2 k; omega
      have h1_5 : ∀ t : ℕ, 1 ≤ t → 2 * t + 1 < 5 ^ t := by
        intro t ht; induction t with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; norm_num
          · rw [pow_succ]; have := ih (by omega); nlinarith
      have hn_split : n ≥ (k + 1) + 1 := by omega
      have : (k + 1) * (2 * n + 1) < 2 ^ (k + 1) * 5 ^ n := by
        have h1 : 2 * n + 1 < 5 ^ n := h1_5 n hn1
        exact Nat.mul_lt_mul_of_le_of_lt hk_lt h1 (Nat.pow_pos (by omega))
      have h25 : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      calc (k + 1) * (2 * n + 1)
          < 2 ^ (k + 1) * 5 ^ n := this
        _ ≤ 2 ^ n * 5 ^ n := Nat.mul_le_mul_right _ h25
        _ = 10 ^ n := hpow10.symm
    have hlinZ : ((k : ℤ) + 1) * (4 * (pellCount M : ℤ) + 2) ≤ ((k : ℤ) + 1) * (12 * (n : ℤ) + 6) := by
      have : (pellCount M : ℤ) ≤ 3 * (n : ℤ) + 1 := by exact_mod_cast hpell
      nlinarith
    have hlinZ2 : ((k : ℤ) + 1) * (12 * (n : ℤ) + 6) < 6 * (B : ℤ) := by
      have : ((k : ℤ) + 1) * (2 * (n : ℤ) + 1) < (B : ℤ) := by exact_mod_cast hlin
      linarith
    nlinarith
  have htri : |8 * (OMA.S_oeis_a121082.tripleCount B : ℤ) - (B : ℤ)| ≤
      |2 * (2 * S - (M : ℤ))| + |4 * (pellCount M : ℤ) - 2| := by
    rw [h8T]; exact abs_add_le _ _
  have : ((k : ℤ) + 1) * |8 * (OMA.S_oeis_a121082.tripleCount B : ℤ) - (B : ℤ)| ≤
      ((k : ℤ) + 1) * |2 * (2 * S - (M : ℤ))| + ((k : ℤ) + 1) * |4 * (pellCount M : ℤ) - 2| := by
    nlinarith
  have hsum_lt : ((k : ℤ) + 1) * |2 * (2 * S - (M : ℤ))| + ((k : ℤ) + 1) * |4 * (pellCount M : ℤ) - 2| < 8 * (B : ℤ) := by linarith
  simpa [B] using lt_of_le_of_lt this hsum_lt

end OMA.R_oeis_a121082_R1_H2_R1
