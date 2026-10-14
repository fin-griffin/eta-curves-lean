import EtaCurves.Basic
import EtaCurves.PowerSeries.Cartier

/-!
# Conductor 11: curve

The curve `y² + y = x³ - x²`, its eta quotient `η(τ)²η(11τ)²`, its rational 5-torsion and its Hasse
invariant.
-/

namespace EtaCurves.Curve11

section
open PowerSeries

/-- `F = η(τ)²η(11τ)²` as a `q`-series. -/
noncomputable def Fz : ℤ⟦X⟧ := X * Eu ℤ ^ 2 * expand 11 (by norm_num) (Eu ℤ) ^ 2

/-- The coefficients of `Fz`. -/
noncomputable def cF (n : ℕ) : ℤ := coeff n Fz

/-- The projective point count of `y² + y = x³ - x²` over `ZMod p`. -/
noncomputable def Np (p : ℕ) [NeZero p] : ℕ :=
  Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2} + 1

/-- The Hasse invariant: the coefficient of `X^(p-1)` in `(4X³ - 4X² + 1)^((p-1)/2)`. -/
noncomputable def hasseCoeff (p : ℕ) : ZMod p :=
  ((4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1 : Polynomial (ZMod p)) ^ ((p - 1) / 2)).coeff
    (p - 1)

end

section
open Finset

theorem B_card_eq_sum (p : ℕ) [NeZero p] :
    Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2} =
      ∑ x : ZMod p, #(univ.filter fun y : ZMod p => y ^ 2 + y = x ^ 3 - x ^ 2) := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

theorem B_fiber_le (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    #(univ.filter fun y : ZMod p => y ^ 2 + y = r) ≤ 2 := by
  classical
  set P : Polynomial (ZMod p) := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C r with hP
  have hdeg : P.natDegree = 2 := by
    rw [hP]; compute_degree!
  have hne : P ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg
  calc #(univ.filter fun y : ZMod p => y ^ 2 + y = r) ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, hP]
        simp [hy]
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = 2 := hdeg

theorem Np_le (p : ℕ) [Fact p.Prime] : Np p ≤ 2 * p + 1 := by
  unfold Np
  rw [B_card_eq_sum]
  have : ∑ x : ZMod p, #(univ.filter fun y : ZMod p => y ^ 2 + y = x ^ 3 - x ^ 2) ≤
      ∑ _x : ZMod p, 2 := Finset.sum_le_sum (fun x _ => B_fiber_le p _)
  simp [ZMod.card] at this
  omega

theorem B_fiber_eq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (r : ZMod p) :
    (#(univ.filter fun y : ZMod p => y ^ 2 + y = r) : ℤ) =
      quadraticChar (ZMod p) (4 * r + 1) + 1 := by
  classical
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hp2 := (Fact.out : p.Prime).two_le
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd two_pos h'
    omega
  rw [← quadraticChar_card_sqrts hch, Set.toFinset_ofPred]
  congr 1
  apply Finset.card_nbij' (fun y => 2 * y + 1) (fun w => (w - 1) / 2)
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    rw [← hy]; ring
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    field_simp
    linear_combination hw
  · intro y _
    simp only
    field_simp
    ring
  · intro w _
    simp only
    field_simp
    ring

theorem hasse (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (((p : ℤ) + 1 - (Np p : ℤ) : ℤ) : ZMod p) = hasseCoeff p := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hp3 : 3 ≤ p := by omega
  have hodd : p % 2 = 1 := by
    by_contra hc
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
      with h | h <;> omega
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hN : (Np p : ℤ) = ∑ x : ZMod p,
      ((quadraticChar (ZMod p) (4 * (x ^ 3 - x ^ 2) + 1) : ℤ) + 1) + 1 := by
    unfold Np
    push_cast
    rw [B_card_eq_sum]
    push_cast
    simp_rw [B_fiber_eq p hp]
  have hsum1 : ∑ x : ZMod p,
      ((quadraticChar (ZMod p) (4 * (x ^ 3 - x ^ 2) + 1) : ℤ) + 1) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (4 * (x ^ 3 - x ^ 2) + 1) : ℤ) + p := by
    rw [Finset.sum_add_distrib]
    simp [ZMod.card]
  rw [hN, hsum1]
  have : ((p : ℤ) + 1 - (∑ x : ZMod p,
      (quadraticChar (ZMod p) (4 * (x ^ 3 - x ^ 2) + 1) : ℤ) + p + 1) : ℤ) =
      - ∑ x : ZMod p, (quadraticChar (ZMod p) (4 * (x ^ 3 - x ^ 2) + 1) : ℤ) := by ring
  rw [this]
  push_cast
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hch, ZMod.card]
  set Q : Polynomial (ZMod p) :=
    (4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1 : Polynomial (ZMod p)) ^ ((p - 1) / 2)
    with hQ
  have hev : ∀ x : ZMod p, (4 * (x ^ 3 - x ^ 2) + 1) ^ (p / 2) = Q.eval x := by
    intro x
    rw [hQ, Polynomial.eval_pow]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    rw [show p / 2 = (p - 1) / 2 by omega]
    ring
  simp_rw [hev]
  have hdeg : Q.natDegree < 2 * (p - 1) := by
    have h1 : (4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1 :
        Polynomial (ZMod p)).natDegree ≤ 3 := by compute_degree
    have h2 := Polynomial.natDegree_pow_le (p := (4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1 :
        Polynomial (ZMod p))) (n := (p - 1) / 2)
    rw [hQ]
    have : (p - 1) / 2 * 3 < 2 * (p - 1) := by omega
    calc _ ≤ _ := h2
      _ ≤ (p - 1) / 2 * 3 := Nat.mul_le_mul_left _ h1
      _ < _ := this
  rw [B_sum_eval p Q hdeg, neg_neg]
  rfl

end

section
open WeierstrassCurve WeierstrassCurve.Affine

/-- The curve `y² + y = x³ - x²` over `ZMod p`. -/
def B_W (p : ℕ) : WeierstrassCurve (ZMod p) := ⟨0, -1, 1, 0, 0⟩

theorem B_equation_iff (p : ℕ) (x y : ZMod p) :
    (B_W p).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 := by
  rw [Affine.equation_iff]
  simp only [B_W]
  constructor <;> intro h <;> linear_combination h

theorem B_Δ (p : ℕ) : (B_W p).Δ = -11 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, B_W]
  ring

theorem B_nonsingular (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p) (x y : ZMod p) :
    (B_W p).toAffine.Nonsingular x y ↔ y ^ 2 + y = x ^ 3 - x ^ 2 := by
  rw [← B_equation_iff]
  refine (Affine.equation_iff_nonsingular_of_Δ_ne_zero ?_).symm
  rw [B_Δ]
  intro h
  have h' : ((11 : ℕ) : ZMod p) = 0 := by
    have : -((11 : ℕ) : ZMod p) = 0 := by push_cast; exact h
    exact neg_eq_zero.mp this
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem B_card_point (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p) :
    Nat.card (B_W p).toAffine.Point = Np p := by
  rw [Nat.card_congr (B_W p).toAffine.nonsingularPointEquiv, Np]
  have e : WithZero {xy : ZMod p × ZMod p // (B_W p).toAffine.Nonsingular xy.1 xy.2} ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - xy.1 ^ 2} :=
    Equiv.optionCongr (Equiv.subtypeEquivRight (fun xy => B_nonsingular p hp xy.1 xy.2))
  rw [Nat.card_congr e]
  rw [Nat.card_eq_fintype_card, Fintype.card_option]

theorem B_some_eq {p : ℕ} {x y x' y' : ZMod p} (h : (B_W p).toAffine.Nonsingular x y)
    (h' : (B_W p).toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy; rfl

theorem five_dvd_Np (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p) : 5 ∣ Np p := by
  rw [← B_card_point p hp]
  have one_ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hP : (B_W p).toAffine.Nonsingular 0 0 := (B_nonsingular p hp 0 0).mpr (by ring)
  have hQ : (B_W p).toAffine.Nonsingular 1 (-1) := (B_nonsingular p hp 1 (-1)).mpr (by ring)
  set P : (B_W p).toAffine.Point := Point.some 0 0 hP with hPdef
  set Q : (B_W p).toAffine.Point := Point.some 1 (-1) hQ with hQdef
  have h2P : P + P = Q := by
    rw [hPdef, Point.add_self_of_Y_ne]
    · apply B_some_eq
      · simp [Affine.addX, Affine.slope, Affine.negY, B_W]
      · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY, B_W]
    · simp [Affine.negY, B_W]
  have h2Q : Q + Q = -P := by
    rw [hQdef, hPdef, Point.add_self_of_Y_ne, Point.neg_some]
    · apply B_some_eq
      · simp [Affine.addX, Affine.slope, Affine.negY, B_W]; norm_num
      · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY, B_W]; norm_num
    · simp [Affine.negY, B_W]
  have h5 : (5 : ℕ) • P = 0 := by
    have : (5 : ℕ) • P = (P + P) + (P + P) + P := by abel
    rw [this, h2P, h2Q, neg_add_cancel]
  have hne : P ≠ 0 := Point.some_ne_zero hP
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hord : addOrderOf P = 5 := addOrderOf_eq_prime h5 hne
  rw [← hord]
  exact addOrderOf_dvd_natCard P

end

theorem cartier_main (p : ℕ) [hpF : Fact p.Prime] (hp : p ≠ 2) (x w F : LaurentSeries (ZMod p))
    (a : ZMod p) (ha : a ≠ 0) (hw : w ≠ 0)
    (hcurve : w ^ 2 = 4 * x ^ 3 - 4 * x ^ 2 + 1)
    (hdiff : theta x = HahnSeries.C a * F * w) :
    F.coeff p = hasseCoeff p * F.coeff 1 := by
  set c : Polynomial (ZMod p) := 4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1 with hc
  set m := (p - 1) / 2 with hm
  have hodd : p % 2 = 1 := (hpF.out.eq_two_or_odd).resolve_left hp
  have hpm : p - 1 = 2 * m := by omega
  have hp1 : 1 ≤ p := hpF.out.one_lt.le
  set h := c ^ m with hh
  have hH : hasseCoeff p = h.coeff (p - 1) := rfl
  have hc3 : c.natDegree ≤ 3 := by rw [hc]; compute_degree
  have hN : h.natDegree ≤ 3 * m := by
    rw [hh]
    calc (c ^ m).natDegree ≤ m * c.natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * 3 := Nat.mul_le_mul_left m hc3
      _ = 3 * m := by ring
  have hwp : w ^ (p - 1) = Polynomial.aeval x h := by
    rw [hpm, pow_mul, hcurve, hh, map_pow, hc]
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_one,
      map_ofNat (Polynomial.aeval x) 4]
  have E : HahnSeries.C a * F * w ^ p =
      ∑ k ∈ Finset.range (h.natDegree + 1), HahnSeries.C (h.coeff k) * (x ^ k * theta x) := by
    have : w ^ p = w * w ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp1]
    rw [this, ← mul_assoc, ← hdiff, hwp, C_aeval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have E2 := congrArg (cartier p) E
  rw [cartier_mul_pow, cartier_C_mul, cartier_sum] at E2
  have hterm : ∀ k ∈ Finset.range (h.natDegree + 1),
      cartier p (HahnSeries.C (h.coeff k) * (x ^ k * theta x)) =
        if k = p - 1 then HahnSeries.C (h.coeff (p - 1)) * theta x else 0 := by
    intro k hk
    rw [cartier_C_mul]
    by_cases hkp : k = p - 1
    · rw [if_pos hkp, hkp, cartier_pow_theta]
    · rw [if_neg hkp, C_cartier_term p x k
        (C_not_dvd p m k (by omega) (by rw [Finset.mem_range] at hk; omega) hkp), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at E2
  have E3 : HahnSeries.C a * cartier p F * w = HahnSeries.C (hasseCoeff p) * theta x := by
    rw [E2, hH]
    split_ifs with hmem
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hmem; omega),
        map_zero, zero_mul]
  rw [hdiff] at E3
  have E4 : (HahnSeries.C a * w) * (cartier p F - HahnSeries.C (hasseCoeff p) * F) = 0 := by
    linear_combination E3
  have hCa : (HahnSeries.C a : LaurentSeries (ZMod p)) ≠ 0 := by
    intro h0
    exact ha (HahnSeries.C_injective (h0.trans (map_zero _).symm))
  have E5 := sub_eq_zero.mp ((mul_eq_zero.mp E4).resolve_left (mul_ne_zero hCa hw))
  have E6 := congrArg (fun y => y.coeff 1) E5
  simp only [cartier_coeff, one_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul] at E6
  exact E6

end EtaCurves.Curve11
