import EtaCurves.Statement

/-!
# Point counts

Point counts of Weierstrass curves over `𝔽_p` and their congruence with the Hasse invariant modulo
`p`.
-/

namespace EtaCurves

section
open Finset

theorem B_sum_pow_field {K : Type*} [Field K] [Fintype K] (i : ℕ) (hi : 0 < i) :
    ∑ x : K, x ^ i = if Fintype.card K - 1 ∣ i then -1 else 0 := by
  classical
  let φ : Kˣ ↪ K := ⟨fun x ↦ x, Units.val_injective⟩
  have : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  calc
    ∑ x : K, x ^ i = ∑ x ∈ univ \ {(0 : K)}, x ^ i := by
      rw [← sum_sdiff ({0} : Finset K).subset_univ, sum_singleton, zero_pow hi.ne', add_zero]
    _ = ∑ x : Kˣ, (x ^ i : K) := by simp [φ, ← this, univ.sum_map φ]
    _ = _ := FiniteField.sum_pow_units K i

theorem B_sum_pow (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < 2 * (p - 1)) :
    ∑ x : ZMod p, x ^ k = if k = p - 1 then -1 else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [if_neg (by omega)]
    simp
  rw [B_sum_pow_field k hk0, ZMod.card]
  congr 1
  apply propext
  constructor
  · rintro ⟨c, rfl⟩
    rcases c with _ | _ | c
    · omega
    · ring
    · exfalso; nlinarith
  · rintro rfl; exact dvd_refl _

theorem B_sum_eval (p : ℕ) [Fact p.Prime] (Q : Polynomial (ZMod p))
    (hQ : Q.natDegree < 2 * (p - 1)) :
    ∑ x : ZMod p, Q.eval x = - Q.coeff (p - 1) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k hk => by
    rw [B_sum_pow p k (by simp at hk; omega)])]
  simp only [mul_ite, mul_neg, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]

end

section
open PowerSeries
open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

/-- The projective point count of `y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` over `ZMod p`. -/
noncomputable def Np (a1 a2 a3 a4 a6 : ℤ) (p : ℕ) [NeZero p] : ℕ :=
  Fintype.card {xy : ZMod p × ZMod p //
    xy.2 ^ 2 + a1 * xy.1 * xy.2 + a3 * xy.2 = xy.1 ^ 3 + a2 * xy.1 ^ 2 + a4 * xy.1 + a6} + 1

/-- The Hasse invariant of `y² = 4x³ + b₂x² + 2b₄x + b₆`: the coefficient of `X^(p-1)` in `(4X³ +
b₂X² + 2b₄X + b₆)^((p-1)/2)`. -/
noncomputable def hasseC (b2 b4 b6 : ℤ) (p : ℕ) : ZMod p :=
  ((4 * Polynomial.X ^ 3 + Polynomial.C (b2 : ZMod p) * Polynomial.X ^ 2 +
    Polynomial.C (2 * b4 : ZMod p) * Polynomial.X + Polynomial.C (b6 : ZMod p)) ^ ((p - 1) / 2)).coeff (p - 1)

end

section
open Finset

theorem Pc_two_ne (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp2 := (Fact.out : p.Prime).two_le
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd two_pos h'
  omega

theorem Pc_fiber (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (s r : ZMod p) :
    (#(univ.filter fun y : ZMod p => y ^ 2 + s * y = r) : ℤ) =
      quadraticChar (ZMod p) (s ^ 2 + 4 * r) + 1 := by
  classical
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h2 := Pc_two_ne p hp
  rw [← quadraticChar_card_sqrts hch, Set.toFinset_ofPred]
  congr 1
  apply Finset.card_nbij' (fun y => 2 * y + s) (fun w => (w - s) / 2)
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

theorem Pc_card_eq_sum (a1 a2 a3 a4 a6 : ℤ) (p : ℕ) [NeZero p] :
    Fintype.card {xy : ZMod p × ZMod p //
      xy.2 ^ 2 + a1 * xy.1 * xy.2 + a3 * xy.2 = xy.1 ^ 3 + a2 * xy.1 ^ 2 + a4 * xy.1 + a6} =
      ∑ x : ZMod p, #(univ.filter fun y : ZMod p =>
        y ^ 2 + ((a1 : ZMod p) * x + a3) * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6) := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have : (y ^ 2 + (a1 : ZMod p) * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6) ↔
      (y ^ 2 + ((a1 : ZMod p) * x + a3) * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6) := by
    constructor <;> intro h <;> linear_combination h
  simp only [this]

theorem Pc_fiber_le (p : ℕ) [Fact p.Prime] (s r : ZMod p) :
    #(univ.filter fun y : ZMod p => y ^ 2 + s * y = r) ≤ 2 := by
  classical
  set P : Polynomial (ZMod p) := Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X - Polynomial.C r
    with hP
  have hdeg : P.natDegree = 2 := by
    rw [hP]; compute_degree!
  have hne : P ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg
  calc #(univ.filter fun y : ZMod p => y ^ 2 + s * y = r) ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, hP]
        simp [hy]
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = 2 := hdeg

theorem Np_le' (a1 a2 a3 a4 a6 : ℤ) (p : ℕ) [Fact p.Prime] : Np a1 a2 a3 a4 a6 p ≤ 2 * p + 1 := by
  unfold Np
  rw [Pc_card_eq_sum]
  have : ∑ x : ZMod p, #(univ.filter fun y : ZMod p =>
        y ^ 2 + ((a1 : ZMod p) * x + a3) * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6) ≤
      ∑ _x : ZMod p, 2 := Finset.sum_le_sum (fun x _ => Pc_fiber_le p _ _)
  simp [ZMod.card] at this
  omega

theorem Pc_Np_int (a1 a2 a3 a4 a6 : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((Np a1 a2 a3 a4 a6 p : ℕ) : ℤ) = p + 1 + ∑ x : ZMod p, (quadraticChar (ZMod p)
      (((a1 : ZMod p) * x + a3) ^ 2 + 4 * (x ^ 3 + a2 * x ^ 2 + a4 * x + a6)) : ℤ) := by
  unfold Np
  push_cast
  rw [Pc_card_eq_sum]
  push_cast
  simp_rw [Pc_fiber p hp]
  rw [Finset.sum_add_distrib]
  simp [ZMod.card]
  ring

/-- `#E(𝔽_p) ≡ 1 - h (mod p)` for `p ≠ 2`, where `h` is the Hasse invariant. -/
theorem Np_hasse (a1 a2 a3 a4 a6 : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((Np a1 a2 a3 a4 a6 p : ℕ) : ZMod p) = 1 - hasseC (a1^2 + 4*a2) (2*a4 + a1*a3) (a3^2 + 4*a6) p := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hodd : p % 2 = 1 := by
    by_contra hc
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
      with h | h <;> omega
  have h1 : ((Np a1 a2 a3 a4 a6 p : ℕ) : ZMod p) = (((Np a1 a2 a3 a4 a6 p : ℕ) : ℤ) : ZMod p) := by
    push_cast; rfl
  rw [h1, Pc_Np_int a1 a2 a3 a4 a6 p hp]
  push_cast
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hch, ZMod.card]
  set Q : Polynomial (ZMod p) :=
    (4 * Polynomial.X ^ 3 + Polynomial.C (((a1^2 + 4*a2 : ℤ)) : ZMod p) * Polynomial.X ^ 2 +
    Polynomial.C (2 * ((2*a4 + a1*a3 : ℤ) : ZMod p)) * Polynomial.X +
      Polynomial.C (((a3^2 + 4*a6 : ℤ)) : ZMod p)) ^ ((p - 1) / 2) with hQ
  have hev : ∀ x : ZMod p, (((a1 : ZMod p) * x + a3) ^ 2 + 4 * (x ^ 3 + a2 * x ^ 2 + a4 * x + a6))
      ^ (p / 2) = Q.eval x := by
    intro x
    rw [hQ, Polynomial.eval_pow]
    simp only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
    rw [show p / 2 = (p - 1) / 2 by omega]
    push_cast
    ring
  simp_rw [hev]
  have hdeg : Q.natDegree < 2 * (p - 1) := by
    have h1 : (4 * Polynomial.X ^ 3 + Polynomial.C (((a1^2 + 4*a2 : ℤ)) : ZMod p) * Polynomial.X ^ 2 +
        Polynomial.C (2 * ((2*a4 + a1*a3 : ℤ) : ZMod p)) * Polynomial.X +
        Polynomial.C (((a3^2 + 4*a6 : ℤ)) : ZMod p)).natDegree ≤ 3 := by compute_degree
    have h2 := Polynomial.natDegree_pow_le (p := (4 * Polynomial.X ^ 3 +
        Polynomial.C (((a1^2 + 4*a2 : ℤ)) : ZMod p) * Polynomial.X ^ 2 +
        Polynomial.C (2 * ((2*a4 + a1*a3 : ℤ) : ZMod p)) * Polynomial.X +
        Polynomial.C (((a3^2 + 4*a6 : ℤ)) : ZMod p))) (n := (p - 1) / 2)
    rw [hQ]
    have : (p - 1) / 2 * 3 < 2 * (p - 1) := by omega
    calc _ ≤ _ := h2
      _ ≤ (p - 1) / 2 * 3 := Nat.mul_le_mul_left _ h1
      _ < _ := this
  rw [B_sum_eval p Q hdeg]
  simp only [ZMod.natCast_self, zero_add]
  unfold hasseC
  rw [hQ]
  ring

theorem Pc_chi_cast (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ZMod p) :
    ((quadraticChar (ZMod p) a : ℤ) : ZMod p) = a ^ (p / 2) := by
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  rw [quadraticChar_eq_pow_of_char_ne_two' hch, ZMod.card]

theorem Pc_chi_abs (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    |(quadraticChar (ZMod p) a : ℤ)| ≤ 1 := by
  rcases (quadraticChar_isQuadratic (ZMod p)) a with h | h | h <;> rw [h] <;> norm_num

theorem Pc_int_eq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (u v : ℤ) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (h : (u : ZMod p) = v) : u = v := by
  have hp2 := (Fact.out : p.Prime).two_le
  have h' : ((u - v : ℤ) : ZMod p) = 0 := by push_cast; rw [h]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have : |u - v| < (p : ℤ) := by
    have := abs_sub u v
    have : (3 : ℤ) ≤ p := by omega
    linarith
  linarith [Int.eq_zero_of_abs_lt_dvd h' this]

theorem Pc_twist (p : ℕ) [Fact p.Prime] (c d : ZMod p → ZMod p) (μ l : ZMod p) (hμ : μ ≠ 0)
    (h : ∀ x, c (μ * x) = l * d x) :
    ∑ x : ZMod p, (quadraticChar (ZMod p) (c x) : ℤ) =
      quadraticChar (ZMod p) l * ∑ x : ZMod p, (quadraticChar (ZMod p) (d x) : ℤ) := by
  rw [Finset.mul_sum]
  exact (Fintype.sum_equiv (Equiv.mulLeft₀ μ hμ) _ _ (fun x => by
    show _ = (quadraticChar (ZMod p) (c (μ * x)) : ℤ)
    rw [h, map_mul])).symm

theorem Pc_Np_short (a2 a4 a6 : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((Np 0 a2 0 a4 a6 p : ℕ) : ℤ) = p + 1 + ∑ x : ZMod p, (quadraticChar (ZMod p)
      (x ^ 3 + a2 * x ^ 2 + a4 * x + a6) : ℤ) := by
  rw [Pc_Np_int 0 a2 0 a4 a6 p hp]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h2 := Pc_two_ne p hp
  have : ((((0 : ℤ) : ZMod p) * x + ((0 : ℤ) : ZMod p)) ^ 2 +
      4 * (x ^ 3 + a2 * x ^ 2 + a4 * x + a6)) = 2 ^ 2 * (x ^ 3 + a2 * x ^ 2 + a4 * x + a6) := by
    push_cast; ring
  rw [this, map_mul, quadraticChar_sq_one' h2, one_mul]

theorem Pc_neg_one_chi (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (quadraticChar (ZMod p) (-1) : ℤ) = (-1) ^ ((p - 1) / 2) := by
  apply Pc_int_eq p hp _ _ (Pc_chi_abs p _) (by rw [abs_pow]; simp)
  have hp2 := (Fact.out : p.Prime).two_le
  have hodd : p % 2 = 1 := by
    by_contra hc
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
      with h | h <;> omega
  rw [Pc_chi_cast p hp]
  push_cast
  congr 1
  omega

end

section
open PowerSeries

theorem pointCount_eq_Np (a₁ a₂ a₃ a₄ a₆ : ℤ) (p : ℕ) [NeZero p] :
    pointCount ⟨a₁, a₂, a₃, a₄, a₆⟩ p = Np a₁ a₂ a₃ a₄ a₆ p := by
  rw [pointCount, Np, Nat.card_eq_fintype_card.symm]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun xy => by
    rw [WeierstrassCurve.Affine.equation_iff]; simp)

end

end EtaCurves
