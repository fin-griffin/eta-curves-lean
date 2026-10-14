import EtaCurves.Curve32
import EtaCurves.Twist

/-!
# Conductor 64

`#E(𝔽_p) = p + 1 - a_p` for `y² = x³ + x`. This curve is a quartic twist of `E32`.
-/

namespace EtaCurves.Curve64

section
open Finset

theorem Np_twist_d (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h4 : p % 4 = 1) :
    ((Np 0 0 0 1 0 p : ℕ) : ℤ) - p - 1 = (-1) ^ ((p - 1) / 4) * (((Np 0 0 0 (-1) 0 p : ℕ) : ℤ) - p - 1) := by
  obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  have hi0 : i ≠ 0 := by
    rintro rfl
    have : (1 : ZMod p) = 0 := by linear_combination -hi
    exact one_ne_zero this
  have hchi : (quadraticChar (ZMod p) (-i) : ℤ) = (-1) ^ ((p - 1) / 4) := by
    apply Pc_int_eq p hp _ _ (Pc_chi_abs p _) (by rw [abs_pow]; simp)
    rw [Pc_chi_cast p hp, show p / 2 = 2 * ((p - 1) / 4) by omega, pow_mul]
    push_cast
    congr 1
    linear_combination -hi
  rw [Pc_Np_short _ _ _ p hp, Pc_Np_short _ _ _ p hp, ← hchi]
  have := Pc_twist p (fun x : ZMod p => x ^ 3 + ((0 : ℤ) : ZMod p) * x ^ 2 + ((1 : ℤ) : ZMod p) * x
      + ((0 : ℤ) : ZMod p)) (fun x : ZMod p => x ^ 3 + ((0 : ℤ) : ZMod p) * x ^ 2 +
      ((-1 : ℤ) : ZMod p) * x + ((0 : ℤ) : ZMod p)) i (-i) hi0
      (fun x => by push_cast; linear_combination (-(x ^ 3 * i)) * hi)
  beta_reduce at this
  rw [this]; ring

theorem Pc_odd_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h4 : p % 4 = 3) (a : ℤ) :
    ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + ((0 : ℤ) : ZMod p) * x ^ 2 + (a : ZMod p) * x
      + ((0 : ℤ) : ZMod p)) : ℤ) = 0 := by
  have hchi : (quadraticChar (ZMod p) (-1) : ℤ) = -1 := by
    rw [Pc_neg_one_chi p hp]
    have : (p - 1) / 2 = 2 * ((p - 3) / 4) + 1 := by omega
    rw [this, pow_succ, pow_mul]; norm_num
  have := Pc_twist p (fun x : ZMod p => x ^ 3 + ((0 : ℤ) : ZMod p) * x ^ 2 + (a : ZMod p) * x
      + ((0 : ℤ) : ZMod p)) (fun x : ZMod p => x ^ 3 + ((0 : ℤ) : ZMod p) * x ^ 2 +
      (a : ZMod p) * x + ((0 : ℤ) : ZMod p)) (-1) (-1) (by simp) (fun x => by push_cast; ring)
  beta_reduce at this
  rw [hchi] at this
  linarith

theorem Np_twist_e (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h4 : p % 4 = 3) :
    Np 0 0 0 1 0 p = p + 1 ∧ Np 0 0 0 (-1) 0 p = p + 1 := by
  constructor
  · have := Pc_Np_short 0 1 0 p hp
    rw [Pc_odd_zero p hp h4 1] at this
    omega
  · have := Pc_Np_short 0 (-1) 0 p hp
    rw [Pc_odd_zero p hp h4 (-1)] at this
    omega

end

section
open PowerSeries

theorem Tw_coeff4 (h : ℤ⟦X⟧) (n : ℕ) :
    coeff n (X * expand 4 (by norm_num) h) = if n % 4 = 1 then coeff (n / 4) h else 0 := by
  rcases n with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_expand]
    split_ifs with h1 h2 h2
    · rw [show (m + 1) / 4 = m / 4 by omega]
    · exact absurd h2 (by omega)
    · exact absurd h1 (by omega)
    · rfl

theorem Tw_f32_eq : X * ef 4 ^ 2 * ef 8 ^ 2 = X * expand 4 (by norm_num) (ef 1 ^ 2 * ef 2 ^ 2) := by
  simp only [map_mul, map_pow, Tw_ef_expand', Nat.reduceMul]; ring

theorem Tw_f64_eq : X * ef 8 ^ 8 * (ef 4 ^ 2 * ef 16 ^ 2).invOfUnit 1 =
    X * expand 4 (by norm_num) (rescale (-1 : ℤ) (ef 1 ^ 2 * ef 2 ^ 2)) := by
  refine Tw_div (by simp [Tw_cc]) ?_
  have pre : (ef 1 ^ 2 * ef 4 ^ 2) * rescale (-1 : ℤ) (ef 1 ^ 2 * ef 2 ^ 2) = ef 2 ^ 8 := by
    simp only [map_mul, map_pow, Tw_R_even 2 even_two]
    linear_combination (ef 2 ^ 2 * (rescale (-1 : ℤ) (ef 1) * ef 1 * ef 4 + ef 2 ^ 3)) * Tw_k1
  have := congrArg (expand 4 (by norm_num)) pre
  simpa only [map_mul, map_pow, Tw_ef_expand', Nat.reduceMul] using this

theorem Tw_64_one (n : ℕ) (hn : n % 4 = 1) :
    coeff n (X * ef 8 ^ 8 * (ef 4 ^ 2 * ef 16 ^ 2).invOfUnit 1) =
      (-1) ^ (n / 4) * coeff n (X * ef 4 ^ 2 * ef 8 ^ 2) := by
  rw [Tw_f64_eq, Tw_f32_eq, Tw_coeff4, Tw_coeff4, if_pos hn, if_pos hn, coeff_rescale]

theorem Tw_64_ne_one (n : ℕ) (hn : n % 4 ≠ 1) :
    coeff n (X * ef 8 ^ 8 * (ef 4 ^ 2 * ef 16 ^ 2).invOfUnit 1) = 0 ∧
      coeff n (X * ef 4 ^ 2 * ef 8 ^ 2) = 0 := by
  rw [Tw_f64_eq, Tw_f32_eq, Tw_coeff4, Tw_coeff4, if_neg hn, if_neg hn]
  exact ⟨rfl, rfl⟩

theorem Np_2 : Np 0 (0) 0 (1) (0) 2 = 3 := rfl

theorem base_eq : etaP [(4, 2), (8, 2)] = X * ef 4 ^ 2 * ef 8 ^ 2 := by
  norm_num [etaP]; ring

theorem main (p : ℕ) [hp : Fact p.Prime] :
    (Np 0 (0) 0 (1) (0) p : ℤ) = p + 1 - coeff p (X * ef 8 ^ 8 * (ef 4 ^ 2 * ef 16 ^ 2).invOfUnit 1) := by
  rcases hp.out.eq_two_or_odd with h2 | h2
  · subst h2; rw [(Tw_64_ne_one 2 (by norm_num)).1, Np_2]; norm_num
  · have hp2 : p ≠ 2 := by omega
    by_cases h4 : p % 4 = 1
    · have h1 := Np_twist_d p hp2 h4
      have h3 := Curve32.main p
      rw [base_eq] at h3
      rw [Tw_64_one p h4, show p / 4 = (p - 1) / 4 by omega]
      linear_combination h1 + (-1 : ℤ) ^ ((p - 1) / 4) * h3
    · rw [(Tw_64_ne_one p h4).1, (Np_twist_e p hp2 (by omega)).1]
      push_cast; ring

end

section
open PowerSeries

theorem eta_eq : etaQuotient E64.eta = X * ef 8 ^ 8 * (ef 4 ^ 2 * ef 16 ^ 2).invOfUnit 1 := by
  rw [etaQuotient_eq (s := 1) (N := ef 8 ^ 8) (D := ef 4 ^ 2 * ef 16 ^ 2)
    (by norm_num [E64]) (by simp [etaNum, E64]) (by simp [etaDen, E64])]
  ring

/-- `#E(𝔽_p) = p + 1 - a_p` for `y² = x³ + x` and `η(8τ)⁸ / (η(4τ)²η(16τ)²)`. -/
theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    (pointCount E64.curve p : ℤ) = p + 1 - coeff p (etaQuotient E64.eta) := by
  rw [show E64.curve = ⟨0, 0, 0, 1, 0⟩ from rfl, pointCount_eq_Np, eta_eq]
  exact main p

end

end EtaCurves.Curve64
