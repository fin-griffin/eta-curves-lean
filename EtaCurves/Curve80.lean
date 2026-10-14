import EtaCurves.Curve20
import EtaCurves.Twist

/-!
# Conductor 80

`#E(𝔽_p) = p + 1 - a_p` for `y² = x³ - x² - x`. This curve is a quadratic twist of `E20`.
-/

namespace EtaCurves.Curve80

section
open Finset

theorem Np_twist_b (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((Np 0 (-1) 0 (-1) 0 p : ℕ) : ℤ) - p - 1 = (-1) ^ ((p - 1) / 2) * (((Np 0 1 0 (-1) 0 p : ℕ) : ℤ) - p - 1) := by
  rw [Pc_Np_short _ _ _ p hp, Pc_Np_short _ _ _ p hp, ← Pc_neg_one_chi p hp]
  have := Pc_twist p (fun x : ZMod p => x ^ 3 + ((-1 : ℤ) : ZMod p) * x ^ 2 + ((-1 : ℤ) : ZMod p) * x
      + ((0 : ℤ) : ZMod p)) (fun x : ZMod p => x ^ 3 + ((1 : ℤ) : ZMod p) * x ^ 2 +
      ((-1 : ℤ) : ZMod p) * x + ((0 : ℤ) : ZMod p)) (-1) (-1) (by simp) (fun x => by push_cast; ring)
  beta_reduce at this
  rw [this]; ring

end

section
open PowerSeries

theorem Tw_k5 : rescale (-1 : ℤ) (ef 5) * ef 5 * ef 20 = ef 10 ^ 3 := Tw_key_odd 5 ⟨2, rfl⟩

theorem Tw_f20_eq : X * ef 2 ^ 2 * ef 10 ^ 2 = X * expand 2 (by norm_num) (ef 1 ^ 2 * ef 5 ^ 2) := by
  simp only [map_mul, map_pow, Tw_ef_expand', Nat.reduceMul]; ring

theorem Tw_f80_eq : X * ef 4 ^ 6 * ef 20 ^ 6 *
      (ef 2 ^ 2 * ef 8 ^ 2 * ef 10 ^ 2 * ef 40 ^ 2).invOfUnit 1 =
    X * expand 2 (by norm_num) (rescale (-1 : ℤ) (ef 1 ^ 2 * ef 5 ^ 2)) := by
  rw [mul_assoc X]
  refine Tw_div (by simp [Tw_cc]) ?_
  have pre : (ef 1 ^ 2 * ef 4 ^ 2 * ef 5 ^ 2 * ef 20 ^ 2) * rescale (-1 : ℤ) (ef 1 ^ 2 * ef 5 ^ 2) =
      ef 2 ^ 6 * ef 10 ^ 6 := by
    simp only [map_mul, map_pow]
    linear_combination ((rescale (-1 : ℤ) (ef 1) * ef 1 * ef 4 + ef 2 ^ 3) *
        (rescale (-1 : ℤ) (ef 5) * ef 5 * ef 20) ^ 2) * Tw_k1 +
      ((ef 2 ^ 3) ^ 2 * (rescale (-1 : ℤ) (ef 5) * ef 5 * ef 20 + ef 10 ^ 3)) * Tw_k5
  have := congrArg (expand 2 (by norm_num)) pre
  simpa only [map_mul, map_pow, Tw_ef_expand', Nat.reduceMul] using this

theorem Tw_80_odd (n : ℕ) (hn : n % 2 = 1) :
    coeff n (X * ef 4 ^ 6 * ef 20 ^ 6 * (ef 2 ^ 2 * ef 8 ^ 2 * ef 10 ^ 2 * ef 40 ^ 2).invOfUnit 1) =
      (-1) ^ (n / 2) * coeff n (X * ef 2 ^ 2 * ef 10 ^ 2) := by
  rw [Tw_f80_eq, Tw_f20_eq, Tw_coeff2, Tw_coeff2, if_pos hn, if_pos hn, coeff_rescale]

theorem Tw_80_even (n : ℕ) (hn : n % 2 = 0) :
    coeff n (X * ef 4 ^ 6 * ef 20 ^ 6 * (ef 2 ^ 2 * ef 8 ^ 2 * ef 10 ^ 2 * ef 40 ^ 2).invOfUnit 1) = 0 := by
  rw [Tw_f80_eq, Tw_coeff2, if_neg (by omega)]

theorem Np_2 : Np 0 (-1) 0 (-1) (0) 2 = 3 := rfl

theorem base_eq : etaP [(2, 2), (10, 2)] = X * ef 2 ^ 2 * ef 10 ^ 2 := by
  norm_num [etaP]; ring

theorem main (p : ℕ) [hp : Fact p.Prime] :
    (Np 0 (-1) 0 (-1) (0) p : ℤ) = p + 1 - coeff p (X * ef 4 ^ 6 * ef 20 ^ 6 * (ef 2 ^ 2 * ef 8 ^ 2 * ef 10 ^ 2 * ef 40 ^ 2).invOfUnit 1) := by
  rcases hp.out.eq_two_or_odd with h2 | h2
  · subst h2; rw [Tw_80_even 2 rfl, Np_2]; norm_num
  · have hp2 : p ≠ 2 := by omega
    have h1 := Np_twist_b p hp2
    have h3 := Curve20.main p
    rw [base_eq] at h3
    rw [Tw_80_odd p h2, show p / 2 = (p - 1) / 2 by omega]
    linear_combination h1 + (-1 : ℤ) ^ ((p - 1) / 2) * h3

end

section
open PowerSeries

theorem eta_eq : etaQuotient E80.eta = X * ef 4 ^ 6 * ef 20 ^ 6 * (ef 2 ^ 2 * ef 8 ^ 2 * ef 10 ^ 2 * ef 40 ^ 2).invOfUnit 1 := by
  rw [etaQuotient_eq (s := 1) (N := ef 4 ^ 6 * ef 20 ^ 6) (D := ef 2 ^ 2 * ef 8 ^ 2 * ef 10 ^ 2 * ef 40 ^ 2)
    (by norm_num [E80]) (by simp [etaNum, E80]) (by simp [etaDen, E80]; ring)]
  ring

/-- `#E(𝔽_p) = p + 1 - a_p` for `y² = x³ - x² - x` and `η(4τ)⁶η(20τ)⁶ /
(η(2τ)²η(8τ)²η(10τ)²η(40τ)²)`. -/
theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    (pointCount E80.curve p : ℤ) = p + 1 - coeff p (etaQuotient E80.eta) := by
  rw [show E80.curve = ⟨0, -1, 0, -1, 0⟩ from rfl, pointCount_eq_Np, eta_eq]
  exact main p

end

end EtaCurves.Curve80
