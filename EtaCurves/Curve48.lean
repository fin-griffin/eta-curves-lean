import EtaCurves.Curve24
import EtaCurves.Twist

/-!
# Conductor 48

`#E(𝔽_p) = p + 1 - a_p` for `y² = x³ + x² + x`. This curve is a quadratic twist of `E24`.
-/

namespace EtaCurves.Curve48

section
open Finset

theorem Np_twist_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((Np 0 1 0 1 0 p : ℕ) : ℤ) - p - 1 = (-1) ^ ((p - 1) / 2) * (((Np 0 (-1) 0 1 0 p : ℕ) : ℤ) - p - 1) := by
  rw [Pc_Np_short _ _ _ p hp, Pc_Np_short _ _ _ p hp, ← Pc_neg_one_chi p hp]
  have := Pc_twist p (fun x : ZMod p => x ^ 3 + ((1 : ℤ) : ZMod p) * x ^ 2 + ((1 : ℤ) : ZMod p) * x
      + ((0 : ℤ) : ZMod p)) (fun x : ZMod p => x ^ 3 + ((-1 : ℤ) : ZMod p) * x ^ 2 +
      ((1 : ℤ) : ZMod p) * x + ((0 : ℤ) : ZMod p)) (-1) (-1) (by simp) (fun x => by push_cast; ring)
  beta_reduce at this
  rw [this]; ring

end

section
open PowerSeries

theorem Tw_f24_eq : X * ef 2 * ef 4 * ef 6 * ef 12 =
    X * expand 2 (by norm_num) (ef 1 * ef 2 * ef 3 * ef 6) := by
  simp only [map_mul, Tw_ef_expand', Nat.reduceMul]; ring

theorem Tw_f48_eq : X * ef 4 ^ 4 * ef 12 ^ 4 * (ef 2 * ef 6 * ef 8 * ef 24).invOfUnit 1 =
    X * expand 2 (by norm_num) (rescale (-1 : ℤ) (ef 1 * ef 2 * ef 3 * ef 6)) := by
  rw [mul_assoc X]
  refine Tw_div (by simp [Tw_cc]) ?_
  have pre : (ef 1 * ef 3 * ef 4 * ef 12) * rescale (-1 : ℤ) (ef 1 * ef 2 * ef 3 * ef 6) =
      ef 2 ^ 4 * ef 6 ^ 4 := by
    simp only [map_mul, Tw_R_even 2 even_two, Tw_R_even 6 ⟨3, rfl⟩]
    linear_combination (ef 2 * ef 6 * (rescale (-1 : ℤ) (ef 3) * ef 3 * ef 12)) * Tw_k1 +
      (ef 2 * ef 6 * ef 2 ^ 3) * Tw_k3
  have := congrArg (expand 2 (by norm_num)) pre
  simpa only [map_mul, map_pow, Tw_ef_expand', Nat.reduceMul] using this

theorem Tw_48_odd (n : ℕ) (hn : n % 2 = 1) :
    coeff n (X * ef 4 ^ 4 * ef 12 ^ 4 * (ef 2 * ef 6 * ef 8 * ef 24).invOfUnit 1) =
      (-1) ^ (n / 2) * coeff n (X * ef 2 * ef 4 * ef 6 * ef 12) := by
  rw [Tw_f48_eq, Tw_f24_eq, Tw_coeff2, Tw_coeff2, if_pos hn, if_pos hn, coeff_rescale]

theorem Tw_48_even (n : ℕ) (hn : n % 2 = 0) :
    coeff n (X * ef 4 ^ 4 * ef 12 ^ 4 * (ef 2 * ef 6 * ef 8 * ef 24).invOfUnit 1) = 0 := by
  rw [Tw_f48_eq, Tw_coeff2, if_neg (by omega)]

theorem Np_2 : Np 0 (1) 0 (1) (0) 2 = 3 := rfl

theorem base_eq : etaP [(2, 1), (4, 1), (6, 1), (12, 1)] = X * ef 2 * ef 4 * ef 6 * ef 12 := by
  norm_num [etaP]; ring

theorem main (p : ℕ) [hp : Fact p.Prime] :
    (Np 0 (1) 0 (1) (0) p : ℤ) = p + 1 - coeff p (X * ef 4 ^ 4 * ef 12 ^ 4 * (ef 2 * ef 6 * ef 8 * ef 24).invOfUnit 1) := by
  rcases hp.out.eq_two_or_odd with h2 | h2
  · subst h2; rw [Tw_48_even 2 rfl, Np_2]; norm_num
  · have hp2 : p ≠ 2 := by omega
    have h1 := Np_twist_a p hp2
    have h3 := Curve24.main p
    rw [base_eq] at h3
    rw [Tw_48_odd p h2, show p / 2 = (p - 1) / 2 by omega]
    linear_combination h1 + (-1 : ℤ) ^ ((p - 1) / 2) * h3

end

section
open PowerSeries

theorem eta_eq : etaQuotient E48.eta = X * ef 4 ^ 4 * ef 12 ^ 4 * (ef 2 * ef 6 * ef 8 * ef 24).invOfUnit 1 := by
  rw [etaQuotient_eq (s := 1) (N := ef 4 ^ 4 * ef 12 ^ 4) (D := ef 2 * ef 6 * ef 8 * ef 24)
    (by norm_num [E48]) (by simp [etaNum, E48]) (by simp [etaDen, E48]; ring)]
  ring

/-- `#E(𝔽_p) = p + 1 - a_p` for `y² = x³ + x² + x` and `η(4τ)⁴η(12τ)⁴ / (η(2τ)η(6τ)η(8τ)η(24τ))`. -/
theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    (pointCount E48.curve p : ℤ) = p + 1 - coeff p (etaQuotient E48.eta) := by
  rw [show E48.curve = ⟨0, 1, 0, 1, 0⟩ from rfl, pointCount_eq_Np, eta_eq]
  exact main p

end

end EtaCurves.Curve48
