import EtaCurves.Curve36
import EtaCurves.Twist

/-!
# Conductor 144

`#E(𝔽_p) = p + 1 - a_p` for `y² = x³ - 1`. This curve is a quadratic twist of `E36`.
-/

namespace EtaCurves.Curve144

section
open Finset

theorem Np_twist_c (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((Np 0 0 0 0 (-1) p : ℕ) : ℤ) - p - 1 = (-1) ^ ((p - 1) / 2) * (((Np 0 0 0 0 1 p : ℕ) : ℤ) - p - 1) := by
  rw [Pc_Np_short _ _ _ p hp, Pc_Np_short _ _ _ p hp, ← Pc_neg_one_chi p hp]
  have := Pc_twist p (fun x : ZMod p => x ^ 3 + ((0 : ℤ) : ZMod p) * x ^ 2 + ((0 : ℤ) : ZMod p) * x
      + ((-1 : ℤ) : ZMod p)) (fun x : ZMod p => x ^ 3 + ((0 : ℤ) : ZMod p) * x ^ 2 +
      ((0 : ℤ) : ZMod p) * x + ((1 : ℤ) : ZMod p)) (-1) (-1) (by simp) (fun x => by push_cast; ring)
  beta_reduce at this
  rw [this]; ring

end

section
open PowerSeries

theorem Tw_f36_eq : X * ef 6 ^ 4 = X * expand 2 (by norm_num) (ef 3 ^ 4) := by
  simp only [map_pow, Tw_ef_expand', Nat.reduceMul]

theorem Tw_f144_eq : X * ef 12 ^ 12 * (ef 6 ^ 4 * ef 24 ^ 4).invOfUnit 1 =
    X * expand 2 (by norm_num) (rescale (-1 : ℤ) (ef 3 ^ 4)) := by
  refine Tw_div (by simp [Tw_cc]) ?_
  have pre : (ef 3 ^ 4 * ef 12 ^ 4) * rescale (-1 : ℤ) (ef 3 ^ 4) = ef 6 ^ 12 := by
    simp only [map_pow]
    linear_combination ((rescale (-1 : ℤ) (ef 3) * ef 3 * ef 12 + ef 6 ^ 3) *
      ((rescale (-1 : ℤ) (ef 3) * ef 3 * ef 12) ^ 2 + (ef 6 ^ 3) ^ 2)) * Tw_k3
  have := congrArg (expand 2 (by norm_num)) pre
  simpa only [map_mul, map_pow, Tw_ef_expand', Nat.reduceMul] using this

theorem Tw_144_odd (n : ℕ) (hn : n % 2 = 1) :
    coeff n (X * ef 12 ^ 12 * (ef 6 ^ 4 * ef 24 ^ 4).invOfUnit 1) =
      (-1) ^ (n / 2) * coeff n (X * ef 6 ^ 4) := by
  rw [Tw_f144_eq, Tw_f36_eq, Tw_coeff2, Tw_coeff2, if_pos hn, if_pos hn, coeff_rescale]

theorem Tw_144_even (n : ℕ) (hn : n % 2 = 0) :
    coeff n (X * ef 12 ^ 12 * (ef 6 ^ 4 * ef 24 ^ 4).invOfUnit 1) = 0 := by
  rw [Tw_f144_eq, Tw_coeff2, if_neg (by omega)]

theorem Np_2 : Np 0 (0) 0 (0) (-1) 2 = 3 := rfl

theorem base_eq : etaP [(6, 4)] = X * ef 6 ^ 4 := by
  norm_num [etaP]
  try ring

theorem main (p : ℕ) [hp : Fact p.Prime] :
    (Np 0 (0) 0 (0) (-1) p : ℤ) = p + 1 - coeff p (X * ef 12 ^ 12 * (ef 6 ^ 4 * ef 24 ^ 4).invOfUnit 1) := by
  rcases hp.out.eq_two_or_odd with h2 | h2
  · subst h2; rw [Tw_144_even 2 rfl, Np_2]; norm_num
  · have hp2 : p ≠ 2 := by omega
    have h1 := Np_twist_c p hp2
    have h3 := Curve36.main p
    rw [base_eq] at h3
    rw [Tw_144_odd p h2, show p / 2 = (p - 1) / 2 by omega]
    linear_combination h1 + (-1 : ℤ) ^ ((p - 1) / 2) * h3

end

section
open PowerSeries

theorem eta_eq : etaQuotient E144.eta = X * ef 12 ^ 12 * (ef 6 ^ 4 * ef 24 ^ 4).invOfUnit 1 := by
  rw [etaQuotient_eq (s := 1) (N := ef 12 ^ 12) (D := ef 6 ^ 4 * ef 24 ^ 4)
    (by norm_num [E144]) (by simp [etaNum, E144]) (by simp [etaDen, E144])]
  ring

/-- `#E(𝔽_p) = p + 1 - a_p` for `y² = x³ - 1` and `η(12τ)¹² / (η(6τ)⁴η(24τ)⁴)`. -/
theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    (pointCount E144.curve p : ℤ) = p + 1 - coeff p (etaQuotient E144.eta) := by
  rw [show E144.curve = ⟨0, 0, 0, 0, -1⟩ from rfl, pointCount_eq_Np, eta_eq]
  exact main p

end

end EtaCurves.Curve144
