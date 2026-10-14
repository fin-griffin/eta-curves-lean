import Mathlib

/-!
# Statement

Martin and Ono found the twelve elliptic curves over `ℚ` whose newform is an eta quotient. This file
defines these curves, their eta quotients and their point counts over `𝔽_p`.
-/

open PowerSeries

namespace EtaCurves

/-- `∏ (1 - q^{dn})`, so that `η(dτ) = q^{d/24} etaFactor d`. -/
noncomputable def etaFactor (d : ℕ+) : ℤ⟦X⟧ :=
  expand d d.ne_zero (pentagonalSeries ℤ)

theorem constantCoeff_etaFactor (d : ℕ+) : constantCoeff (etaFactor d) = 1 := by
  rw [etaFactor, constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply]
  simpa [pentagonal] using coeff_pentagonalSeries_pentagonal ℤ 0

/-- `etaFactor d` as a unit, so that it has negative powers. -/
noncomputable def etaFactorUnit (d : ℕ+) : ℤ⟦X⟧ˣ where
  val := etaFactor d
  inv := (etaFactor d).invOfUnit 1
  val_inv := mul_invOfUnit _ _ (by rw [constantCoeff_etaFactor, Units.val_one])
  inv_val := by rw [mul_comm]; exact mul_invOfUnit _ _ (by rw [constantCoeff_etaFactor, Units.val_one])

/-- The `q`-expansion `q^{(∑ d r_d)/24} ∏ etaFactor d ^ r_d` of the eta quotient `∏ η(dτ)^{r_d}`,
given by the pairs `(d, r_d)`. -/
noncomputable def etaQuotient (r : List (ℕ+ × ℤ)) : ℤ⟦X⟧ :=
  X ^ ((r.map fun x => (x.1 : ℤ) * x.2).sum / 24).toNat * ↑(r.map fun x => etaFactorUnit x.1 ^ x.2).prod

/-- The number of points of `E` over `𝔽_p`, with the point at infinity. At a bad prime the count
includes the singular point. -/
noncomputable def pointCount (E : WeierstrassCurve ℤ) (p : ℕ) : ℕ :=
  Nat.card {xy : ZMod p × ZMod p //
    (E.map (Int.castRingHom (ZMod p))).toAffine.Equation xy.1 xy.2} + 1

/-- An elliptic curve over `ℚ` with an integral Weierstrass model and an eta quotient. -/
structure EtaCurve where
  /-- The conductor of the curve, which is also the level of the eta quotient. -/
  conductor : ℕ
  /-- A Weierstrass model `y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆`. -/
  curve : WeierstrassCurve ℤ
  /-- The eta quotient, as the list of pairs `(d, r_d)` in `∏ η(dτ)^{r_d}`. -/
  eta : List (ℕ+ × ℤ)

/-- `y² + y = x³ - x²` and `η(τ)²η(11τ)²`. -/
def E11 : EtaCurve := ⟨11, ⟨0, -1, 1, 0, 0⟩, [(1, 2), (11, 2)]⟩
/-- `y² + xy + y = x³ - x` and `η(τ)η(2τ)η(7τ)η(14τ)`. -/
def E14 : EtaCurve := ⟨14, ⟨1, 0, 1, -1, 0⟩, [(1, 1), (2, 1), (7, 1), (14, 1)]⟩
/-- `y² + xy + y = x³ + x²` and `η(τ)η(3τ)η(5τ)η(15τ)`. -/
def E15 : EtaCurve := ⟨15, ⟨1, 1, 1, 0, 0⟩, [(1, 1), (3, 1), (5, 1), (15, 1)]⟩
/-- `y² = x³ + x² - x` and `η(2τ)²η(10τ)²`. -/
def E20 : EtaCurve := ⟨20, ⟨0, 1, 0, -1, 0⟩, [(2, 2), (10, 2)]⟩
/-- `y² = x³ - x² + x` and `η(2τ)η(4τ)η(6τ)η(12τ)`. -/
def E24 : EtaCurve := ⟨24, ⟨0, -1, 0, 1, 0⟩, [(2, 1), (4, 1), (6, 1), (12, 1)]⟩
/-- `y² + y = x³` and `η(3τ)²η(9τ)²`. -/
def E27 : EtaCurve := ⟨27, ⟨0, 0, 1, 0, 0⟩, [(3, 2), (9, 2)]⟩
/-- `y² = x³ - x` and `η(4τ)²η(8τ)²`. -/
def E32 : EtaCurve := ⟨32, ⟨0, 0, 0, -1, 0⟩, [(4, 2), (8, 2)]⟩
/-- `y² = x³ + 1` and `η(6τ)⁴`. -/
def E36 : EtaCurve := ⟨36, ⟨0, 0, 0, 0, 1⟩, [(6, 4)]⟩
/-- `y² = x³ + x² + x` and `η(4τ)⁴η(12τ)⁴ / (η(2τ)η(6τ)η(8τ)η(24τ))`. -/
def E48 : EtaCurve :=
  ⟨48, ⟨0, 1, 0, 1, 0⟩, [(2, -1), (4, 4), (6, -1), (8, -1), (12, 4), (24, -1)]⟩
/-- `y² = x³ + x` and `η(8τ)⁸ / (η(4τ)²η(16τ)²)`. -/
def E64 : EtaCurve := ⟨64, ⟨0, 0, 0, 1, 0⟩, [(4, -2), (8, 8), (16, -2)]⟩
/-- `y² = x³ - x² - x` and `η(4τ)⁶η(20τ)⁶ / (η(2τ)²η(8τ)²η(10τ)²η(40τ)²)`. -/
def E80 : EtaCurve :=
  ⟨80, ⟨0, -1, 0, -1, 0⟩, [(2, -2), (4, 6), (8, -2), (10, -2), (20, 6), (40, -2)]⟩
/-- `y² = x³ - 1` and `η(12τ)¹² / (η(6τ)⁴η(24τ)⁴)`. -/
def E144 : EtaCurve := ⟨144, ⟨0, 0, 0, 0, -1⟩, [(6, -4), (12, 12), (24, -4)]⟩

/-- The twelve elliptic curves over `ℚ` whose newform is an eta quotient (Martin and Ono,
*Eta-quotients and elliptic curves*, Proc. AMS 125 (1997)). -/
def martinOno : List EtaCurve :=
  [E11, E14, E15, E20, E24, E27, E32, E36, E48, E64, E80, E144]

end EtaCurves
