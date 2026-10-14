import EtaCurves.Assembly
import EtaCurves.CoefficientBound
import EtaCurves.Curve20.Certificate
import EtaCurves.PowerSeries.Cartier
import EtaCurves.Torsion

/-!
# Conductor 20

`#E(𝔽_p) = p + 1 - a_p` for `y² = x³ + x² - x`. The proof combines the Cartier congruence, a torsion
congruence and the coefficient bound.
-/

namespace EtaCurves.Curve20

section
open PowerSeries
open UpperHalfPlane Complex Filter Topology
open scoped Real MatrixGroups Manifold

theorem bound20 (n : ℕ) (hn : 1 ≤ n) : |coeff n (etaP [(2,2),(10,2)])| < 2 * (n : ℤ) := by
  have h := Bd_main [(2,2),(10,2)] (by simp) ⟨1, rfl⟩ 400 1.95 2
    (fun y => by simp; ring) (by norm_num) (by norm_num)
    (le_trans Bd_num (by norm_num)) (by norm_num) n hn
  exact_mod_cast h

end

section
open WeierstrassCurve WeierstrassCurve.Affine

theorem To_Δ20 (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) : (To_W 0 1 0 (-1) 0 p).Δ ≠ 0 := by
  have : (To_W 0 1 0 (-1) 0 p).Δ = ((2 ^ 4 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 : ℕ) : ZMod p) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, To_W]
    push_cast; ring
  rw [this]
  refine To_ne _ _ _ _ ?_
  rintro (rfl | rfl | rfl | rfl) <;> norm_num at *

theorem To_three_dvd_20 (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) :
    3 ∣ Np 0 1 0 (-1) 0 p := by
  have hΔ := To_Δ20 p h2 h5
  have h2' := To_two_ne p h2
  have h11 : (1 : ZMod p) ≠ -1 := fun h => h2' (by linear_combination h)
  have i2 : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2'
  have hP : (To_W 0 1 0 (-1) 0 p).toAffine.Nonsingular 1 1 :=
    (To_nonsingular hΔ 1 1).mpr (by push_cast; ring)
  refine To_three_dvd hΔ (Point.some 1 1 hP) ?_ (Point.some_ne_zero hP)
  rw [Point.add_self_of_Y_ne, Point.neg_some]
  · apply To_some_eq
    · simp [Affine.addX, Affine.slope, Affine.negY, To_W, h11]
      linear_combination (8 * 2⁻¹ + 4 : ZMod p) * i2
    · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY, To_W, h11]
      right; linear_combination (8 * 2⁻¹ + 4 : ZMod p) * i2
  · simp [Affine.negY, To_W, h11]

end

section
open PowerSeries

theorem Np_2 : Np (0) (1) (0) (-1) (0) 2 = 3 := rfl

theorem Np_3 : Np (0) (1) (0) (-1) (0) 3 = 6 := rfl

theorem Np_5 : Np (0) (1) (0) (-1) (0) 5 = 7 := rfl

theorem Np_7 : Np (0) (1) (0) (-1) (0) 7 = 6 := rfl

theorem hF : etaP [(2, 2), (10, 2)] ^ 2 = A21 := by
  simp only [A21]; norm_num [etaP]; ring

theorem cp_mod (p : ℕ) [Fact p.Prime] (h7 : 7 < p) :
    ((coeff p (etaP [(2, 2), (10, 2)]) : ℤ) : ZMod p) = hasseC (4) (-2) (0) p := by
  have h0 := Q_zero
  simp only [A27, A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41, A42, A43, A44, A45] at h0
  refine cart_app p (by omega) A23 A22 (etaP [(2, 2), (10, 2)]) 2 (4) (-2) (0)
    (As_H A23 A22 (etaP [(2, 2), (10, 2)]) A21 A25 A26 _ 2 (4) (-2) (0) hF rfl rfl
      (by push_cast at h0 ⊢; linear_combination h0))
    (As_ne_list p [2] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inl (by norm_num)))
    (E1_ι_ne_zero p _ 4 (by rw [A22_c4]; exact As_ne_list p [2, 2] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inl (by norm_num))))
    (E1_ι_ne_zero p _ 6 (by rw [show PowerSeries.X * derivative ℤ A23 * A22 - A23 * (PowerSeries.X * derivative ℤ A22) = A50 from rfl, A50_c6]; exact As_ne_list p [2, 2, 2] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inr (by norm_num))))
    (by rw [show etaP [(2, 2), (10, 2)] = A53 from rfl, A53_c1])

theorem cG (p : ℕ) (hp : p.Prime) (h7 : 7 < p) : coeff p A66 = p + 1 := by
  rw [A66_l, Int.cast_zero, zero_add]
  refine As_coeffG p hp _ ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl <;> exact As_ndvd p hp (by omega) _ (by norm_num) (by norm_num)

theorem cong0 (p : ℕ) : (3 : ℤ) ∣ coeff p (etaP [(2, 2), (10, 2)]) - coeff p A66 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h0 := K0_zero
  simp only [A149, A150, A151, A152] at h0
  exact_mod_cast As_cong_prime 3 (etaP [(2, 2), (10, 2)]) A66 A148 (by push_cast at h0 ⊢; rw [hF]; linear_combination h0) (by rw [show etaP [(2, 2), (10, 2)] = A53 from rfl, A53_c1]) A66_c1 p

theorem main (p : ℕ) [hp : Fact p.Prime] :
    (Np (0) (1) (0) (-1) (0) p : ℤ) = p + 1 - coeff p (etaP [(2, 2), (10, 2)]) := by
  by_cases h7 : 7 < p
  · have hp2 : p ≠ 2 := by omega
    have hc := cp_mod p h7
    have hN := Np_hasse (0) (1) (0) (-1) (0) p hp2
    norm_num at hN
    have hct : (3 : ℤ) ∣ coeff p (etaP [(2, 2), (10, 2)]) - coeff p A66 := cong0 p
    rw [cG p hp.out h7] at hct
    have hNt : (3 : ℤ) ∣ (Np (0) (1) (0) (-1) (0) p : ℤ) := by exact_mod_cast To_three_dvd_20 p hp2 (by omega)
    refine As_main p _ _ 3 2 (by norm_num) ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) ?_ ?_
      (bound20 p (by omega)) (by unfold Np; omega) (Np_le' _ _ _ _ _ p)
    · rw [hN, hc]
    · have := dvd_add hNt hct
      have e : ((Np (0) (1) (0) (-1) (0) p : ℕ) : ℤ) - ((p : ℤ) + 1 - coeff p (etaP [(2, 2), (10, 2)])) =
          (Np (0) (1) (0) (-1) (0) p : ℤ) + (coeff p (etaP [(2, 2), (10, 2)]) - (p + 1)) := by ring
      rw [e]; exact_mod_cast this
  · rcases As_small p h7 with rfl | rfl | rfl | rfl
    · rw [show etaP [(2, 2), (10, 2)] = A53 from rfl, A53_c2, Np_2]; norm_num
    · rw [show etaP [(2, 2), (10, 2)] = A53 from rfl, A53_c3, Np_3]; norm_num
    · rw [show etaP [(2, 2), (10, 2)] = A53 from rfl, A53_c5, Np_5]; norm_num
    · rw [show etaP [(2, 2), (10, 2)] = A53 from rfl, A53_c7, Np_7]; norm_num

end

section
open PowerSeries

theorem eta_eq : etaQuotient E20.eta = etaP [(2, 2), (10, 2)] := by
  rw [etaQuotient_eq (s := 1) (N := ef 2 ^ 2 * ef 10 ^ 2) (D := 1) (by norm_num [E20])
    (by simp [etaNum, E20]) (by simp [etaDen, E20]), invOfUnit_one_one]
  simp [etaP]

/-- `#E(𝔽_p) = p + 1 - a_p` for `y² = x³ + x² - x` and `η(2τ)²η(10τ)²`. -/
theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    (pointCount E20.curve p : ℤ) = p + 1 - coeff p (etaQuotient E20.eta) := by
  rw [show E20.curve = ⟨0, 1, 0, -1, 0⟩ from rfl, pointCount_eq_Np, eta_eq]
  exact main p

end

end EtaCurves.Curve20
