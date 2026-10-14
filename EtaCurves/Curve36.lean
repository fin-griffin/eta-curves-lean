import EtaCurves.Assembly
import EtaCurves.CoefficientBound
import EtaCurves.Curve36.Certificate
import EtaCurves.PowerSeries.Cartier
import EtaCurves.Torsion

/-!
# Conductor 36

`#E(𝔽_p) = p + 1 - a_p` for `y² = x³ + 1`. The proof combines the Cartier congruence, a torsion
congruence and the coefficient bound.
-/

namespace EtaCurves.Curve36

section
open PowerSeries
open UpperHalfPlane Complex Filter Topology
open scoped Real MatrixGroups Manifold

theorem bound36 (n : ℕ) (hn : 1 ≤ n) : |coeff n (etaP [(6,4)])| < 2 * (n : ℤ) := by
  have h := Bd_main [(6,4)] (by simp) ⟨1, rfl⟩ 1296 1.9 2
    (fun y => by simp; ring) (by norm_num) (by norm_num)
    (le_trans Bd_num (by norm_num)) (by norm_num) n hn
  exact_mod_cast h

end

section
open WeierstrassCurve WeierstrassCurve.Affine

theorem To_Δ36 (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) : (To_W 0 0 0 0 1 p).Δ ≠ 0 := by
  have : (To_W 0 0 0 0 1 p).Δ = -((2 ^ 4 * 3 ^ 3 * 5 ^ 0 * 7 ^ 0 : ℕ) : ZMod p) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, To_W]
    push_cast; ring
  rw [this, neg_ne_zero]
  refine To_ne _ _ _ _ ?_
  rintro (rfl | rfl | rfl | rfl) <;> norm_num at *

theorem To_three_dvd_36 (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) :
    3 ∣ Np 0 0 0 0 1 p := by
  have hΔ := To_Δ36 p h2 h3
  have h2' := To_two_ne p h2
  have h11 : (1 : ZMod p) ≠ -1 := fun h => h2' (by linear_combination h)
  have i2 : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2'
  have hP : (To_W 0 0 0 0 1 p).toAffine.Nonsingular 0 1 :=
    (To_nonsingular hΔ 0 1).mpr (by push_cast; ring)
  refine To_three_dvd hΔ (Point.some 0 1 hP) ?_ (Point.some_ne_zero hP)
  rw [Point.add_self_of_Y_ne, Point.neg_some]
  · apply To_some_eq
    · simp [Affine.addX, Affine.slope, Affine.negY, To_W]
    · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY, To_W]
  · simp [Affine.negY, To_W, h11]

end

section
open PowerSeries

theorem Np_2 : Np (0) (0) (0) (0) (1) 2 = 3 := rfl

theorem Np_3 : Np (0) (0) (0) (0) (1) 3 = 4 := rfl

theorem Np_5 : Np (0) (0) (0) (0) (1) 5 = 6 := rfl

theorem Np_7 : Np (0) (0) (0) (0) (1) 7 = 12 := rfl

theorem hF : etaP [(6, 4)] ^ 2 = A70 := by
  simp only [A70]; norm_num [etaP]; ring

theorem cp_mod (p : ℕ) [Fact p.Prime] (h7 : 7 < p) :
    ((coeff p (etaP [(6, 4)]) : ℤ) : ZMod p) = hasseC (0) (0) (4) p := by
  have h0 := Q_zero
  simp only [A74, A75, A76, A77, A78, A79, A80, A81, A82, A83, A84, A85, A86, A87, A88] at h0
  refine cart_app p (by omega) A61 A66 (etaP [(6, 4)]) 1 (0) (0) (4)
    (As_H A61 A66 (etaP [(6, 4)]) A70 A72 A73 _ 1 (0) (0) (4) hF rfl rfl
      (by push_cast at h0 ⊢; linear_combination h0))
    (As_ne_list p [] (by simp) _ (Or.inl (by norm_num)))
    (E1_ι_ne_zero p _ 2 (by rw [A66_c2]; exact As_ne_list p [3] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inr (by norm_num))))
    (E1_ι_ne_zero p _ 2 (by rw [show PowerSeries.X * derivative ℤ A61 * A66 - A61 * (PowerSeries.X * derivative ℤ A66) = A93 from rfl, A93_c2]; exact As_ne_list p [2, 3, 3] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inr (by norm_num))))
    (by rw [show etaP [(6, 4)] = A6 from rfl, A6_c1])

theorem cG (p : ℕ) (hp : p.Prime) (h7 : 7 < p) : coeff p A104 = p + 1 := by
  rw [A104_l, Int.cast_zero, zero_add]
  refine As_coeffG p hp _ ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> exact As_ndvd p hp (by omega) _ (by norm_num) (by norm_num)

theorem cong0 (p : ℕ) : (3 : ℤ) ∣ coeff p (etaP [(6, 4)]) - coeff p A104 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h0 := K0_zero
  simp only [A266, A267, A268, A269] at h0
  exact_mod_cast As_cong_prime 3 (etaP [(6, 4)]) A104 A265 (by push_cast at h0 ⊢; rw [hF]; linear_combination h0) (by rw [show etaP [(6, 4)] = A6 from rfl, A6_c1]) A104_c1 p

theorem main (p : ℕ) [hp : Fact p.Prime] :
    (Np (0) (0) (0) (0) (1) p : ℤ) = p + 1 - coeff p (etaP [(6, 4)]) := by
  by_cases h7 : 7 < p
  · have hp2 : p ≠ 2 := by omega
    have hc := cp_mod p h7
    have hN := Np_hasse (0) (0) (0) (0) (1) p hp2
    norm_num at hN
    have hct : (3 : ℤ) ∣ coeff p (etaP [(6, 4)]) - coeff p A104 := cong0 p
    rw [cG p hp.out h7] at hct
    have hNt : (3 : ℤ) ∣ (Np (0) (0) (0) (0) (1) p : ℤ) := by exact_mod_cast To_three_dvd_36 p hp2 (by omega)
    refine As_main p _ _ 3 2 (by norm_num) ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) ?_ ?_
      (bound36 p (by omega)) (by unfold Np; omega) (Np_le' _ _ _ _ _ p)
    · rw [hN, hc]
    · have := dvd_add hNt hct
      have e : ((Np (0) (0) (0) (0) (1) p : ℕ) : ℤ) - ((p : ℤ) + 1 - coeff p (etaP [(6, 4)])) =
          (Np (0) (0) (0) (0) (1) p : ℤ) + (coeff p (etaP [(6, 4)]) - (p + 1)) := by ring
      rw [e]; exact_mod_cast this
  · rcases As_small p h7 with rfl | rfl | rfl | rfl
    · rw [show etaP [(6, 4)] = A6 from rfl, A6_c2, Np_2]; norm_num
    · rw [show etaP [(6, 4)] = A6 from rfl, A6_c3, Np_3]; norm_num
    · rw [show etaP [(6, 4)] = A6 from rfl, A6_c5, Np_5]; norm_num
    · rw [show etaP [(6, 4)] = A6 from rfl, A6_c7, Np_7]; norm_num

end

section
open PowerSeries

theorem eta_eq : etaQuotient E36.eta = etaP [(6, 4)] := by
  rw [etaQuotient_eq (s := 1) (N := ef 6 ^ 4) (D := 1) (by norm_num [E36])
    (by simp [etaNum, E36]) (by simp [etaDen, E36]), invOfUnit_one_one]
  simp [etaP]

/-- `#E(𝔽_p) = p + 1 - a_p` for `y² = x³ + 1` and `η(6τ)⁴`. -/
theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    (pointCount E36.curve p : ℤ) = p + 1 - coeff p (etaQuotient E36.eta) := by
  rw [show E36.curve = ⟨0, 0, 0, 0, 1⟩ from rfl, pointCount_eq_Np, eta_eq]
  exact main p

end

end EtaCurves.Curve36
