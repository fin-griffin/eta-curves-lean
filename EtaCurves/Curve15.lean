import EtaCurves.Assembly
import EtaCurves.CoefficientBound
import EtaCurves.Curve15.Certificate
import EtaCurves.PowerSeries.Cartier
import EtaCurves.Torsion

/-!
# Conductor 15

`#E(𝔽_p) = p + 1 - a_p` for `y² + xy + y = x³ + x²`. The proof combines the Cartier congruence, a
torsion congruence and the coefficient bound.
-/

namespace EtaCurves.Curve15

section
open PowerSeries
open UpperHalfPlane Complex Filter Topology
open scoped Real MatrixGroups Manifold

theorem bound15 (n : ℕ) (hn : 1 ≤ n) : |coeff n (etaP [(1,1),(3,1),(5,1),(15,1)])| < 3 * (n : ℤ) := by
  have h := Bd_main [(1,1),(3,1),(5,1),(15,1)] (by simp) ⟨1, rfl⟩ 225 2.5 3
    (fun y => by simp; ring) (by norm_num) (by norm_num)
    (le_trans Bd_num (by norm_num)) (by norm_num) n hn
  exact_mod_cast h

end

section
open WeierstrassCurve WeierstrassCurve.Affine

theorem To_Δ15 (p : ℕ) [Fact p.Prime] (h3 : p ≠ 3) (h5 : p ≠ 5) : (To_W 1 1 1 0 0 p).Δ ≠ 0 := by
  have : (To_W 1 1 1 0 0 p).Δ = -((2 ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 : ℕ) : ZMod p) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, To_W]
    push_cast; ring
  rw [this, neg_ne_zero]
  refine To_ne _ _ _ _ ?_
  rintro (rfl | rfl | rfl | rfl) <;> norm_num at *

theorem To_four_dvd_15 (p : ℕ) [Fact p.Prime] (h3 : p ≠ 3) (h5 : p ≠ 5) :
    4 ∣ Np 1 1 1 0 0 p := by
  have hΔ := To_Δ15 p h3 h5
  have hP : (To_W 1 1 1 0 0 p).toAffine.Nonsingular 0 0 :=
    (To_nonsingular hΔ 0 0).mpr (by push_cast; ring)
  have hQ : (To_W 1 1 1 0 0 p).toAffine.Nonsingular (-1) 0 :=
    (To_nonsingular hΔ (-1) 0).mpr (by push_cast; ring)
  refine To_dvd_four hΔ (Point.some 0 0 hP) (Point.some (-1) 0 hQ) ?_
    (Point.add_self_of_Y_eq (by simp [Affine.negY, To_W])) (Point.some_ne_zero hQ)
  rw [Point.add_self_of_Y_ne]
  · apply To_some_eq
    · simp [Affine.addX, Affine.slope, Affine.negY, To_W]
    · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY, To_W]
  · simp [Affine.negY, To_W]

end

section
open PowerSeries

theorem Np_2 : Np (1) (1) (1) (0) (0) 2 = 4 := rfl

theorem Np_3 : Np (1) (1) (1) (0) (0) 3 = 5 := rfl

theorem Np_5 : Np (1) (1) (1) (0) (0) 5 = 5 := rfl

theorem Np_7 : Np (1) (1) (1) (0) (0) 7 = 8 := rfl

theorem Np_11 : Np (1) (1) (1) (0) (0) 11 = 16 := rfl

theorem Np_13 : Np (1) (1) (1) (0) (0) 13 = 16 := rfl

theorem hF : etaP [(1, 1), (3, 1), (5, 1), (15, 1)] ^ 2 = A21 := by
  simp only [A21]; norm_num [etaP]; ring

theorem cp_mod (p : ℕ) [Fact p.Prime] (h7 : 13 < p) :
    ((coeff p (etaP [(1, 1), (3, 1), (5, 1), (15, 1)]) : ℤ) : ZMod p) = hasseC (5) (1) (1) p := by
  have h0 := Q_zero
  simp only [A75, A76, A77, A78, A79, A80, A81, A82, A83, A84, A85, A86, A87, A88, A89, A90, A91, A92, A93, A94, A95] at h0
  refine cart_app p (by omega) A49 A71 (etaP [(1, 1), (3, 1), (5, 1), (15, 1)]) 4 (5) (1) (1)
    (As_H A49 A71 (etaP [(1, 1), (3, 1), (5, 1), (15, 1)]) A21 A73 A74 _ 4 (5) (1) (1) hF rfl rfl
      (by push_cast at h0 ⊢; linear_combination h0))
    (As_ne_list p [2, 2] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inl (by norm_num)))
    (E1_ι_ne_zero p _ 2 (by rw [A71_c2]; exact As_ne_list p [2, 2, 2, 2, 2, 2, 13] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inr (by norm_num))))
    (E1_ι_ne_zero p _ 2 (by rw [show PowerSeries.X * derivative ℤ A49 * A71 - A49 * (PowerSeries.X * derivative ℤ A71) = A100 from rfl, A100_c2]; exact As_ne_list p [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inr (by norm_num))))
    (by rw [show etaP [(1, 1), (3, 1), (5, 1), (15, 1)] = A105 from rfl, A105_c1])

theorem cG (p : ℕ) (hp : p.Prime) (h7 : 13 < p) : coeff p A114 = p + 1 := by
  rw [A114_l, Int.cast_zero, zero_add]
  refine As_coeffG p hp _ ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl <;> exact As_ndvd p hp (by omega) _ (by norm_num) (by norm_num)

theorem cong0 (p : ℕ) : (4 : ℤ) ∣ coeff p (etaP [(1, 1), (3, 1), (5, 1), (15, 1)]) - coeff p A114 := by
  have h0 := K0_zero
  simp only [A151, A152, A153, A154] at h0
  exact_mod_cast As_cong_four (etaP [(1, 1), (3, 1), (5, 1), (15, 1)]) A114 A150 (by push_cast at h0 ⊢; rw [hF]; linear_combination h0) (by rw [show etaP [(1, 1), (3, 1), (5, 1), (15, 1)] = A105 from rfl, A105_c1]) A114_c1 p

theorem main (p : ℕ) [hp : Fact p.Prime] :
    (Np (1) (1) (1) (0) (0) p : ℤ) = p + 1 - coeff p (etaP [(1, 1), (3, 1), (5, 1), (15, 1)]) := by
  by_cases h7 : 13 < p
  · have hp2 : p ≠ 2 := by omega
    have hc := cp_mod p h7
    have hN := Np_hasse (1) (1) (1) (0) (0) p hp2
    norm_num at hN
    have hct : (4 : ℤ) ∣ coeff p (etaP [(1, 1), (3, 1), (5, 1), (15, 1)]) - coeff p A114 := cong0 p
    rw [cG p hp.out h7] at hct
    have hNt : (4 : ℤ) ∣ (Np (1) (1) (1) (0) (0) p : ℤ) := by exact_mod_cast To_four_dvd_15 p (by omega) (by omega)
    refine As_main p _ _ 4 3 (by norm_num) ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) ?_ ?_
      (bound15 p (by omega)) (by unfold Np; omega) (Np_le' _ _ _ _ _ p)
    · rw [hN, hc]
    · have := dvd_add hNt hct
      have e : ((Np (1) (1) (1) (0) (0) p : ℕ) : ℤ) - ((p : ℤ) + 1 - coeff p (etaP [(1, 1), (3, 1), (5, 1), (15, 1)])) =
          (Np (1) (1) (1) (0) (0) p : ℤ) + (coeff p (etaP [(1, 1), (3, 1), (5, 1), (15, 1)]) - (p + 1)) := by ring
      rw [e]; exact_mod_cast this
  · rcases As_small13 p h7 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show etaP [(1, 1), (3, 1), (5, 1), (15, 1)] = A105 from rfl, A105_c2, Np_2]; norm_num
    · rw [show etaP [(1, 1), (3, 1), (5, 1), (15, 1)] = A105 from rfl, A105_c3, Np_3]; norm_num
    · rw [show etaP [(1, 1), (3, 1), (5, 1), (15, 1)] = A105 from rfl, A105_c5, Np_5]; norm_num
    · rw [show etaP [(1, 1), (3, 1), (5, 1), (15, 1)] = A105 from rfl, A105_c7, Np_7]; norm_num
    · rw [show etaP [(1, 1), (3, 1), (5, 1), (15, 1)] = A105 from rfl, A105_c11, Np_11]; norm_num
    · rw [show etaP [(1, 1), (3, 1), (5, 1), (15, 1)] = A105 from rfl, A105_c13, Np_13]; norm_num

end

section
open PowerSeries

theorem eta_eq : etaQuotient E15.eta = etaP [(1, 1), (3, 1), (5, 1), (15, 1)] := by
  rw [etaQuotient_eq (s := 1) (N := ef 1 * ef 3 * ef 5 * ef 15) (D := 1) (by norm_num [E15])
    (by simp [etaNum, E15]; ring) (by simp [etaDen, E15]), invOfUnit_one_one]
  simp [etaP]; ring

/-- `#E(𝔽_p) = p + 1 - a_p` for `y² + xy + y = x³ + x²` and `η(τ)η(3τ)η(5τ)η(15τ)`. -/
theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    (pointCount E15.curve p : ℤ) = p + 1 - coeff p (etaQuotient E15.eta) := by
  rw [show E15.curve = ⟨1, 1, 1, 0, 0⟩ from rfl, pointCount_eq_Np, eta_eq]
  exact main p

end

end EtaCurves.Curve15
