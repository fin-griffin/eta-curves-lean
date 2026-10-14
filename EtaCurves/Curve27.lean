import EtaCurves.Assembly
import EtaCurves.CoefficientBound
import EtaCurves.Curve27.Certificate
import EtaCurves.PowerSeries.Cartier
import EtaCurves.Torsion

/-!
# Conductor 27

`#E(𝔽_p) = p + 1 - a_p` for `y² + y = x³`. The proof combines the Cartier congruence, a torsion
congruence and the coefficient bound.
-/

namespace EtaCurves.Curve27

section
open PowerSeries
open UpperHalfPlane Complex Filter Topology
open scoped Real MatrixGroups Manifold

theorem bound27 (n : ℕ) (hn : 1 ≤ n) : |coeff n (etaP [(3,2),(9,2)])| < 2 * (n : ℤ) := by
  have h := Bd_main [(3,2),(9,2)] (by simp) ⟨1, rfl⟩ 729 1.9 2
    (fun y => by simp; ring) (by norm_num) (by norm_num)
    (le_trans Bd_num (by norm_num)) (by norm_num) n hn
  exact_mod_cast h

end

section
open WeierstrassCurve WeierstrassCurve.Affine

theorem To_Δ27 (p : ℕ) [Fact p.Prime] (h3 : p ≠ 3) : (To_W 0 0 1 0 0 p).Δ ≠ 0 := by
  have : (To_W 0 0 1 0 0 p).Δ = -((2 ^ 0 * 3 ^ 3 * 5 ^ 0 * 7 ^ 0 : ℕ) : ZMod p) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, To_W]
    push_cast; ring
  rw [this, neg_ne_zero]
  refine To_ne _ _ _ _ ?_
  rintro (rfl | rfl | rfl | rfl) <;> norm_num at *

theorem To_three_dvd_27 (p : ℕ) [Fact p.Prime] (h3 : p ≠ 3) :
    3 ∣ Np 0 0 1 0 0 p := by
  have hΔ := To_Δ27 p h3
  have hP : (To_W 0 0 1 0 0 p).toAffine.Nonsingular 0 0 :=
    (To_nonsingular hΔ 0 0).mpr (by push_cast; ring)
  refine To_three_dvd hΔ (Point.some 0 0 hP) ?_ (Point.some_ne_zero hP)
  rw [Point.add_self_of_Y_ne, Point.neg_some]
  · apply To_some_eq
    · simp [Affine.addX, Affine.slope, Affine.negY, To_W]
    · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY, To_W]
  · simp [Affine.negY, To_W]

end

section
open PowerSeries

theorem As_cong_cube3 (f G S : ℤ⟦X⟧) (h : f ^ 3 - G ^ 3 = 3 * S) (n : ℕ) :
    (3 : ℤ) ∣ coeff n f - coeff n G := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := As_dvd_of_map (q := 3) (f := f) (G := G) ?_ n
  · exact_mod_cast this
  set φ := PowerSeries.map (Int.castRingHom (ZMod 3))
  have h' := congrArg φ h
  rw [map_mul, map_sub, map_pow, map_pow, show (3 : ℤ⟦X⟧) = ((3 : ℕ) : ℤ⟦X⟧) by norm_num,
    map_natCast, As_castq, zero_mul] at h'
  have h3 : (3 : (ZMod 3)⟦X⟧) = 0 := by
    rw [show (3 : (ZMod 3)⟦X⟧) = ((3 : ℕ) : (ZMod 3)⟦X⟧) by norm_num, As_castq]
  have : (φ f - φ G) ^ 3 = 0 := by
    linear_combination h' + (-(φ f) ^ 2 * φ G + φ f * φ G ^ 2) * h3
  exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)

theorem Np_2 : Np (0) (0) (1) (0) (0) 2 = 3 := rfl

theorem Np_3 : Np (0) (0) (1) (0) (0) 3 = 4 := rfl

theorem Np_5 : Np (0) (0) (1) (0) (0) 5 = 6 := rfl

theorem Np_7 : Np (0) (0) (1) (0) (0) 7 = 9 := rfl

theorem hF3 : etaP [(3, 2), (9, 2)] ^ 3 = A82 := by
  simp only [A82]; norm_num [etaP]; ring

theorem hF : etaP [(3, 2), (9, 2)] ^ 2 = A23 := by
  simp only [A23]; norm_num [etaP]; ring

theorem cp_mod (p : ℕ) [Fact p.Prime] (h7 : 7 < p) :
    ((coeff p (etaP [(3, 2), (9, 2)]) : ℤ) : ZMod p) = hasseC (0) (0) (1) p := by
  have h0 := Q_zero
  simp only [A28, A29, A30, A31, A32, A33, A34, A35, A36, A37, A38, A39, A40, A41] at h0
  refine cart_app p (by omega) A12 A24 (etaP [(3, 2), (9, 2)]) 3 (0) (0) (1)
    (As_H A12 A24 (etaP [(3, 2), (9, 2)]) A23 A26 A27 _ 3 (0) (0) (1) hF rfl rfl
      (by push_cast at h0 ⊢; linear_combination h0))
    (As_ne_list p [3] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inl (by norm_num)))
    (E1_ι_ne_zero p _ 2 (by rw [A24_c2]; exact As_ne_list p [3, 3] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inl (by norm_num))))
    (E1_ι_ne_zero p _ 2 (by rw [show PowerSeries.X * derivative ℤ A12 * A24 - A12 * (PowerSeries.X * derivative ℤ A24) = A46 from rfl, A46_c2]; exact As_ne_list p [2, 3, 3] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inr (by norm_num))))
    (by rw [show etaP [(3, 2), (9, 2)] = A49 from rfl, A49_c1])

theorem cG (p : ℕ) (hp : p.Prime) (h7 : 7 < p) : coeff p A59 = p + 1 := by
  rw [A59_l, Int.cast_zero, zero_add]
  refine As_coeffG p hp _ ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl <;> exact As_ndvd p hp (by omega) _ (by norm_num) (by norm_num)

theorem cong0 (p : ℕ) : (3 : ℤ) ∣ coeff p (etaP [(3, 2), (9, 2)]) - coeff p A59 := by
  have h0 := K0_zero
  simp only [A172, A173, A174, A175, A176] at h0
  exact_mod_cast As_cong_cube3 (etaP [(3, 2), (9, 2)]) A59 A171 (by push_cast at h0 ⊢; rw [hF3]; linear_combination h0) p

theorem main (p : ℕ) [hp : Fact p.Prime] :
    (Np (0) (0) (1) (0) (0) p : ℤ) = p + 1 - coeff p (etaP [(3, 2), (9, 2)]) := by
  by_cases h7 : 7 < p
  · have hp2 : p ≠ 2 := by omega
    have hc := cp_mod p h7
    have hN := Np_hasse (0) (0) (1) (0) (0) p hp2
    norm_num at hN
    have hct : (3 : ℤ) ∣ coeff p (etaP [(3, 2), (9, 2)]) - coeff p A59 := cong0 p
    rw [cG p hp.out h7] at hct
    have hNt : (3 : ℤ) ∣ (Np (0) (0) (1) (0) (0) p : ℤ) := by exact_mod_cast To_three_dvd_27 p (by omega)
    refine As_main p _ _ 3 2 (by norm_num) ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) ?_ ?_
      (bound27 p (by omega)) (by unfold Np; omega) (Np_le' _ _ _ _ _ p)
    · rw [hN, hc]
    · have := dvd_add hNt hct
      have e : ((Np (0) (0) (1) (0) (0) p : ℕ) : ℤ) - ((p : ℤ) + 1 - coeff p (etaP [(3, 2), (9, 2)])) =
          (Np (0) (0) (1) (0) (0) p : ℤ) + (coeff p (etaP [(3, 2), (9, 2)]) - (p + 1)) := by ring
      rw [e]; exact_mod_cast this
  · rcases As_small p h7 with rfl | rfl | rfl | rfl
    · rw [show etaP [(3, 2), (9, 2)] = A49 from rfl, A49_c2, Np_2]; norm_num
    · rw [show etaP [(3, 2), (9, 2)] = A49 from rfl, A49_c3, Np_3]; norm_num
    · rw [show etaP [(3, 2), (9, 2)] = A49 from rfl, A49_c5, Np_5]; norm_num
    · rw [show etaP [(3, 2), (9, 2)] = A49 from rfl, A49_c7, Np_7]; norm_num

end

section
open PowerSeries

theorem eta_eq : etaQuotient E27.eta = etaP [(3, 2), (9, 2)] := by
  rw [etaQuotient_eq (s := 1) (N := ef 3 ^ 2 * ef 9 ^ 2) (D := 1) (by norm_num [E27])
    (by simp [etaNum, E27]) (by simp [etaDen, E27]), invOfUnit_one_one]
  simp [etaP]

/-- `#E(𝔽_p) = p + 1 - a_p` for `y² + y = x³` and `η(3τ)²η(9τ)²`. -/
theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    (pointCount E27.curve p : ℤ) = p + 1 - coeff p (etaQuotient E27.eta) := by
  rw [show E27.curve = ⟨0, 0, 1, 0, 0⟩ from rfl, pointCount_eq_Np, eta_eq]
  exact main p

end

end EtaCurves.Curve27
