import EtaCurves.Assembly
import EtaCurves.CoefficientBound
import EtaCurves.Curve32.Certificate
import EtaCurves.PowerSeries.Cartier
import EtaCurves.Torsion

/-!
# Conductor 32

`#E(𝔽_p) = p + 1 - a_p` for `y² = x³ - x`. The proof combines the Cartier congruence, a torsion
congruence and the coefficient bound.
-/

namespace EtaCurves.Curve32

section
open PowerSeries
open UpperHalfPlane Complex Filter Topology
open scoped Real MatrixGroups Manifold

theorem bound32 (n : ℕ) (hn : 1 ≤ n) : |coeff n (etaP [(4,2),(8,2)])| < 3 * (n : ℤ) := by
  have h := Bd_main [(4,2),(8,2)] (by simp) ⟨1, rfl⟩ 1024 2 3
    (fun y => by simp; ring) (by norm_num) (by norm_num)
    (le_trans Bd_num (by norm_num)) (by norm_num) n hn
  exact_mod_cast h

end

section
open WeierstrassCurve WeierstrassCurve.Affine

theorem To_Δ32 (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : (To_W 0 0 0 (-1) 0 p).Δ ≠ 0 := by
  have : (To_W 0 0 0 (-1) 0 p).Δ = ((2 ^ 6 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 : ℕ) : ZMod p) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, To_W]
    push_cast; ring
  rw [this]
  refine To_ne _ _ _ _ ?_
  rintro (rfl | rfl | rfl | rfl) <;> norm_num at *

/-- A Klein four-subgroup `{0, A, B, A + B}` gives `4 ∣ |G|`. -/
theorem To_klein {G : Type*} [AddCommGroup G] (A B : G) (hA : A + A = 0) (hB : B + B = 0)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAB : A ≠ B) : 4 ∣ Nat.card G := by
  have hAB0 : A + B ≠ 0 := by
    intro h
    apply hAB
    calc A = A + (B + B) := by rw [hB, add_zero]
      _ = (A + B) + B := by abel
      _ = B := by rw [h, zero_add]
  have hABA : A + B ≠ A := fun h => hB0 (by simpa using h)
  have hABB : A + B ≠ B := fun h => hA0 (by simpa using h)
  have r1 : A + (A + B) = B := by rw [← add_assoc, hA, zero_add]
  have r2 : B + (A + B) = A := by rw [add_comm A B, ← add_assoc, hB, zero_add]
  have r3 : (A + B) + (A + B) = 0 := by
    calc (A + B) + (A + B) = (A + A) + (B + B) := by abel
      _ = 0 := by rw [hA, hB, add_zero]
  have r5 : (A + B) + A = B := by rw [add_comm, r1]
  have r6 : (A + B) + B = A := by rw [add_comm, r2]
  have r7 : B + A = A + B := add_comm B A
  have nA : -A = A := neg_eq_of_add_eq_zero_left hA
  have nB : -B = B := neg_eq_of_add_eq_zero_left hB
  have nC : -(A + B) = A + B := neg_eq_of_add_eq_zero_left r3
  let H : AddSubgroup G :=
    { carrier := {0, A, B, A + B}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
          simp [hA, hB, r1, r2, r3, r5, r6, r7]
      neg_mem' := by
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl <;> simp [nA, nB, nC] }
  have hH : Nat.card H = 4 := by
    change Nat.card (({0, A, B, A + B} : Set G)) = 4
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair hABB.symm]
    all_goals simp [hAB, hABA.symm, hA0.symm, hB0.symm, hAB0.symm]
  rw [← hH]
  exact AddSubgroup.card_addSubgroup_dvd_card H

theorem To_four_dvd_32 (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) :
    4 ∣ Np 0 0 0 (-1) 0 p := by
  have hΔ := To_Δ32 p h2
  have hA : (To_W 0 0 0 (-1) 0 p).toAffine.Nonsingular (-1) 0 :=
    (To_nonsingular hΔ (-1) 0).mpr (by push_cast; ring)
  have hB : (To_W 0 0 0 (-1) 0 p).toAffine.Nonsingular 0 0 :=
    (To_nonsingular hΔ 0 0).mpr (by push_cast; ring)
  rw [← To_card hΔ]
  refine To_klein (Point.some (-1) 0 hA) (Point.some 0 0 hB)
    (Point.add_self_of_Y_eq (by simp [Affine.negY, To_W]))
    (Point.add_self_of_Y_eq (by simp [Affine.negY, To_W]))
    (Point.some_ne_zero hA) (Point.some_ne_zero hB) ?_
  intro h
  simp only [Point.some.injEq] at h
  exact neg_ne_zero.mpr one_ne_zero h.1

end

section
open PowerSeries

theorem Np_2 : Np (0) (0) (0) (-1) (0) 2 = 3 := rfl

theorem Np_3 : Np (0) (0) (0) (-1) (0) 3 = 4 := rfl

theorem Np_5 : Np (0) (0) (0) (-1) (0) 5 = 8 := rfl

theorem Np_7 : Np (0) (0) (0) (-1) (0) 7 = 8 := rfl

theorem hF : etaP [(4, 2), (8, 2)] ^ 2 = A36 := by
  simp only [A36]; norm_num [etaP]; ring

theorem cp_mod (p : ℕ) [Fact p.Prime] (h7 : 7 < p) :
    ((coeff p (etaP [(4, 2), (8, 2)]) : ℤ) : ZMod p) = hasseC (0) (-2) (0) p := by
  have h0 := Q_zero
  simp only [A40, A41, A42, A43, A44, A45, A46, A47, A48, A49, A50, A51, A52, A53, A54, A55] at h0
  refine cart_app p (by omega) A31 A32 (etaP [(4, 2), (8, 2)]) 2 (0) (-2) (0)
    (As_H A31 A32 (etaP [(4, 2), (8, 2)]) A36 A38 A39 _ 2 (0) (-2) (0) hF rfl rfl
      (by push_cast at h0 ⊢; linear_combination h0))
    (As_ne_list p [2] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inl (by norm_num)))
    (E1_ι_ne_zero p _ 4 (by rw [A32_c4]; exact As_ne_list p [2, 2] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inl (by norm_num))))
    (E1_ι_ne_zero p _ 6 (by rw [show PowerSeries.X * derivative ℤ A31 * A32 - A31 * (PowerSeries.X * derivative ℤ A32) = A60 from rfl, A60_c6]; exact As_ne_list p [2, 2, 2] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inr (by norm_num))))
    (by rw [show etaP [(4, 2), (8, 2)] = A17 from rfl, A17_c1])

theorem cG (p : ℕ) (hp : p.Prime) (h7 : 7 < p) : coeff p A66 = p + 1 := by
  rw [A66_l, Int.cast_zero, zero_add]
  refine As_coeffG p hp _ ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl <;> exact As_ndvd p hp (by omega) _ (by norm_num) (by norm_num)

theorem cong0 (p : ℕ) : (4 : ℤ) ∣ coeff p (etaP [(4, 2), (8, 2)]) - coeff p A66 := by
  have h0 := K0_zero
  simp only [A98, A99, A100, A101] at h0
  exact_mod_cast As_cong_four (etaP [(4, 2), (8, 2)]) A66 A97 (by push_cast at h0 ⊢; rw [hF]; linear_combination h0) (by rw [show etaP [(4, 2), (8, 2)] = A17 from rfl, A17_c1]) A66_c1 p

theorem main (p : ℕ) [hp : Fact p.Prime] :
    (Np (0) (0) (0) (-1) (0) p : ℤ) = p + 1 - coeff p (etaP [(4, 2), (8, 2)]) := by
  by_cases h7 : 7 < p
  · have hp2 : p ≠ 2 := by omega
    have hc := cp_mod p h7
    have hN := Np_hasse (0) (0) (0) (-1) (0) p hp2
    norm_num at hN
    have hct : (4 : ℤ) ∣ coeff p (etaP [(4, 2), (8, 2)]) - coeff p A66 := cong0 p
    rw [cG p hp.out h7] at hct
    have hNt : (4 : ℤ) ∣ (Np (0) (0) (0) (-1) (0) p : ℤ) := by exact_mod_cast To_four_dvd_32 p hp2
    refine As_main p _ _ 4 3 (by norm_num) ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) ?_ ?_
      (bound32 p (by omega)) (by unfold Np; omega) (Np_le' _ _ _ _ _ p)
    · rw [hN, hc]
    · have := dvd_add hNt hct
      have e : ((Np (0) (0) (0) (-1) (0) p : ℕ) : ℤ) - ((p : ℤ) + 1 - coeff p (etaP [(4, 2), (8, 2)])) =
          (Np (0) (0) (0) (-1) (0) p : ℤ) + (coeff p (etaP [(4, 2), (8, 2)]) - (p + 1)) := by ring
      rw [e]; exact_mod_cast this
  · rcases As_small p h7 with rfl | rfl | rfl | rfl
    · rw [show etaP [(4, 2), (8, 2)] = A17 from rfl, A17_c2, Np_2]; norm_num
    · rw [show etaP [(4, 2), (8, 2)] = A17 from rfl, A17_c3, Np_3]; norm_num
    · rw [show etaP [(4, 2), (8, 2)] = A17 from rfl, A17_c5, Np_5]; norm_num
    · rw [show etaP [(4, 2), (8, 2)] = A17 from rfl, A17_c7, Np_7]; norm_num

end

section
open PowerSeries

theorem eta_eq : etaQuotient E32.eta = etaP [(4, 2), (8, 2)] := by
  rw [etaQuotient_eq (s := 1) (N := ef 4 ^ 2 * ef 8 ^ 2) (D := 1) (by norm_num [E32])
    (by simp [etaNum, E32]) (by simp [etaDen, E32]), invOfUnit_one_one]
  simp [etaP]

/-- `#E(𝔽_p) = p + 1 - a_p` for `y² = x³ - x` and `η(4τ)²η(8τ)²`. -/
theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    (pointCount E32.curve p : ℤ) = p + 1 - coeff p (etaQuotient E32.eta) := by
  rw [show E32.curve = ⟨0, 0, 0, -1, 0⟩ from rfl, pointCount_eq_Np, eta_eq]
  exact main p

end

end EtaCurves.Curve32
