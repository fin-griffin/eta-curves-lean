import EtaCurves.Assembly
import EtaCurves.CoefficientBound
import EtaCurves.Curve14.Certificate
import EtaCurves.PowerSeries.Cartier
import EtaCurves.Torsion

/-!
# Conductor 14

`#E(𝔽_p) = p + 1 - a_p` for `y² + xy + y = x³ - x`. The proof combines the Cartier congruence, a
torsion congruence and the coefficient bound.
-/

namespace EtaCurves.Curve14

section
open PowerSeries
open UpperHalfPlane Complex Filter Topology
open scoped Real MatrixGroups Manifold

theorem bound14 (n : ℕ) (hn : 1 ≤ n) : |coeff n (etaP [(1,1),(2,1),(7,1),(14,1)])| < 5 * (n : ℤ) := by
  have h := Bd_main [(1,1),(2,1),(7,1),(14,1)] (by simp) ⟨1, rfl⟩ 196 3 5
    (fun y => by simp; ring) (by norm_num) (by norm_num)
    (le_trans Bd_num (by norm_num)) (by norm_num) n hn
  exact_mod_cast h

end

section
open WeierstrassCurve WeierstrassCurve.Affine

theorem To_Δ14 (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h7 : p ≠ 7) : (To_W 1 0 1 (-1) 0 p).Δ ≠ 0 := by
  have : (To_W 1 0 1 (-1) 0 p).Δ = -((2 ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 : ℕ) : ZMod p) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, To_W]
    push_cast; ring
  rw [this, neg_ne_zero]
  refine To_ne _ _ _ _ ?_
  rintro (rfl | rfl | rfl | rfl) <;> norm_num at *

theorem To_six_dvd_14 (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h7 : p ≠ 7) :
    6 ∣ Np 1 0 1 (-1) 0 p := by
  have hΔ := To_Δ14 p h2 h7
  have hQ : (To_W 1 0 1 (-1) 0 p).toAffine.Nonsingular 0 0 :=
    (To_nonsingular hΔ 0 0).mpr (by push_cast; ring)
  have hR : (To_W 1 0 1 (-1) 0 p).toAffine.Nonsingular (-1) 0 :=
    (To_nonsingular hΔ (-1) 0).mpr (by push_cast; ring)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have d3 : 3 ∣ Np 1 0 1 (-1) 0 p := by
    refine To_dvd_prime hΔ (Point.some 0 0 hQ) ?_ (Point.some_ne_zero hQ)
    have h2Q : Point.some 0 0 hQ + Point.some 0 0 hQ = -Point.some 0 0 hQ := by
      rw [Point.add_self_of_Y_ne, Point.neg_some]
      · apply To_some_eq
        · simp [Affine.addX, Affine.slope, Affine.negY, To_W]
        · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY, To_W]
      · simp [Affine.negY, To_W]
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, h2Q, one_nsmul, neg_add_cancel]
  have d2 : 2 ∣ Np 1 0 1 (-1) 0 p := by
    refine To_dvd_prime hΔ (Point.some (-1) 0 hR) ?_ (Point.some_ne_zero hR)
    rw [two_nsmul]
    exact Point.add_self_of_Y_eq (by simp [Affine.negY, To_W])
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 d3

end

section
open PowerSeries

theorem Np_2 : Np (1) (0) (1) (-1) (0) 2 = 4 := rfl

theorem Np_3 : Np (1) (0) (1) (-1) (0) 3 = 6 := rfl

theorem Np_5 : Np (1) (0) (1) (-1) (0) 5 = 6 := rfl

theorem Np_7 : Np (1) (0) (1) (-1) (0) 7 = 7 := rfl

theorem Np_11 : Np (1) (0) (1) (-1) (0) 11 = 12 := rfl

theorem Np_13 : Np (1) (0) (1) (-1) (0) 13 = 18 := rfl

theorem hF : etaP [(1, 1), (2, 1), (7, 1), (14, 1)] ^ 2 = A15 := by
  simp only [A15]; norm_num [etaP]; ring

theorem cp_mod (p : ℕ) [Fact p.Prime] (h7 : 13 < p) :
    ((coeff p (etaP [(1, 1), (2, 1), (7, 1), (14, 1)]) : ℤ) : ZMod p) = hasseC (1) (-1) (1) p := by
  have h0 := Q_zero
  simp only [A81, A82, A83, A84, A85, A86, A87, A88, A89, A90, A91, A92, A93, A94, A95, A96, A97, A98, A99, A100] at h0
  refine cart_app p (by omega) A64 A77 (etaP [(1, 1), (2, 1), (7, 1), (14, 1)]) 3 (1) (-1) (1)
    (As_H A64 A77 (etaP [(1, 1), (2, 1), (7, 1), (14, 1)]) A15 A79 A80 _ 3 (1) (-1) (1) hF rfl rfl
      (by push_cast at h0 ⊢; linear_combination h0))
    (As_ne_list p [3] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inl (by norm_num)))
    (E1_ι_ne_zero p _ 2 (by rw [A77_c2]; exact As_ne_list p [2, 2, 3, 3, 3, 3, 13] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inr (by norm_num))))
    (E1_ι_ne_zero p _ 2 (by rw [show PowerSeries.X * derivative ℤ A64 * A77 - A64 * (PowerSeries.X * derivative ℤ A77) = A105 from rfl, A105_c2]; exact As_ne_list p [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 13, 13] (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega) _ (Or.inr (by norm_num))))
    (by rw [show etaP [(1, 1), (2, 1), (7, 1), (14, 1)] = A110 from rfl, A110_c1])

theorem cG (p : ℕ) (hp : p.Prime) (h7 : 13 < p) : coeff p A118 = p + 1 := by
  rw [A118_l, Int.cast_zero, zero_add]
  refine As_coeffG p hp _ ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl <;> exact As_ndvd p hp (by omega) _ (by norm_num) (by norm_num)

theorem cong0 (p : ℕ) : (2 : ℤ) ∣ coeff p (etaP [(1, 1), (2, 1), (7, 1), (14, 1)]) - coeff p A118 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h0 := K0_zero
  simp only [A156, A157, A158, A159] at h0
  exact_mod_cast As_cong_prime 2 (etaP [(1, 1), (2, 1), (7, 1), (14, 1)]) A118 A155 (by push_cast at h0 ⊢; rw [hF]; linear_combination h0) (by rw [show etaP [(1, 1), (2, 1), (7, 1), (14, 1)] = A110 from rfl, A110_c1]) A118_c1 p

theorem cong1 (p : ℕ) : (3 : ℤ) ∣ coeff p (etaP [(1, 1), (2, 1), (7, 1), (14, 1)]) - coeff p A118 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h0 := K1_zero
  simp only [A156, A157, A177, A178] at h0
  exact_mod_cast As_cong_prime 3 (etaP [(1, 1), (2, 1), (7, 1), (14, 1)]) A118 A176 (by push_cast at h0 ⊢; rw [hF]; linear_combination h0) (by rw [show etaP [(1, 1), (2, 1), (7, 1), (14, 1)] = A110 from rfl, A110_c1]) A118_c1 p

theorem main (p : ℕ) [hp : Fact p.Prime] :
    (Np (1) (0) (1) (-1) (0) p : ℤ) = p + 1 - coeff p (etaP [(1, 1), (2, 1), (7, 1), (14, 1)]) := by
  by_cases h7 : 13 < p
  · have hp2 : p ≠ 2 := by omega
    have hc := cp_mod p h7
    have hN := Np_hasse (1) (0) (1) (-1) (0) p hp2
    norm_num at hN
    have hct : (6 : ℤ) ∣ coeff p (etaP [(1, 1), (2, 1), (7, 1), (14, 1)]) - coeff p A118 := by
      have := IsCoprime.mul_dvd (show IsCoprime (2 : ℤ) 3 by rw [Int.isCoprime_iff_gcd_eq_one]; rfl) (cong0 p) (cong1 p)
      norm_num at this; exact this
    rw [cG p hp.out h7] at hct
    have hNt : (6 : ℤ) ∣ (Np (1) (0) (1) (-1) (0) p : ℤ) := by exact_mod_cast To_six_dvd_14 p hp2 (by omega)
    refine As_main p _ _ 6 5 (by norm_num) ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) ?_ ?_
      (bound14 p (by omega)) (by unfold Np; omega) (Np_le' _ _ _ _ _ p)
    · rw [hN, hc]
    · have := dvd_add hNt hct
      have e : ((Np (1) (0) (1) (-1) (0) p : ℕ) : ℤ) - ((p : ℤ) + 1 - coeff p (etaP [(1, 1), (2, 1), (7, 1), (14, 1)])) =
          (Np (1) (0) (1) (-1) (0) p : ℤ) + (coeff p (etaP [(1, 1), (2, 1), (7, 1), (14, 1)]) - (p + 1)) := by ring
      rw [e]; exact_mod_cast this
  · rcases As_small13 p h7 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show etaP [(1, 1), (2, 1), (7, 1), (14, 1)] = A110 from rfl, A110_c2, Np_2]; norm_num
    · rw [show etaP [(1, 1), (2, 1), (7, 1), (14, 1)] = A110 from rfl, A110_c3, Np_3]; norm_num
    · rw [show etaP [(1, 1), (2, 1), (7, 1), (14, 1)] = A110 from rfl, A110_c5, Np_5]; norm_num
    · rw [show etaP [(1, 1), (2, 1), (7, 1), (14, 1)] = A110 from rfl, A110_c7, Np_7]; norm_num
    · rw [show etaP [(1, 1), (2, 1), (7, 1), (14, 1)] = A110 from rfl, A110_c11, Np_11]; norm_num
    · rw [show etaP [(1, 1), (2, 1), (7, 1), (14, 1)] = A110 from rfl, A110_c13, Np_13]; norm_num

end

section
open PowerSeries

theorem eta_eq : etaQuotient E14.eta = etaP [(1, 1), (2, 1), (7, 1), (14, 1)] := by
  rw [etaQuotient_eq (s := 1) (N := ef 1 * ef 2 * ef 7 * ef 14) (D := 1) (by norm_num [E14])
    (by simp [etaNum, E14]; ring) (by simp [etaDen, E14]), invOfUnit_one_one]
  simp [etaP]; ring

/-- `#E(𝔽_p) = p + 1 - a_p` for `y² + xy + y = x³ - x` and `η(τ)η(2τ)η(7τ)η(14τ)`. -/
theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    (pointCount E14.curve p : ℤ) = p + 1 - coeff p (etaQuotient E14.eta) := by
  rw [show E14.curve = ⟨1, 0, 1, -1, 0⟩ from rfl, pointCount_eq_Np, eta_eq]
  exact main p

end

end EtaCurves.Curve14
