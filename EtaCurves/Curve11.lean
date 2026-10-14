import EtaCurves.CoefficientBound
import EtaCurves.Curve11.Certificate

/-!
# Conductor 11

`#E(𝔽_p) = p + 1 - a_p` for `y² + y = x³ - x²`. The proof combines the Cartier congruence, a torsion
congruence and the coefficient bound.
-/

namespace EtaCurves.Curve11

section
open PowerSeries

theorem E1_small (p : ℕ) [hp : Fact p.Prime] (hp13 : 13 ≤ p) (k : ℕ) (hk0 : 0 < k) (hk : k < 13) :
    (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd hk0 hd
  omega

theorem E1_num (p : ℕ) [hp : Fact p.Prime] (hp13 : 13 ≤ p) (a b c d : ℕ) :
    ((2 : ZMod p) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) ≠ 0 := by
  have h2 := E1_small p hp13 2 (by norm_num) (by norm_num)
  have h3 := E1_small p hp13 3 (by norm_num) (by norm_num)
  have h5 := E1_small p hp13 5 (by norm_num) (by norm_num)
  have h7 := E1_small p hp13 7 (by norm_num) (by norm_num)
  push_cast at h2 h3 h5 h7
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
    (pow_ne_zero _ h5)) (pow_ne_zero _ h7)

theorem E1_numK (p : ℕ) [hp : Fact p.Prime] (hp13 : 13 ≤ p) (a b c d : ℕ) :
    ((2 : LaurentSeries (ZMod p)) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) ≠ 0 := by
  have h := E1_num p hp13 a b c d
  intro h0
  apply h
  apply HahnSeries.C_injective (Γ := ℤ)
  simpa [map_mul, map_pow, map_ofNat] using h0

theorem E1_40320 (p : ℕ) [Fact p.Prime] (hp13 : 13 ≤ p) : (40320 : LaurentSeries (ZMod p)) ≠ 0 := by
  have := E1_numK p hp13 7 2 1 1
  norm_num at this
  exact this

theorem E1_60000 (p : ℕ) [Fact p.Prime] (hp13 : 13 ≤ p) : (60000 : LaurentSeries (ZMod p)) ≠ 0 := by
  have := E1_numK p hp13 5 1 4 0
  norm_num at this
  exact this

theorem E1_theta_ofNat {p : ℕ} (n : ℕ) [n.AtLeastTwo] :
    theta (no_index (OfNat.ofNat n : LaurentSeries (ZMod p))) = 0 := by
  rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := ZMod p)), theta_C]

theorem E1_curve {F : Type*} [Field F] (f A B : F) (hf : f ≠ 0) (h1 : (40320 : F) ≠ 0)
    (h2 : (60000 : F) ≠ 0)
    (H1 : 40320 ^ 3 * B ^ 2 - 60000 ^ 2 * (4 * A ^ 3 - 4 * 40320 * A ^ 2 * f ^ 4
      - 40 * 40320 ^ 2 * A * f ^ 8 - 79 * 40320 ^ 3 * f ^ 12) = 0) :
    (B / (60000 * f ^ 6)) ^ 2 = 4 * (A / (40320 * f ^ 4)) ^ 3 - 4 * (A / (40320 * f ^ 4)) ^ 2
      - 40 * (A / (40320 * f ^ 4)) - 79 := by
  field_simp
  linear_combination H1

theorem E1_rel2 {F : Type*} [Field F] (f A B d : F) (hf : f ≠ 0) (h1 : (40320 : F) ≠ 0)
    (h2 : (60000 : F) ≠ 0)
    (H2 : 2 * 40320 ^ 2 * 60000 * d * f ^ 4 - (1823 * 40320 ^ 2 * 60000 * f ^ 10
    - 485 * 40320 * 60000 * A * f ^ 6 - 105 * 40320 ^ 2 * B * f ^ 4
    - 34 * 60000 * A ^ 2 * f ^ 2 - 40320 * A * B) = 0) :
    2 * (d / f ^ 6) = 1823 - 485 * (A / (40320 * f ^ 4)) - 105 * (B / (60000 * f ^ 6))
      - 34 * (A / (40320 * f ^ 4)) ^ 2 - (A / (40320 * f ^ 4)) * (B / (60000 * f ^ 6)) := by
  field_simp
  linear_combination H2

theorem E1_B24 {F : Type*} [Field F] (f A B : F) (hf : f ≠ 0) (h1 : (40320 : F) ≠ 0)
    (h2 : (60000 : F) ≠ 0) :
    -485 * 40320 ^ 3 * 60000 * B * f ^ 6 - 68 * 40320 ^ 2 * 60000 * A * B * f ^ 2
    - 40320 ^ 3 * B ^ 2
    - 60000 ^ 2 * (6 * A ^ 2 - 4 * 40320 * A * f ^ 4 - 20 * 40320 ^ 2 * f ^ 8)
      * (105 * 40320 * f ^ 4 + A) = 40320 ^ 3 * 60000 ^ 2 * f ^ 12 *
      (-485 * (B / (60000 * f ^ 6)) - 68 * (A / (40320 * f ^ 4)) * (B / (60000 * f ^ 6))
        - (B / (60000 * f ^ 6)) ^ 2 + (6 * (A / (40320 * f ^ 4)) ^ 2
        - 4 * (A / (40320 * f ^ 4)) - 20) * (-105 - (A / (40320 * f ^ 4)))) := by
  field_simp
  ring

theorem E1_diff {p : ℕ} [Fact p.Prime] (x w t R E f : LaurentSeries (ZMod p)) (h2 : (2 : LaurentSeries (ZMod p)) ≠ 0)
    (c1 : w ^ 2 = 4 * x ^ 3 - 4 * x ^ 2 - 40 * x - 79)
    (c3 : 2 * t = 1823 - 485 * x - 105 * w - 34 * x ^ 2 - x * w)
    (hR : 2 * R = -485 * w - 68 * x * w - w ^ 2 + (6 * x ^ 2 - 4 * x - 20) * (-105 - x))
    (c2 : theta t = t * E / 2) (c4 : E * t = 2 * f * R) :
    R * (theta x - f * w) = 0 := by
  have d1 := congrArg theta c1
  have d3 := congrArg theta c3
  simp only [theta_pow, theta_sub, theta_mul, E1_theta_ofNat] at d1 d3
  push_cast at d1 d3
  have c6 : theta t = f * R := by
    rw [c2]; field_simp; linear_combination c4
  have c5 : w * theta t = R * theta x := by
    apply mul_left_cancel₀ h2
    apply mul_left_cancel₀ h2
    linear_combination (2 * w) * d3 + (-105 - x) * d1 - 2 * theta x * hR
  linear_combination -c5 + w * c6

theorem E1_velu_curve {F : Type*} [Field F] (x w k N M : F)
    (c1 : w ^ 2 = 4 * x ^ 3 - 4 * x ^ 2 - 40 * x - 79) (hK : k ≠ 0)
    (hk : k = 5 * x ^ 2 + 5 * x - 29)
    (hN : N = x ^ 5 + 10 * x ^ 4 + 45 * x ^ 3 - 400 * x ^ 2 - 845 * x - 775)
    (hM : M = x ^ 6 + 3 * x ^ 5 - 54 * x ^ 4 + 613 * x ^ 3 + 1752 * x ^ 2 + 8585 * x + 6451) :
    (w * M / k ^ 3) ^ 2 = 4 * (N / k ^ 2) ^ 3 - 4 * (N / k ^ 2) ^ 2 + 1 := by
  field_simp
  have e : (w * M) ^ 2 = 4 * N ^ 3 - 4 * N ^ 2 * k ^ 2 + k ^ 6 := by
    rw [hk, hN, mul_pow, hM, c1]; ring
  linear_combination e

theorem E1_velu_diff {p : ℕ} [Fact p.Prime] (x w f : LaurentSeries (ZMod p))
    (hθ : theta x = f * w) :
    theta ((x ^ 5 + 10 * x ^ 4 + 45 * x ^ 3 - 400 * x ^ 2 - 845 * x - 775)
      / (5 * x ^ 2 + 5 * x - 29) ^ 2) = HahnSeries.C (5 : ZMod p) * f *
    (w * (x ^ 6 + 3 * x ^ 5 - 54 * x ^ 4 + 613 * x ^ 3 + 1752 * x ^ 2 + 8585 * x + 6451)
      / (5 * x ^ 2 + 5 * x - 29) ^ 3) := by
  rw [theta_div, map_ofNat]
  simp only [theta_pow, theta_sub, theta_add, theta_mul, E1_theta_ofNat, hθ]
  push_cast
  field_simp
  ring

theorem E1_K5 {F : Type*} [Field F] (f A : F) (hf : f ≠ 0) (h1 : (40320 : F) ≠ 0) :
    40320 ^ 2 * f ^ 8 * (5 * (A / (40320 * f ^ 4)) ^ 2 + 5 * (A / (40320 * f ^ 4)) - 29) =
      5 * A ^ 2 + 5 * 40320 * A * f ^ 4 - 29 * 40320 ^ 2 * f ^ 8 := by
  field_simp

theorem E1_M {F : Type*} [Field F] (f A : F) (hf : f ≠ 0) (h1 : (40320 : F) ≠ 0) :
    (40320 * f ^ 4) ^ 6 * ((A / (40320 * f ^ 4)) ^ 6 + 3 * (A / (40320 * f ^ 4)) ^ 5
      - 54 * (A / (40320 * f ^ 4)) ^ 4 + 613 * (A / (40320 * f ^ 4)) ^ 3
      + 1752 * (A / (40320 * f ^ 4)) ^ 2 + 8585 * (A / (40320 * f ^ 4)) + 6451) =
    A ^ 6 + 3 * A ^ 5 * (40320 * f ^ 4) - 54 * A ^ 4 * (40320 * f ^ 4) ^ 2
      + 613 * A ^ 3 * (40320 * f ^ 4) ^ 3 + 1752 * A ^ 2 * (40320 * f ^ 4) ^ 4
      + 8585 * A * (40320 * f ^ 4) ^ 5 + 6451 * (40320 * f ^ 4) ^ 6 := by
  field_simp

theorem E1_key {p : ℕ} [Fact p.Prime] (f A B d e e2 Bi : LaurentSeries (ZMod p))
    (hf : f ≠ 0) (h1 : (40320 : LaurentSeries (ZMod p)) ≠ 0)
    (h2 : (60000 : LaurentSeries (ZMod p)) ≠ 0) (htwo : (2 : LaurentSeries (ZMod p)) ≠ 0)
    (h12 : (12 : LaurentSeries (ZMod p)) ≠ 0)
    (H1 : 40320 ^ 3 * B ^ 2 - 60000 ^ 2 * (4 * A ^ 3 - 4 * 40320 * A ^ 2 * f ^ 4
      - 40 * 40320 ^ 2 * A * f ^ 8 - 79 * 40320 ^ 3 * f ^ 12) = 0)
    (H2 : 2 * 40320 ^ 2 * 60000 * d * f ^ 4 - (1823 * 40320 ^ 2 * 60000 * f ^ 10
      - 485 * 40320 * 60000 * A * f ^ 6 - 105 * 40320 ^ 2 * B * f ^ 4
      - 34 * 60000 * A ^ 2 * f ^ 2 - 40320 * A * B) = 0)
    (H3 : 40320 ^ 3 * 60000 ^ 2 * (f * (e - 11 * e2)) * d * f ^ 6 - f ^ 2 * Bi = 0)
    (hBi : Bi = -485 * 40320 ^ 3 * 60000 * B * f ^ 6 - 68 * 40320 ^ 2 * 60000 * A * B * f ^ 2
      - 40320 ^ 3 * B ^ 2
      - 60000 ^ 2 * (6 * A ^ 2 - 4 * 40320 * A * f ^ 4 - 20 * 40320 ^ 2 * f ^ 8)
        * (105 * 40320 * f ^ 4 + A))
    (hBi0 : Bi ≠ 0)
    (hD : theta d = d * e) (hF : 12 * theta f = f * (e + 11 * e2)) :
    theta (A / (40320 * f ^ 4)) = f * (B / (60000 * f ^ 6)) := by
  set x := A / (40320 * f ^ 4) with hx
  set w := B / (60000 * f ^ 6) with hw
  set t := d / f ^ 6 with ht
  set R := (-485 * w - 68 * x * w - w ^ 2 + (6 * x ^ 2 - 4 * x - 20) * (-105 - x)) / 2 with hR
  have hR2 : 2 * R = -485 * w - 68 * x * w - w ^ 2 + (6 * x ^ 2 - 4 * x - 20) * (-105 - x) := by
    rw [hR]; field_simp
  have c1 := E1_curve f A B hf h1 h2 H1
  have c3 := E1_rel2 f A B d hf h1 h2 H2
  have hB := E1_B24 f A B hf h1 h2
  rw [← hBi, ← hR2] at hB
  have hRne : R ≠ 0 := by
    intro h0; apply hBi0; rw [hB, h0]; ring
  have hθf : theta f = f * (e + 11 * e2) / 12 := by
    field_simp; linear_combination hF
  have c2 : theta t = t * (e - 11 * e2) / 2 := by
    rw [ht, theta_div, theta_pow, hD, hθf]
    push_cast
    field_simp
    ring
  have c4 : (e - 11 * e2) * t = 2 * f * R := by
    have h3' : f ^ 7 * (40320 ^ 3 * 60000 ^ 2) * ((e - 11 * e2) * d - f ^ 7 * (2 * R)) = 0 := by
      rw [hB] at H3; linear_combination H3
    have h3'' := (mul_eq_zero.mp h3').resolve_left
      (mul_ne_zero (pow_ne_zero _ hf) (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)))
    rw [ht]
    field_simp
    linear_combination h3''
  have key := E1_diff x w t R (e - 11 * e2) f htwo c1 c3 hR2 c2 c4
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hRne)

/-- The Cartier congruence `c_p ≡ hasseCoeff p (mod p)`. -/
theorem cF_mod_p (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p) : ((cF p : ℤ) : ZMod p) = hasseCoeff p := by
  have n40320 : (40320 : ZMod p) ≠ 0 := by
    have := E1_num p hp 7 2 1 1; norm_num at this; exact this
  have n60000 : (60000 : ZMod p) ≠ 0 := by
    have := E1_num p hp 5 1 4 0; norm_num at this; exact this
  have n10 : (10 : ZMod p) ≠ 0 := by
    have := E1_num p hp 1 0 1 0; norm_num at this; exact this
  have n5 : (5 : ZMod p) ≠ 0 := by
    have := E1_num p hp 0 0 1 0; norm_num at this; exact this
  have n120000 : (120000 : ZMod p) ≠ 0 := by
    have := E1_num p hp 6 1 4 0; norm_num at this; exact this
  have k40320 := E1_40320 p hp
  have k60000 := E1_60000 p hp
  have k2 : (2 : LaurentSeries (ZMod p)) ≠ 0 := by
    have := E1_numK p hp 1 0 0 0; norm_num at this; exact this
  have k12 : (12 : LaurentSeries (ZMod p)) ≠ 0 := by
    have := E1_numK p hp 2 1 0 0; norm_num at this; exact this
  have hf : E1_ι p Fz ≠ 0 := E1_ι_ne_zero p Fz 1 (by rw [Fz_coeff1]; simp)
  have hB : E1_ι p G6z ≠ 0 := E1_ι_ne_zero p G6z 3 (by rw [G6z_coeff3]; push_cast; simpa using n120000)
  have hBi0 : E1_ι p B24z ≠ 0 := E1_ι_ne_zero p B24z 6 (by
    rw [B24z_coeff6]; simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr n10) (pow_ne_zero _ n40320)) (pow_ne_zero _ n60000))
  have hK5 := E1_ι_ne_zero p _ 4 (by
    rw [K5e_coeff4]; simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; exact mul_ne_zero n5 (pow_ne_zero _ n40320))
  have hMe := E1_ι_ne_zero p _ 12 (by
    rw [Me_coeff12]; simp only [Int.cast_pow, Int.cast_ofNat]; exact pow_ne_zero _ n40320)
  have H1 := congrArg (E1_ι p) I1e_eq
  have H2 := congrArg (E1_ι p) I2e_eq
  have H3 := congrArg (E1_ι p) I3e_eq
  have hBi : E1_ι p B24z = E1_ι p B24z := rfl
  nth_rewrite 2 [B24z] at hBi
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_neg, map_add] at hBi
  simp only [I1e, I2e, I3e, Hz, E2sz, map_sub, map_mul, map_pow, map_ofNat, map_zero] at H1 H2 H3
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_add] at hK5 hMe
  have hD := congrArg (E1_ι p) T_Dz
  have hF := congrArg (E1_ι p) T_Fz
  rw [← E1_ι_theta] at hD
  rw [map_mul (E1_ι p) _ (X * derivative ℤ Fz), ← E1_ι_theta] at hF
  simp only [map_mul, map_add, map_ofNat] at hD hF
  have hθx := E1_key _ _ _ _ _ _ _ hf k40320 k60000 k2 k12 H1 H2 H3 hBi hBi0 hD hF
  set f := E1_ι p Fz with hfdef
  set x := E1_ι p G4z / (40320 * f ^ 4) with hx
  set w := E1_ι p G6z / (60000 * f ^ 6) with hw
  have c1 := E1_curve f _ _ hf k40320 k60000 H1
  rw [← hx, ← hw] at c1
  have hk : 5 * x ^ 2 + 5 * x - 29 ≠ 0 := by
    intro h0
    apply hK5
    rw [← E1_K5 f _ hf k40320, ← hx, h0, mul_zero]
  have hM : x ^ 6 + 3 * x ^ 5 - 54 * x ^ 4 + 613 * x ^ 3 + 1752 * x ^ 2 + 8585 * x + 6451 ≠ 0 := by
    intro h0
    apply hMe
    rw [← E1_M f _ hf k40320, ← hx, h0, mul_zero]
  have hw0 : w ≠ 0 := div_ne_zero hB (mul_ne_zero k60000 (pow_ne_zero _ hf))
  have hcurve := E1_velu_curve x w _ _ _ c1 hk rfl rfl rfl
  have hdiff := E1_velu_diff x w f hθx
  have hw3 : w * (x ^ 6 + 3 * x ^ 5 - 54 * x ^ 4 + 613 * x ^ 3 + 1752 * x ^ 2 + 8585 * x + 6451)
      / (5 * x ^ 2 + 5 * x - 29) ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero hw0 hM) (pow_ne_zero _ hk)
  have hp2 : p ≠ 2 := by omega
  have main := cartier_main p hp2 _ _ f 5 n5 hw3 hcurve hdiff
  have e1 : f.coeff 1 = 1 := by
    have := E1_ι_coeff p Fz 1
    rw [Fz_coeff1] at this
    simpa using this
  rw [e1, mul_one, hfdef, E1_ι_coeff] at main
  exact main

end

section
open UpperHalfPlane Complex Filter Topology
open scoped Real MatrixGroups

theorem Bound_Fan_periodic : Function.Periodic (Fan ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    refine (Fan_hasSum _).unique ?_
    have : Function.Periodic.qParam 1 (((⟨w + 1, hw1⟩ : ℍ)) : ℂ) =
        Function.Periodic.qParam 1 ((⟨w, hw⟩ : ℍ) : ℂ) := by
      simp only [Function.Periodic.qParam]
      rw [show 2 * (π : ℂ) * Complex.I * (w + 1) / (1 : ℝ) = 2 * π * Complex.I * w / (1:ℝ) + 2 * π * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [this]; exact Fan_hasSum _
  · push Not at hw
    have hw1 : (w + 1).im ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos hw1, ofComplex_apply_of_im_nonpos hw]

theorem Bound_coeff_eq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (cF n : ℂ) = ∫ u in (0:ℝ)..1,
      1 / Function.Periodic.qParam 1 (u + t * Complex.I) ^ n * Fan ⟨u + t * Complex.I, by simpa using ht⟩ := by
  have hf : ∀ τ : ℍ, HasSum (fun m => (cF m : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (Fan τ) :=
    fun τ => by simpa [smul_eq_mul] using Fan_hasSum τ
  have hbdd := isBoundedAtImInfty_of_hasSum_qExpansion one_pos hf
  have hol := Fan_mdifferentiable
  let _ : FunLike (ℍ → ℂ) ℍ ℂ := { coe := id, coe_injective := Function.injective_id }
  have hu := UpperHalfPlane.qExpansion_coeff_unique (F := ℍ → ℂ) Fan one_pos
    (analyticAt_cuspFunction_zero one_pos Bound_Fan_periodic hol hbdd) hf n
  rw [hu]
  change (PowerSeries.coeff n) (qExpansion 1 Fan) = _
  rw [    qExpansion_coeff_eq_intervalIntegral one_pos Bound_Fan_periodic hol hbdd n ht]
  simp

theorem Bound_Fan_sq (τ : ℍ) : (τ.im * ‖Fan τ‖) ^ 2 < 1 / 44 := by
  have h1 := Bound_Phi_lt τ
  have h2 := Bound_Phi_lt (m11 τ)
  have him : (m11 τ).im = 11 * τ.im := by
    change (11 * (τ : ℂ)).im = _; simp
  rw [him, coe_m11] at h2
  have hF : ‖Fan τ‖ = ‖ModularForm.eta (τ : ℂ)‖ ^ 2 * ‖ModularForm.eta (11 * (τ : ℂ))‖ ^ 2 := by
    simp [Fan, norm_pow]
  have hy := τ.im_pos
  rw [hF]
  have e : (τ.im * (‖ModularForm.eta (τ : ℂ)‖ ^ 2 * ‖ModularForm.eta (11 * (τ : ℂ))‖ ^ 2)) ^ 2
      = (τ.im * ‖ModularForm.eta (τ : ℂ)‖ ^ 4) * (11 * τ.im * ‖ModularForm.eta (11 * (τ : ℂ))‖ ^ 4) / 11 := by
    ring
  rw [e]
  have a0 : 0 ≤ τ.im * ‖ModularForm.eta (τ : ℂ)‖ ^ 4 := by positivity
  have b0 : 0 ≤ 11 * τ.im * ‖ModularForm.eta (11 * (τ : ℂ))‖ ^ 4 := by positivity
  have := mul_lt_mul'' h1 h2 a0 b0
  linarith

/-- The bound `|c_n| < 4n`. -/
theorem cF_bound (n : ℕ) (hn : 1 ≤ n) : |cF n| < 4 * (n : ℤ) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := 1 / (2 * π * n) with htdef
  have ht : 0 < t := by positivity
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d4
  have he := Real.exp_one_lt_d9
  have key : ∀ u ∈ Set.uIoc (0:ℝ) 1,
      ‖1 / Function.Periodic.qParam 1 (u + t * Complex.I) ^ n *
        Fan ⟨u + t * Complex.I, by simpa using ht⟩‖ ≤ 3 * n := by
    intro u _
    set τ : ℍ := ⟨u + t * Complex.I, by simpa using ht⟩
    have him : τ.im = t := by change (u + t * Complex.I).im = t; simp
    have hq : ‖Function.Periodic.qParam 1 (u + t * Complex.I)‖ ^ n = Real.exp (-1) := by
      rw [Function.Periodic.norm_qParam, ← Real.exp_nat_mul]
      congr 1
      have : ((u : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [this, htdef]; field_simp
    rw [norm_mul, norm_div, norm_one, norm_pow, hq]
    have hs := Bound_Fan_sq τ
    rw [him] at hs
    have hF0 : 0 ≤ ‖Fan τ‖ := norm_nonneg _
    change 1 / Real.exp (-1) * ‖Fan τ‖ ≤ 3 * n
    rw [Real.exp_neg, one_div, inv_inv]
    -- t‖F‖ < 1/√44, i.e. ‖F‖^2 < 4π²n²/44
    have htn : t * (2 * π * n) = 1 := by rw [htdef]; field_simp
    have hF2 : ‖Fan τ‖ ^ 2 < (2 * π * n) ^ 2 / 44 := by
      have : ‖Fan τ‖ ^ 2 = (t * ‖Fan τ‖) ^ 2 * (2 * π * n) ^ 2 := by
        calc ‖Fan τ‖ ^ 2 = ((t * (2 * π * n)) * ‖Fan τ‖) ^ 2 := by rw [htn, one_mul]
          _ = _ := by ring
      rw [this]
      have : 0 < (2 * π * n) ^ 2 := by positivity
      nlinarith
    have hE0 : 0 < Real.exp 1 := Real.exp_pos 1
    have : (Real.exp 1 * ‖Fan τ‖) ^ 2 < (3 * n) ^ 2 := by
      rw [mul_pow]
      have h7 : Real.exp 1 ^ 2 < 7.39 := by nlinarith
      have h8 : (2 * π * n) ^ 2 / 44 ≤ 0.9 * n ^ 2 := by
        have : π ^ 2 < 9.87 := by nlinarith
        nlinarith
      nlinarith
    nlinarith [sq_nonneg (Real.exp 1 * ‖Fan τ‖ - 3 * n)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [← Bound_coeff_eq n ht] at hint
  simp only [sub_zero, abs_one, mul_one] at hint
  have hc : |(cF n : ℝ)| ≤ 3 * n := by
    have : ‖(cF n : ℂ)‖ = |(cF n : ℝ)| := by
      simp
    rw [← this]; exact hint
  have : (|cF n| : ℝ) < 4 * n := by linarith
  exact_mod_cast this

end

section
open PowerSeries

theorem Fin_coeff_E2z (n : ℕ) (hn : n ≠ 0) :
    coeff n E2z = -24 * (ArithmeticFunction.sigma 1 n : ℤ) := by
  simp [E2z, coeff_mk, hn]

theorem Fin_E2sz_mod5 : PowerSeries.map (Int.castRingHom (ZMod 5)) E2sz =
    PowerSeries.map (Int.castRingHom (ZMod 5)) Fz := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set φ := PowerSeries.map (Int.castRingHom (ZMod 5))
  have hR := congrArg φ R5e_eq
  have h5 : (5 : (ZMod 5)⟦X⟧) = 0 := by
    rw [show (5 : (ZMod 5)⟦X⟧) = C (5 : ZMod 5) from (map_ofNat C 5).symm]
    simp [show (5 : ZMod 5) = 0 from rfl]
  simp only [R5e, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at hR
  have hsq : (φ Hz - φ Fz ^ 2) ^ 2 = 0 := by
    linear_combination hR - (12 * φ Hz ^ 2 + 346 * φ Fz ^ 2 * φ Hz - 1613 * φ Fz ^ 4
      - 10 * φ E4z * φ Fz ^ 2 - 1210 * φ E411z * φ Fz ^ 2) * h5
  have hH : φ Hz = φ Fz ^ 2 := sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq)
  have hF : φ Fz ≠ 0 := by
    intro h
    have := congrArg (coeff 1) h
    simp [φ, Fz_coeff1] at this
  have : φ Fz * (φ E2sz - φ Fz) = 0 := by
    rw [mul_sub, ← map_mul, ← Hz, hH]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hF)

theorem Fin_cF_mod5 (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p) :
    ((cF p : ℤ) : ZMod 5) = ((p : ℤ) + 1 : ℤ) := by
  have h := congrArg (coeff p) Fin_E2sz_mod5
  simp only [coeff_map] at h
  have hp0 : p ≠ 0 := by omega
  have h11 : ¬ 11 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) (Fact.out : p.Prime)).mp hd
    omega
  have hE : coeff p E2sz = -24 * ((p : ℤ) + 1) := by
    rw [E2sz, map_sub, show (11 : ℤ⟦X⟧) = C (11 : ℤ) from (map_ofNat C 11).symm, coeff_C_mul,
      coeff_expand, if_neg h11, Fin_coeff_E2z p hp0]
    have hs : ArithmeticFunction.sigma 1 p = p + 1 := by
      have := ArithmeticFunction.sigma_one_apply_prime_pow (Fact.out : p.Prime) (i := 1)
      simpa [Finset.sum_range_succ, add_comm] using this
    rw [hs]; push_cast; ring
  rw [hE] at h
  simp only [eq_intCast] at h
  rw [cF, ← h]
  push_cast
  have h5 : (5 : ZMod 5) = 0 := rfl
  linear_combination (-5 - 5 * (p : ZMod 5)) * h5

theorem Fin_main (p : ℕ) [hpf : Fact p.Prime] (hp : 13 ≤ p) :
    (Np p : ℤ) = p + 1 - cF p := by
  have hpr : p.Prime := hpf.out
  have hp2 : p ≠ 2 := by omega
  set D : ℤ := cF p - ((p : ℤ) + 1 - (Np p : ℤ)) with hD
  -- divisibility by p
  have h1 : (p : ℤ) ∣ D := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hD]
    push_cast
    rw [cF_mod_p p hp]
    have := hasse p hp2
    push_cast at this
    rw [this]; ring
  -- divisibility by 5
  have h2 : (5 : ℤ) ∣ D := by
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hD]
    have h5 := five_dvd_Np p hp
    have h5' : ((Np p : ℤ) : ZMod 5) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h5
    push_cast
    push_cast at h5'
    rw [Fin_cF_mod5 p hp, h5']
    push_cast; ring
  have hcop : IsCoprime (p : ℤ) 5 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime p 5 := by
      rw [Nat.coprime_primes hpr (by norm_num)]; omega
    exact_mod_cast this
  obtain ⟨k, hk⟩ := hcop.mul_dvd h1 h2
  have hb := cF_bound p (by omega)
  have hN1 := Np_le p
  have hN0 : 1 ≤ Np p := by unfold Np; omega
  have hD0 : D = 0 := by
    have hlt : |D| < 5 * p := by
      rw [abs_lt] at hb ⊢
      constructor <;> push_cast [hD] <;> omega
    rw [hk] at hlt ⊢
    have : |k| < 1 := by
      rw [abs_mul] at hlt
      have hp0 : (0 : ℤ) < p * 5 := by positivity
      rw [abs_of_pos hp0] at hlt
      nlinarith [abs_nonneg k]
    have : k = 0 := by rw [abs_lt] at this; omega
    simp [this]
  rw [hD] at hD0; linarith

end

section
open PowerSeries

theorem Np_2 : Np 2 = 5 := rfl
theorem Np_3 : Np 3 = 5 := rfl
theorem Np_5 : Np 5 = 5 := rfl
theorem Np_7 : Np 7 = 10 := rfl
theorem Np_11 : Np 11 = 11 := rfl

theorem cF_eq_trunc {n : ℕ} (hn : n < 12) : cF n = (Id_FzL.getD n 0) := by
  rw [cF, Id_coeff_of_trunc Id_trunc_Fz (by omega)]

theorem main (p : ℕ) [hp : Fact p.Prime] : (Np p : ℤ) = p + 1 - cF p := by
  by_cases h13 : 13 ≤ p
  · exact Fin_main p h13
  · have hpr := hp.out
    interval_cases p <;> norm_num at hpr
    · rw [Np_2, cF_eq_trunc (by norm_num)]; rfl
    · rw [Np_3, cF_eq_trunc (by norm_num)]; rfl
    · rw [Np_5, cF_eq_trunc (by norm_num)]; rfl
    · rw [Np_7, cF_eq_trunc (by norm_num)]; rfl
    · rw [Np_11, cF_eq_trunc (by norm_num)]; rfl

theorem eta_eq : etaQuotient E11.eta = Fz := by
  rw [etaQuotient_eq (s := 1) (N := ef 1 ^ 2 * ef 11 ^ 2) (D := 1) (by norm_num [E11])
    (by simp [etaNum, E11]) (by simp [etaDen, E11]), invOfUnit_one_one, Fz,
    ef_of_ne one_ne_zero, ef_of_ne (by norm_num : (11 : ℕ) ≠ 0), expand_one_apply]
  simp [Eu]; ring

theorem pointCount_eq_Np' (p : ℕ) [Fact p.Prime] : pointCount E11.curve p = Np p := by
  rw [show E11.curve = ⟨0, -1, 1, 0, 0⟩ from rfl, pointCount_eq_Np]
  unfold EtaCurves.Np Np
  congr 1
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun xy => by
    push_cast; constructor <;> intro h <;> linear_combination h)

/-- `#E(𝔽_p) = p + 1 - a_p` for `y² + y = x³ - x²` and `η(τ)²η(11τ)²`. -/
theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    (pointCount E11.curve p : ℤ) = p + 1 - coeff p (etaQuotient E11.eta) := by
  rw [pointCount_eq_Np', eta_eq]
  exact main p

end

end EtaCurves.Curve11
