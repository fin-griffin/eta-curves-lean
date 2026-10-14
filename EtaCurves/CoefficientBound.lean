import EtaCurves.ModularForms.EtaQuotient

/-!
# Coefficient bound

A bound `|a_n| < K n` for the coefficients of a weight-two eta product. The bound comes from the
maximum of `|f(τ)| Im τ` on the upper half-plane.
-/

open UpperHalfPlane Complex Filter Topology

namespace EtaCurves

section
open scoped Real MatrixGroups

theorem Bound_partial_le (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    ‖∏ i ∈ Finset.range N, (1 - q ^ (i + 1))‖ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) := by
  rw [norm_prod]
  have h1 : ∀ i ∈ Finset.range N, ‖1 - q ^ (i + 1)‖ ≤ Real.exp (‖q‖ ^ (i + 1)) := by
    intro i _
    calc ‖1 - q ^ (i + 1)‖ ≤ ‖(1:ℂ)‖ + ‖q ^ (i+1)‖ := norm_sub_le _ _
      _ = ‖q‖ ^ (i + 1) + 1 := by simp [norm_pow]; ring
      _ ≤ _ := Real.add_one_le_exp _
  refine (Finset.prod_le_prod (fun i _ => norm_nonneg _) h1).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hs := summable_geometric_of_lt_one (norm_nonneg q) hq
  have := hs.sum_le_tsum (Finset.range N) (fun i _ => by positivity)
  rw [tsum_geometric_of_lt_one (norm_nonneg q) hq] at this
  calc ∑ i ∈ Finset.range N, ‖q‖ ^ (i + 1) = ‖q‖ * ∑ i ∈ Finset.range N, ‖q‖ ^ i := by
        rw [Finset.mul_sum]; congr 1; ext i; ring
    _ ≤ ‖q‖ * (1 - ‖q‖)⁻¹ := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by rw [div_eq_mul_inv]

theorem Bound_tprod_le (q : ℂ) (hq : ‖q‖ < 1) :
    ‖∏' i : ℕ, (1 - q ^ (i + 1))‖ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) := by
  have hm := (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat
  exact le_of_tendsto' ((continuous_norm.tendsto _).comp hm) (fun N => Bound_partial_le q hq N)

theorem Bound_eta_norm_le (τ : ℍ) :
    ‖ModularForm.eta (τ : ℂ)‖ ≤ Real.exp (-2 * π * τ.im / 24) *
      Real.exp (Real.exp (-2 * π * τ.im) / (1 - Real.exp (-2 * π * τ.im))) := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hn : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-2 * π * τ.im) := by
    rw [Function.Periodic.norm_qParam]; simp
  unfold ModularForm.eta
  rw [norm_mul, Function.Periodic.norm_qParam]
  refine mul_le_mul (le_of_eq (by simp)) ?_ (norm_nonneg _) (Real.exp_pos _).le
  rw [← hn]; exact Bound_tprod_le _ hq

theorem Bound_real_ineq (y : ℝ) (hy : 4 / 5 ≤ y) :
    y * (Real.exp (-2 * π * y / 24) *
      Real.exp (Real.exp (-2 * π * y) / (1 - Real.exp (-2 * π * y)))) ^ 4 < 1 / 2 := by
  set r := Real.exp (-2 * π * y) with hr
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_gt_d2
  -- bound on r
  have h5 : 5 ≤ 2 * π * y := by nlinarith
  have hexp5 : (37 : ℝ) / 2 ≤ Real.exp (2 * π * y) := by
    have := Real.quadratic_le_exp_of_nonneg (by linarith : (0:ℝ) ≤ 2 * π * y)
    nlinarith
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 2 / 37 := by
    have : r * Real.exp (2 * π * y) = 1 := by
      rw [hr, ← Real.exp_add]; simp
    nlinarith
  set t := r / (1 - r) with ht
  have ht1 : t ≤ 2 / 35 := by
    rw [ht, div_le_iff₀ (by linarith)]; linarith
  have ht0 : 0 ≤ t := div_nonneg hr0.le (by linarith)
  -- exp(4t) ≤ 1/(1-4t)
  have he4 : Real.exp (4 * t) * (1 - 4 * t) ≤ 1 := by
    have := Real.add_one_le_exp (-(4 * t))
    have h2 : Real.exp (4 * t) * Real.exp (-(4 * t)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (4 * t)]
  -- y exp(-πy/3) ≤ (3/π) exp(-1)
  set s := π * y / 3 with hs
  have hse : s * Real.exp (-s) ≤ Real.exp (-1) := by
    have h1 := Real.add_one_le_exp (s - 1)
    have h2 : Real.exp (s - 1) * Real.exp (-s) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos (-s)]
  have hm1 := Real.exp_neg_one_lt_d9
  have heq : (Real.exp (-2 * π * y / 24) * Real.exp t) ^ 4 = Real.exp (-s) * Real.exp (4 * t) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; rw [hs]; push_cast; ring
  rw [heq]
  have hys : y = 3 / π * s := by rw [hs]; field_simp
  have hE : Real.exp (4 * t) ≤ 35 / 27 := by
    have h4 : 27 / 35 ≤ 1 - 4 * t := by linarith
    nlinarith [Real.exp_pos (4 * t)]
  have h3pi : 3 / π < 1 := by rw [div_lt_one (by linarith)]; linarith
  calc y * (Real.exp (-s) * Real.exp (4 * t)) = 3 / π * (s * Real.exp (-s)) * Real.exp (4 * t) := by
        rw [hys]; ring
    _ ≤ 1 * Real.exp (-1) * (35 / 27) := by
        gcongr
    _ < 1 / 2 := by norm_num at hm1 ⊢; linarith

theorem Bound_Phi_invariant (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ • τ).im * ‖ModularForm.eta ((γ • τ : ℍ) : ℂ)‖ ^ 4 = τ.im * ‖ModularForm.eta (τ : ℂ)‖ ^ 4 := by
  have h1 := norm_eta_sq_smul γ τ
  have h2 := ModularGroup.im_smul_eq_div_normSq γ τ
  have hd : denom (γ : GL (Fin 2) ℝ) τ = ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) := by
    rw [ModularGroup.denom_apply]
  have hne : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  rw [hd, Complex.normSq_eq_norm_sq] at h2
  rw [hd] at hne
  have hpos : 0 < ‖((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)‖ := norm_pos_iff.mpr hne
  rw [h2, show ‖ModularForm.eta ((γ • τ : ℍ) : ℂ)‖ ^ 4 = (‖ModularForm.eta ((γ • τ : ℍ) : ℂ)‖ ^ 2) ^ 2 by ring, h1]
  field_simp

theorem Bound_Phi_lt (τ : ℍ) : τ.im * ‖ModularForm.eta (τ : ℂ)‖ ^ 4 < 1 / 2 := by
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hγ
  have hpos := (γ • τ).im_pos
  have hy : 4 / 5 ≤ (γ • τ).im := by nlinarith
  rw [← Bound_Phi_invariant γ τ]
  calc (γ • τ).im * ‖ModularForm.eta ((γ • τ : ℍ) : ℂ)‖ ^ 4
      ≤ (γ • τ).im * (Real.exp (-2 * π * (γ • τ).im / 24) *
      Real.exp (Real.exp (-2 * π * (γ • τ).im) / (1 - Real.exp (-2 * π * (γ • τ).im)))) ^ 4 := by
        gcongr
        exact Bound_eta_norm_le _
    _ < 1 / 2 := Bound_real_ineq _ hy

end

section
open PowerSeries
open scoped Real MatrixGroups Manifold

theorem Bd_periodic (F : ℍ → ℂ) (c : ℕ → ℂ)
    (hF : ∀ τ : ℍ, HasSum (fun m => c m * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (F τ)) :
    Function.Periodic (F ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw1, ofComplex_apply_of_im_pos hw]
    refine (hF _).unique ?_
    have : Function.Periodic.qParam 1 (((⟨w + 1, hw1⟩ : ℍ)) : ℂ) =
        Function.Periodic.qParam 1 ((⟨w, hw⟩ : ℍ) : ℂ) := by
      simp only [Function.Periodic.qParam]
      rw [show 2 * (π : ℂ) * Complex.I * (w + 1) / (1 : ℝ) = 2 * π * Complex.I * w / (1:ℝ) + 2 * π * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [this]; exact hF _
  · push Not at hw
    have hw1 : (w + 1).im ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos hw1, ofComplex_apply_of_im_nonpos hw]

theorem Bd_coeff_eq (F : ℍ → ℂ) (c : ℕ → ℂ)
    (hF : ∀ τ : ℍ, HasSum (fun m => c m * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (F τ))
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    c n = ∫ u in (0:ℝ)..1,
      1 / Function.Periodic.qParam 1 (u + t * Complex.I) ^ n * F ⟨u + t * Complex.I, by simpa using ht⟩ := by
  have hf : ∀ τ : ℍ, HasSum (fun m => c m • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (F τ) :=
    fun τ => by simpa [smul_eq_mul] using hF τ
  have hbdd := isBoundedAtImInfty_of_hasSum_qExpansion one_pos hf
  have hper := Bd_periodic F c hF
  let _ : FunLike (ℍ → ℂ) ℍ ℂ := { coe := id, coe_injective := Function.injective_id }
  have hu := UpperHalfPlane.qExpansion_coeff_unique (F := ℍ → ℂ) F one_pos
    (analyticAt_cuspFunction_zero one_pos hper hol hbdd) hf n
  rw [hu]
  change (PowerSeries.coeff n) (qExpansion 1 F) = _
  rw [qExpansion_coeff_eq_intervalIntegral one_pos hper hol hbdd n ht]
  simp

/-- The eta product `∏ η(dw)^r` as a function on `ℂ`. -/
noncomputable def Bd_G (l : List (ℕ × ℕ)) (w : ℂ) : ℂ :=
  (l.map fun p => ModularForm.eta ((p.1 : ℂ) * w) ^ p.2).prod

theorem Bd_G_cons (a : ℕ × ℕ) (l : List (ℕ × ℕ)) (w : ℂ) :
    Bd_G (a :: l) w = ModularForm.eta ((a.1 : ℂ) * w) ^ a.2 * Bd_G l w := by
  simp [Bd_G]

theorem Bd_G_diff (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (Bd_G l) z := by
  induction l with
  | nil => exact differentiableAt_const (1 : ℂ)
  | cons a l ih =>
    have ha : 0 < a.1 := hl a (by simp)
    have ih' := ih (fun p hp => hl p (by simp [hp]))
    have hfun : Bd_G (a :: l) = fun w => ModularForm.eta ((a.1 : ℂ) * w) ^ a.2 * Bd_G l w := by
      funext w; exact Bd_G_cons a l w
    rw [hfun]
    have hm : ((a.1 : ℂ) * z) ∈ upperHalfPlaneSet := by
      show 0 < ((a.1 : ℂ) * z).im
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos (by exact_mod_cast ha) hz
    have h2 := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hm
    have hc : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta ((a.1 : ℂ) * w)) z :=
      h2.comp z (differentiableAt_id.const_mul _)
    exact (hc.pow _).mul ih'

theorem Bd_mdiff (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Bd_G l τ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := Bd_G l)
    (fun z hz => (Bd_G_diff l hl hz).differentiableWithinAt) ?_
  intro z hz
  simp [ofComplex_apply_of_im_pos hz]

theorem Bd_single (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    ‖ModularForm.eta ((d : ℂ) * τ)‖ ^ 4 * (2 * d * τ.im) ≤ 1 := by
  have hm : 0 < ((d : ℂ) * (τ : ℂ)).im := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hd) τ.im_pos
  have h := Bound_Phi_lt ⟨(d : ℂ) * τ, hm⟩
  have him : (⟨(d : ℂ) * τ, hm⟩ : ℍ).im = d * τ.im := by
    change ((d : ℂ) * (τ : ℂ)).im = _
    simp
  rw [him] at h
  change d * τ.im * ‖ModularForm.eta ((d : ℂ) * τ)‖ ^ 4 < 1 / 2 at h
  nlinarith

theorem Bd_norm4 (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1) (τ : ℍ) :
    ‖Bd_G l τ‖ ^ 4 * (l.map fun p => (2 * (p.1 : ℝ) * τ.im) ^ p.2).prod ≤ 1 := by
  induction l with
  | nil => simp [Bd_G]
  | cons a l ih =>
    have ha : 0 < a.1 := hl a (by simp)
    have ih' := ih (fun p hp => hl p (by simp [hp]))
    rw [Bd_G_cons, List.map_cons, List.prod_cons, norm_mul, norm_pow]
    have e : (‖ModularForm.eta ((a.1 : ℂ) * τ)‖ ^ a.2 * ‖Bd_G l τ‖) ^ 4 *
        ((2 * (a.1 : ℝ) * τ.im) ^ a.2 * (l.map fun p => (2 * (p.1 : ℝ) * τ.im) ^ p.2).prod) =
        (‖ModularForm.eta ((a.1 : ℂ) * τ)‖ ^ 4 * (2 * (a.1 : ℝ) * τ.im)) ^ a.2 *
        (‖Bd_G l τ‖ ^ 4 * (l.map fun p => (2 * (p.1 : ℝ) * τ.im) ^ p.2).prod) := by
      rw [mul_pow, ← pow_mul, mul_comm a.2 4, pow_mul, mul_pow]; ring
    rw [e]
    have h1 := Bd_single a.1 ha τ
    have h0 : 0 ≤ ‖ModularForm.eta ((a.1 : ℂ) * τ)‖ ^ 4 * (2 * (a.1 : ℝ) * τ.im) := by
      have := τ.im_pos; positivity
    have h2 : (‖ModularForm.eta ((a.1 : ℂ) * τ)‖ ^ 4 * (2 * (a.1 : ℝ) * τ.im)) ^ a.2 ≤ 1 :=
      pow_le_one₀ h0 h1
    have h3 : 0 ≤ ‖Bd_G l τ‖ ^ 4 * (l.map fun p => (2 * (p.1 : ℝ) * τ.im) ^ p.2).prod := by
      apply mul_nonneg (by positivity)
      apply List.prod_nonneg
      intro x hx
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      have := τ.im_pos; positivity
    calc _ ≤ 1 * 1 := mul_le_mul h2 ih' h3 zero_le_one
      _ = 1 := one_mul 1

/-- The bound `|a_n| < K n` for the coefficients of a weight-two eta product. -/
theorem Bd_main (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1)
    (h24 : 24 ∣ (l.map fun p => p.1 * p.2).sum) (P K₀ K : ℝ)
    (hP : ∀ y : ℝ, (l.map fun p => (2 * (p.1 : ℝ) * y) ^ p.2).prod = 16 * P * y ^ 4)
    (hP0 : 0 < P) (hK₀ : 0 ≤ K₀) (hnum : (Real.exp 1 * π) ^ 4 ≤ K₀ ^ 4 * P) (hK : K₀ < K)
    (n : ℕ) (hn : 1 ≤ n) : |((coeff n (etaP l) : ℤ) : ℝ)| < K * n := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := 1 / (2 * π * n) with htdef
  have ht : 0 < t := by positivity
  have hF : ∀ τ : ℍ, HasSum (fun m => ((coeff m (etaP l) : ℤ) : ℂ) *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (Bd_G l τ) := by
    intro τ
    have := etaP_hasSum l hl h24 τ
    simpa [Function.Periodic.qParam, Bd_G] using this
  have hE0 : 0 < Real.exp 1 := Real.exp_pos 1
  have key : ∀ u ∈ Set.uIoc (0:ℝ) 1,
      ‖1 / Function.Periodic.qParam 1 (u + t * Complex.I) ^ n *
        Bd_G l ((⟨u + t * Complex.I, by simpa using ht⟩ : ℍ) : ℂ)‖ ≤ K₀ * n := by
    intro u _
    set τ : ℍ := ⟨u + t * Complex.I, by simpa using ht⟩
    have him : τ.im = t := by change (u + t * Complex.I).im = t; simp
    have hq : ‖Function.Periodic.qParam 1 (u + t * Complex.I)‖ ^ n = Real.exp (-1) := by
      rw [Function.Periodic.norm_qParam, ← Real.exp_nat_mul]
      congr 1
      have : ((u : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [this, htdef]; field_simp
    rw [norm_mul, norm_div, norm_one, norm_pow, hq]
    have hs := Bd_norm4 l hl τ
    rw [hP, him] at hs
    set G := ‖Bd_G l (τ : ℂ)‖ with hG
    have hG0 : 0 ≤ G := norm_nonneg _
    rw [Real.exp_neg, one_div, inv_inv]
    have htn : t * (2 * π * n) = 1 := by rw [htdef]; field_simp
    have hpi : 0 < π := Real.pi_pos
    -- (e G)^4 ≤ (K₀ n)^4
    have h4 : (Real.exp 1 * G) ^ 4 ≤ (K₀ * n) ^ 4 := by
      have e1 : (Real.exp 1 * G) ^ 4 * (16 * P * t ^ 4) = Real.exp 1 ^ 4 * (G ^ 4 * (16 * P * t ^ 4)) := by
        ring
      have e2 : (K₀ * n) ^ 4 * (16 * P * t ^ 4) = K₀ ^ 4 * P * (t * (2 * π * n)) ^ 4 / π ^ 4 := by
        field_simp; ring
      rw [htn, one_pow, mul_one] at e2
      have hpos : 0 < 16 * P * t ^ 4 := by positivity
      refine le_of_mul_le_mul_right ?_ hpos
      rw [e1, e2, le_div_iff₀ (by positivity)]
      calc Real.exp 1 ^ 4 * (G ^ 4 * (16 * P * t ^ 4)) * π ^ 4
          ≤ Real.exp 1 ^ 4 * 1 * π ^ 4 := by gcongr
        _ = (Real.exp 1 * π) ^ 4 := by ring
        _ ≤ K₀ ^ 4 * P := hnum
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h4
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [← Bd_coeff_eq (fun τ : ℍ => Bd_G l τ) _ hF (Bd_mdiff l hl) n ht] at hint
  simp only [sub_zero, abs_one, mul_one] at hint
  have hc : |((coeff n (etaP l) : ℤ) : ℝ)| ≤ K₀ * n := by
    have : ‖(((coeff n (etaP l) : ℤ) : ℂ))‖ = |((coeff n (etaP l) : ℤ) : ℝ)| := by
      simp
    rw [← this]; exact hint
  have : K₀ * n < K * n := mul_lt_mul_of_pos_right hK (by positivity)
  linarith

theorem Bd_num : (Real.exp 1 * π) ^ 4 ≤ 5400 := by
  have he := Real.exp_one_lt_d9
  have hp := Real.pi_lt_d2
  have he0 := Real.exp_pos 1
  have hp0 := Real.pi_pos
  have h1 : Real.exp 1 * π ≤ 8.563 := by nlinarith
  have h2 : 0 ≤ Real.exp 1 * π := by positivity
  calc (Real.exp 1 * π) ^ 4 ≤ 8.563 ^ 4 := by gcongr
    _ ≤ 5400 := by norm_num

end

end EtaCurves
