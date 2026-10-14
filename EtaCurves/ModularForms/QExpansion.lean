import EtaCurves.Basic

/-!
# q-expansions

Coefficients of `q`-expansions, growth at the cusp and restriction of modular forms to subgroups.
-/

open UpperHalfPlane Complex PowerSeries
open scoped MatrixGroups Manifold

namespace EtaCurves

section
open Filter Asymptotics Topology

theorem DQ_bigO_of_coeff {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ k)
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (K : ℕ) (hc : ∀ n ≤ K, coeff n (qExpansion 1 f) = 0) :
    (⇑f) =O[atImInfty] fun τ ↦ Real.exp (-2 * Real.pi * τ.im) ^ (K + 1) := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero f one_pos hΓ
  have hord : ((K + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (cuspFunction 1 f) 0 := by
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr fun i hi => ?_
    have := hc i (by omega)
    rw [qExpansion_coeff] at this
    simpa [Nat.factorial_ne_zero] using this
  obtain ⟨g, hg, hev⟩ := (natCast_le_analyticOrderAt ha).mp hord
  have hg1 : g =O[𝓝 0] (fun _ => (1 : ℂ)) := hg.continuousAt.tendsto.isBigO_one ℂ
  have h1 : cuspFunction 1 f =O[𝓝 0] fun z ↦ z ^ (K + 1) := by
    have : (fun z : ℂ ↦ z ^ (K + 1) * g z) =O[𝓝 0] fun z ↦ z ^ (K + 1) * 1 :=
      (isBigO_refl _ _).mul hg1
    simp only [mul_one] at this
    refine IsBigO.congr' this ?_ EventuallyEq.rfl
    filter_upwards [hev] with z hz
    rw [hz, sub_zero, smul_eq_mul]
  have h2 := (h1.comp_tendsto (qParam_tendsto_atImInfty one_pos)).norm_right
  refine IsBigO.congr' h2 (Eventually.of_forall fun τ => ?_) (Eventually.of_forall fun τ => ?_)
  · exact SlashInvariantFormClass.eq_cuspFunction f τ hΓ one_ne_zero
  · simp [Function.comp, norm_pow, Function.Periodic.norm_qParam]

theorem DQ_coeff_of_bigO {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (F : ModularForm Γ k)
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (K : ℕ)
    (hF : (⇑F) =O[atImInfty] fun τ ↦ Real.exp (-2 * Real.pi * τ.im) ^ (K + 1))
    (m : ℕ) (hm : m ≤ K) : coeff m (qExpansion 1 F) = 0 := by
  obtain ⟨C, hCpos, hC⟩ := hF.exists_pos
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hC.bound
  have key : ∀ t : ℝ, max A 1 ≤ t →
      ‖coeff m (qExpansion 1 F)‖ ≤ C * Real.exp (-2 * Real.pi * t) := by
    intro t ht
    have t0 : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
    rw [ModularFormClass.qExpansion_coeff_eq_intervalIntegral F one_pos hΓ m t0]
    simp only [Complex.ofReal_one, div_one, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * Real.exp (-2 * Real.pi * t)) ?_).trans (le_of_eq ?_)
    · intro u _
      have hb := hA ⟨u + t * Complex.I, by simpa using t0⟩ (by
        simp only [UpperHalfPlane.im]; simp; exact le_trans (le_max_left _ _) ht)
      have hq : ‖Function.Periodic.qParam 1 (u + t * Complex.I)‖ = Real.exp (-2 * Real.pi * t) := by
        rw [Function.Periodic.norm_qParam]; simp
      set e := Real.exp (-2 * Real.pi * t) with he
      have e0 : 0 < e := Real.exp_pos _
      have e1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
      have hb' : ‖F ⟨u + t * Complex.I, by simpa using t0⟩‖ ≤ C * e ^ (K + 1) := by
        refine hb.trans (le_of_eq ?_)
        congr 1
        simp only [UpperHalfPlane.im]
        simp [he]
      rw [norm_mul, norm_div, norm_one, norm_pow, hq]
      have hpow : e ^ (K + 1) ≤ e ^ m * e := by
        rw [← pow_succ]; exact pow_le_pow_of_le_one e0.le e1 (by omega)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (pow_pos e0 m)]
      nlinarith
    · simp
  have ht : Tendsto (fun t : ℝ => C * Real.exp (-2 * Real.pi * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -2 * Real.pi * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul C
  have := ge_of_tendsto ht (eventually_atTop.mpr ⟨max A 1, key⟩)
  exact norm_le_zero_iff.mp this

end

section
open scoped ModularForm Pointwise

/-- A modular form for `Γ` as a modular form for a subgroup `Γ'`. -/
noncomputable def DBasic_restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ k)
    (h : Γ' ≤ Γ) : ModularForm Γ' k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (h hγ)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono h)

theorem DBasic_coe_restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ k)
    (h : Γ' ≤ Γ) : ⇑(DBasic_restrict f h) = ⇑f := rfl

/-- The discriminant `Δ` as a modular form of level 1. -/
noncomputable def DBasic_DeltaMF : ModularForm 𝒮ℒ 12 :=
  ModularFormClass.modularForm CuspForm.discriminant

theorem DBasic_E4_hasSum (τ : ℍ) :
    HasSum (fun n : ℕ => ((coeff n E4z : ℤ) : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (ModularForm.E₄ τ) := by
  have := ModularForm.hasSum_qExpansion (f := ModularForm.E₄) one_pos one_mem_strictPeriods_SL τ
  convert this using 3 with n
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩,
    bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  simp only [E4z, coeff_mk]
  split_ifs <;> push_cast <;> norm_num

theorem DBasic_D_bdd (G : ℍ → ℂ) (hG : MDiff G) (hb : IsBoundedAtImInfty G) :
    IsBoundedAtImInfty (Derivative.normalizedDerivOfComplex G) := by
  rw [isBoundedAtImInfty_iff] at hb ⊢
  obtain ⟨M, A, hM⟩ := hb
  have hd := UpperHalfPlane.mdifferentiable_iff.mp hG
  refine ⟨‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * (M / (1 / 2)), max A 0 + 1, fun z hz => ?_⟩
  simp only [Derivative.normalizedDerivOfComplex, norm_mul]
  gcongr
  have hzim : max A 0 + 1 ≤ (z : ℂ).im := hz
  have hball : ∀ w ∈ Metric.closedBall (z : ℂ) (1 / 2), max A 0 + 1 / 2 ≤ w.im := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have := Complex.abs_im_le_norm (w - (z : ℂ))
    rw [sub_im] at this
    have := (abs_le.mp (this.trans hw)).1
    linarith
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 2)
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    refine hd.mono fun w hw => ?_
    have := hball w hw
    show 0 < w.im
    have := le_max_right A 0
    linarith
  · intro w hw
    have hw' := hball w (Metric.sphere_subset_closedBall hw)
    have hpos : 0 < w.im := by have := le_max_right A 0; linarith
    rw [Function.comp_apply]
    apply hM
    rw [UpperHalfPlane.im, ofComplex_apply_of_im_pos hpos]
    have := le_max_left A 0
    show A ≤ w.im
    linarith

theorem DBasic_summable_norm (c : ℕ → ℂ)
    (hc : ∀ τ : ℍ, Summable (fun n : ℕ => c n * Function.Periodic.qParam 1 (τ : ℂ) ^ n)) (τ : ℍ) :
    Summable (fun n : ℕ => ‖c n * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖) := by
  let τ2 : ℍ := ⟨(τ : ℂ) / 2, by simpa using τ.im_pos⟩
  set q2 := Function.Periodic.qParam 1 (τ2 : ℂ)
  have hq : Function.Periodic.qParam 1 (τ : ℂ) = q2 ^ 2 := by
    simp only [q2, Function.Periodic.qParam, ← Complex.exp_nat_mul, τ2]
    congr 1
    push_cast
    ring
  have hq2 : ‖q2‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ2.im_pos
  obtain ⟨C, hC⟩ := ((hc τ2).tendsto_atTop_zero.norm).bddAbove_range
  have hC' : ∀ n, ‖c n * q2 ^ n‖ ≤ C := fun n => hC ⟨n, rfl⟩
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q2) hq2).mul_left C)
  rw [hq, ← pow_mul, pow_mul', pow_two, ← mul_assoc, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC' n) (pow_nonneg (norm_nonneg _) _)

theorem DBasic_hasSum_mul (a b : ℕ → ℂ) (x A B : ℂ)
    (ha : HasSum (fun n : ℕ => a n * x ^ n) A) (hb : HasSum (fun n : ℕ => b n * x ^ n) B)
    (ha' : Summable (fun n : ℕ => ‖a n * x ^ n‖)) (hb' : Summable (fun n : ℕ => ‖b n * x ^ n‖)) :
    HasSum (fun n : ℕ => (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2) * x ^ n) (A * B) := by
  have e : ∀ n : ℕ, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2) * x ^ n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (a p.1 * x ^ p.1) * (b p.2 * x ^ p.2) := by
    intro n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, pow_add]
    ring
  simp_rw [e]
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm ha' hb').of_norm
  have h2 := hs.hasSum
  rwa [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha' hb', ha.tsum_eq,
    hb.tsum_eq] at h2

theorem DBasic_E2_hasSum (τ : ℍ) :
    HasSum (fun n : ℕ => ((coeff n E2z : ℤ) : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (EisensteinSeries.E2 τ) := by
  have := EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  convert this using 2 with n
  simp only [E2z, coeff_mk, Function.Periodic.qParam, smul_eq_mul]
  split_ifs <;> push_cast <;> simp

end

end EtaCurves
