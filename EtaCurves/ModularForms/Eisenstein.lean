import EtaCurves.ModularForms.QExpansion
import EtaCurves.PowerSeries.Truncation

/-!
# Eisenstein series

The weight-two combinations `∑ c_d E₂(dτ)`, the forms `E₄(dτ)` on `Γ₀(N)` and the Serre derivative.
-/

open PowerSeries

namespace EtaCurves

section
open UpperHalfPlane Complex
open scoped MatrixGroups Manifold ModularForm Pointwise

/-- `∑ σ_k(n) q^{dn}`, for `d ≠ 0`. -/
def sigk (k d : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if n ≠ 0 ∧ d ∣ n then ((ArithmeticFunction.sigma k (n / d) : ℕ) : ℤ) else 0

theorem Es_isQN_of_hasSum {N : ℕ} {k : ℤ} (f : ModularForm (Gam N) k) (s : ℤ⟦X⟧)
    (h : ∀ τ : ℍ, HasSum (fun n : ℕ => ((coeff n s : ℤ) : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n) (f τ)) :
    IsQN N k s := by
  refine ⟨f, ?_⟩
  ext n
  rw [coeff_map]
  exact (ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_Gam N) (f := f)
    (c := fun n => ((coeff n s : ℤ) : ℂ)) h n).symm

/-- A modular form on `Γ₀(N)` from a function with the transformation law, holomorphy and
boundedness at the cusps. -/
noncomputable def Es_mk (N : ℕ) [NeZero N] {k : ℤ} (F : ℍ → ℂ)
    (hslash : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, F ∣[k] γ = F) (hol : MDiff F)
    (hb : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (F ∣[k] γ)) : ModularForm (Gam N) k where
  toFun := F
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    exact hslash g hg
  holo' := hol
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ => hb γ

/-- A modular form for `Γ` as a modular form for a subgroup `Γ'`. -/
noncomputable def Es_restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ k)
    (h : Γ' ≤ Γ) : ModularForm Γ' k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (h hγ)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono h)

theorem Es_coe_restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ k)
    (h : Γ' ≤ Γ) : ⇑(Es_restrict f h) = ⇑f := rfl

/-- The matrix `diag(d, 1)`, or the identity for `d = 0`. -/
noncomputable def Es_g (d : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(max d 1 : ℕ), 0; 0, 1] (by
    rw [Matrix.det_fin_two_of]; simp only [mul_one, mul_zero, sub_zero]
    exact Nat.cast_ne_zero.mpr (by omega))

theorem Es_g_val (d : ℕ) (hd : 0 < d) :
    (Es_g d : Matrix (Fin 2) (Fin 2) ℝ) = !![(d : ℝ), 0; 0, 1] := by
  rw [Es_g, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, max_eq_left hd]

theorem Es_g_det (d : ℕ) (hd : 0 < d) : ((Es_g d).det : ℝ) = d := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Es_g_val d hd]; simp [Matrix.det_fin_two]

theorem Es_g_denom (d : ℕ) (hd : 0 < d) (τ : ℍ) : denom (Es_g d) (τ : ℂ) = 1 := by
  simp [denom, Es_g_val d hd]

theorem Es_g_smul (d : ℕ) (hd : 0 < d) (τ : ℍ) : ((Es_g d • τ : ℍ) : ℂ) = d * τ := by
  rw [coe_smul_of_det_pos (by rw [Es_g_det d hd]; exact_mod_cast hd), Es_g_denom d hd]
  simp [num, Es_g_val d hd]

theorem Es_slash_g (d : ℕ) (hd : 0 < d) (f : ℍ → ℂ) (k : ℤ) (τ : ℍ) :
    (f ∣[k] Es_g d) τ = (d : ℂ) ^ (k - 1) * f (Es_g d • τ) := by
  rw [ModularForm.slash_apply, Es_g_denom d hd, Es_g_det d hd]
  have h : (0:ℝ) < (Es_g d : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Es_g_det d hd]; exact_mod_cast hd
  simp [σ, h]
  ring

theorem Es_le_conj {M N d : ℕ} (hd : 0 < d) (hN : d * M ∣ N) :
    Gam N ≤ ConjAct.toConjAct (Es_g d)⁻¹ • Gam M := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  rw [SetLike.mem_coe, CongruenceSubgroup.Gamma0_mem] at hγ
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hγ
  obtain ⟨u, hu⟩ := hN
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, d * γ 0 1; M * u * t, γ 1 1], by
    rw [Matrix.det_fin_two]; simp; rw [ht, hu] at hdet; push_cast at hdet; linear_combination hdet⟩
  have hγ' : γ' ∈ CongruenceSubgroup.Gamma0 M := by
    rw [CongruenceSubgroup.Gamma0_mem]; simp [γ']
  refine ⟨γ', hγ', ?_⟩
  rw [_root_.eq_mul_inv_iff_mul_eq]
  have key : ∀ (g : SL(2, ℤ)) i j, (Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) i j = ((g i j : ℤ) : ℝ) :=
    fun _ _ _ => rfl
  ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, key, Es_g_val d hd]
  fin_cases i <;> fin_cases j <;> simp [γ', ht, hu] <;> ring

theorem Es_qParam_g (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    Function.Periodic.qParam 1 ((Es_g d • τ : ℍ) : ℂ) = Function.Periodic.qParam 1 (τ : ℂ) ^ d := by
  simp only [Function.Periodic.qParam, Es_g_smul d hd, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem Es_hasSum_expand (d : ℕ) (hd : 0 < d) (s : ℤ⟦X⟧) (x A : ℂ)
    (h : HasSum (fun n : ℕ => ((coeff n s : ℤ) : ℂ) * (x ^ d) ^ n) A) :
    HasSum (fun n : ℕ => ((coeff n (expand d hd.ne' s) : ℤ) : ℂ) * x ^ n) A := by
  have hinj : Function.Injective (fun m : ℕ => d * m) := fun a b hab => by
    simpa [hd.ne'] using hab
  rw [← hinj.hasSum_iff]
  · convert h using 1
    ext m
    simp [pow_mul, coeff_expand_mul]
  · intro n hn
    have : ¬ d ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    simp [coeff_expand_of_not_dvd _ _ _ this]

/-- `f(τ) ↦ f(dτ)` takes level `M` to level `N` when `d M ∣ N`. -/
theorem IsQN.expand {M N d : ℕ} [NeZero M] [NeZero N] (hd : 0 < d) {k : ℤ} {s : ℤ⟦X⟧}
    (hs : IsQN M k s) (hN : d * M ∣ N) : IsQN N k (expand d hd.ne' s) := by
  obtain ⟨f, hf⟩ := hs
  refine Es_isQN_of_hasSum (((d : ℂ) ^ (k - 1))⁻¹ •
    Es_restrict (ModularForm.translate f (Es_g d)) (Es_le_conj hd hN)) _ (fun τ => ?_)
  have h := ModularForm.hasSum_qExpansion (f := f) one_pos (one_mem_Gam M) (Es_g d • τ)
  rw [hf, Es_qParam_g d hd] at h
  have e : (((d : ℂ) ^ (k - 1))⁻¹ •
      Es_restrict (ModularForm.translate f (Es_g d)) (Es_le_conj hd hN)) τ = f (Es_g d • τ) := by
    rw [smul_apply, Es_coe_restrict, ModularForm.coe_translate, Es_slash_g d hd, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ (by exact_mod_cast hd.ne')), one_mul]
  rw [e]
  apply Es_hasSum_expand d hd s _ _
  simpa [coeff_map] using h

theorem IsQN.mono {M N : ℕ} [NeZero M] [NeZero N] {k : ℤ} {s : ℤ⟦X⟧}
    (hs : IsQN M k s) (hN : M ∣ N) : IsQN N k s := by
  have := hs.expand one_pos (by simpa using hN)
  simpa using this

theorem Es_expand_sigk (k d : ℕ) (hd : 0 < d) : expand d hd.ne' (sigk k 1) = sigk k d := by
  ext n
  rw [coeff_expand]
  simp only [sigk, coeff_mk]
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [if_pos (dvd_mul_right d m), Nat.mul_div_cancel_left _ hd, Nat.div_one]
    simp [hd.ne']
  · rw [if_neg h, if_neg (fun h' => h h'.2)]

theorem Es_gam_le (N : ℕ) : Gam N ≤ 𝒮ℒ := by
  rintro _ ⟨g, -, rfl⟩
  exact ⟨g, rfl⟩

theorem Es_E4z : E4z = 1 + 240 * sigk 3 1 := by
  ext n
  rw [E4z, sigk, coeff_mk, map_add, ← map_ofNat (C (R := ℤ)) 240, coeff_C_mul, coeff_mk, coeff_one]
  rcases n with _ | n <;> simp

theorem IsQN_E4_one : IsQN 1 4 (1 + 240 * sigk 3 1) :=
  Es_isQN_of_hasSum (Es_restrict ModularForm.E₄ (Es_gam_le 1)) _
    (by rw [← Es_E4z]; exact DBasic_E4_hasSum)

theorem IsQN_E4d (N d : ℕ) [NeZero N] (hd : d ∣ N) : IsQN N 4 (1 + 240 * sigk 3 d) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne N))
  refine (IsQN_E4_one.expand hd0 (by simpa using hd)).congr ?_
  rw [map_add, map_mul, Es_expand_sigk 3 d hd0, map_one, map_ofNat]

end

section
open UpperHalfPlane Complex
open scoped MatrixGroups Manifold ModularForm Pointwise
open EisensteinSeries

theorem Es_sub_slash (k : ℤ) (g : GL (Fin 2) ℝ) (f f' : ℍ → ℂ) :
    (f - f') ∣[k] g = f ∣[k] g - f' ∣[k] g := by
  rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, ← sub_eq_add_neg]

theorem Es_D2_bdd (γ : SL(2, ℤ)) : IsBoundedAtImInfty (D2 γ) := by
  rw [isBoundedAtImInfty_iff]
  refine ⟨2 * Real.pi, 1, fun z hz => ?_⟩
  by_cases hc : γ 1 0 = 0
  · simp [D2, hc, Real.pi_pos.le]
  have hc' : (0 : ℝ) < |((γ 1 0 : ℤ) : ℝ)| := by positivity
  have h1 : |((γ 1 0 : ℤ) : ℝ)| * z.im ≤ ‖denom γ z‖ := by
    have := Complex.abs_im_le_norm (denom γ z)
    have e : (denom γ z).im = ((γ 1 0 : ℤ) : ℝ) * z.im := by
      simp [denom]
    rw [e, abs_mul, abs_of_pos z.im_pos] at this
    exact this
  have hz1 : 1 ≤ z.im := hz
  have h2 : |((γ 1 0 : ℤ) : ℝ)| ≤ ‖denom γ z‖ := by nlinarith
  rw [D2, norm_div]
  have hn : 0 < ‖denom γ z‖ := norm_pos_iff.mpr (denom_ne_zero _ z)
  rw [div_le_iff₀ hn]
  have : ‖2 * (Real.pi : ℂ) * Complex.I * ((γ 1 0 : ℤ) : ℂ)‖ = 2 * Real.pi * |((γ 1 0 : ℤ) : ℝ)| := by
    simp [abs_of_pos Real.pi_pos]
  rw [this]
  have := Real.pi_pos
  nlinarith

theorem Es_E2_slash_bdd (γ : SL(2, ℤ)) : IsBoundedAtImInfty (E2 ∣[(2 : ℤ)] γ) := by
  rw [E2_slash_action]
  exact isBoundedAtImInfty_E2.sub ((Es_D2_bdd γ).smul _)

theorem Es_E2_bddAt {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) : OnePoint.IsBoundedAt c E2 2 := by
  rw [OnePoint.isBoundedAt_iff_exists_SL2Z hc]
  obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc
  exact ⟨γ, rfl, Es_E2_slash_bdd γ⟩

theorem Es_conj_exists {d : ℕ} (hd : 0 < d) (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 d) :
    ∃ γ' : SL(2, ℤ), Es_g d * (γ : GL (Fin 2) ℝ) = (γ' : GL (Fin 2) ℝ) * Es_g d ∧
      (d : ℤ) * γ' 1 0 = γ 1 0 ∧ γ' 1 1 = γ 1 1 := by
  rw [CongruenceSubgroup.Gamma0_mem] at hγ
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hγ
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, d * γ 0 1; t, γ 1 1], by
    rw [Matrix.det_fin_two]; simp; rw [ht] at hdet; linear_combination hdet⟩
  refine ⟨γ', ?_, by simp [γ', ht], by simp [γ']⟩
  have key : ∀ (g : SL(2, ℤ)) i j, (g : GL (Fin 2) ℝ) i j = ((g i j : ℤ) : ℝ) :=
    fun _ _ _ => rfl
  ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, key, Es_g_val d hd]
  fin_cases i <;> fin_cases j <;> simp [γ', ht] <;> ring

theorem Es_D2_slash {d : ℕ} (hd : 0 < d) (γ γ' : SL(2, ℤ)) (h10 : (d : ℤ) * γ' 1 0 = γ 1 0)
    (h11 : γ' 1 1 = γ 1 1) : D2 γ' ∣[(2 : ℤ)] Es_g d = D2 γ := by
  funext τ
  rw [Es_slash_g d hd]
  simp only [D2]
  have e : denom γ' ((Es_g d • τ : ℍ) : ℂ) = denom γ τ := by
    rw [Es_g_smul d hd]
    simp only [denom]
    have h10' : (d : ℂ) * ((γ' 1 0 : ℤ) : ℂ) = ((γ 1 0 : ℤ) : ℂ) := by exact_mod_cast h10
    simp [← h10', h11]; ring
  rw [e]
  have hn := denom_ne_zero γ τ
  have h10' : (d : ℂ) * ((γ' 1 0 : ℤ) : ℂ) = ((γ 1 0 : ℤ) : ℂ) := by exact_mod_cast h10
  simp only [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one]
  rw [← h10']
  field_simp

/-- The function `E₂ ∣₂ diag(d, 1) - E₂`. -/
noncomputable def Es_E2dF (d : ℕ) : ℍ → ℂ := E2 ∣[(2 : ℤ)] Es_g d - E2

theorem Es_E2dF_slash {d : ℕ} (hd : 0 < d) (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 d) :
    Es_E2dF d ∣[(2 : ℤ)] γ = Es_E2dF d := by
  obtain ⟨γ', hg, h10, h11⟩ := Es_conj_exists hd γ hγ
  rw [Es_E2dF, ModularForm.SL_slash, Es_sub_slash, ← SlashAction.slash_mul, hg,
    SlashAction.slash_mul, ← ModularForm.SL_slash, ← ModularForm.SL_slash, E2_slash_action,
    E2_slash_action, Es_sub_slash, ModularForm.smul_slash, Es_D2_slash hd γ γ' h10 h11]
  have : ∀ x, σ (Es_g d) x = x := by
    intro x; rw [σ, if_pos (by rw [Es_g_det d hd]; exact_mod_cast hd)]; rfl
  rw [this]
  abel

theorem Es_E2dF_mdiff (d : ℕ) : MDiff (Es_E2dF d) :=
  (E2_mdifferentiable.slash _ _).sub E2_mdifferentiable

theorem Es_conj_le_SL {d : ℕ} (hd : 0 < d) : ConjAct.toConjAct (Es_g d) • Gam d ≤ 𝒮ℒ := by
  intro x hx
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx
  have := Es_le_conj (M := 1) hd (by simp) hx
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv, smul_inv_smul] at this
  exact Es_gam_le 1 this

theorem Es_E2dF_bdd {d : ℕ} (hd : 0 < d) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (Es_E2dF d ∣[(2 : ℤ)] γ) := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [Es_E2dF, ModularForm.SL_slash, Es_sub_slash, ← SlashAction.slash_mul]
  suffices h : IsBoundedAtImInfty (E2 ∣[(2 : ℤ)] (Es_g d * (γ : GL (Fin 2) ℝ))) from
    h.sub (Es_E2_slash_bdd γ)
  rw [← OnePoint.isBoundedAt_iff rfl]
  apply Es_E2_bddAt
  rw [mul_smul]
  have h0 : IsCusp ((γ : GL (Fin 2) ℝ) • OnePoint.infty) (Gam d) := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
    exact ⟨γ, rfl⟩
  exact (h0.smul (Es_g d)).mono (Es_conj_le_SL hd)

/-- `Es_E2dF d` as a modular form on `Γ₀(d)`. -/
noncomputable def Es_E2dMF (d : ℕ) [NeZero d] : ModularForm (Gam d) 2 :=
  Es_mk d (Es_E2dF d) (Es_E2dF_slash (Nat.pos_of_ne_zero (NeZero.ne d))) (Es_E2dF_mdiff d)
    (Es_E2dF_bdd (Nat.pos_of_ne_zero (NeZero.ne d)))

theorem Es_E2z : E2z = 1 - 24 * sigk 1 1 := by
  ext n
  rw [E2z, sigk, coeff_mk, map_sub, ← map_ofNat (C (R := ℤ)) 24, coeff_C_mul, coeff_mk, coeff_one]
  rcases n with _ | n <;> simp

theorem IsQN_E2d (d : ℕ) [NeZero d] :
    IsQN d 2 ((d : ℤ⟦X⟧) * (1 - 24 * sigk 1 d) - (1 - 24 * sigk 1 1)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have key : IsQN d 2 (((d : ℤ) : ℤ⟦X⟧) * expand d hd.ne' E2z - E2z) := by
    refine Es_isQN_of_hasSum (Es_E2dMF d) _ (fun τ => ?_)
    have h1 := DBasic_E2_hasSum (Es_g d • τ)
    rw [Es_qParam_g d hd] at h1
    have h2 := ((Es_hasSum_expand d hd _ _ _ h1).mul_left (d : ℂ)).sub (DBasic_E2_hasSum τ)
    have e : (Es_E2dMF d) τ = (d : ℂ) * E2 (Es_g d • τ) - E2 τ := by
      show Es_E2dF d τ = _
      rw [Es_E2dF, Pi.sub_apply, Es_slash_g d hd]
      norm_num
    rw [e]
    refine h2.congr_fun (fun n => ?_)
    rw [map_sub, ← map_intCast (C (R := ℤ)), coeff_C_mul]
    push_cast
    ring
  refine key.congr ?_
  rw [← Es_expand_sigk 1 d hd, Es_E2z]
  simp [map_ofNat]

/-- `d E₂(dτ) - E₂(τ)` as a `q`-series. -/
noncomputable def Es_T (d : ℕ) : ℤ⟦X⟧ := (d : ℤ⟦X⟧) * (1 - 24 * sigk 1 d) - (1 - 24 * sigk 1 1)

theorem Es_comb_isQN (N : ℕ) [NeZero N] (l : List (ℕ × ℤ)) (hd : ∀ p ∈ l, 0 < p.1 ∧ p.1 ∣ N) :
    IsQN N 2 (l.map fun p => (((p.2 * ((N / p.1 : ℕ) : ℤ) : ℤ)) : ℤ⟦X⟧) * Es_T p.1).sum := by
  induction l with
  | nil => simpa using IsQN.zero (N := N) 2
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons]
    refine IsQN.add ?_ (ih fun q hq => hd q (List.mem_cons_of_mem _ hq))
    have hp := hd p List.mem_cons_self
    have : NeZero p.1 := ⟨hp.1.ne'⟩
    exact ((IsQN_E2d p.1).mono hp.2).intCast_mul _

theorem Es_comb_eq (N : ℕ) (l : List (ℕ × ℤ)) (hd : ∀ p ∈ l, p.1 ∣ N) :
    (l.map fun p => (((p.2 * ((N / p.1 : ℕ) : ℤ) : ℤ)) : ℤ⟦X⟧) * Es_T p.1).sum =
      (((l.map fun p => p.2 * ((N / p.1 : ℕ) : ℤ)).sum : ℤ) : ℤ⟦X⟧) * (24 * sigk 1 1 - 1) +
      (N : ℤ⟦X⟧) * (((l.map fun p => p.2).sum : ℤ) : ℤ⟦X⟧) -
      24 * (N : ℤ⟦X⟧) * (l.map fun p => ((p.2 : ℤ) : ℤ⟦X⟧) * sigk 1 p.1).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ih' := ih fun q hq => hd q (List.mem_cons_of_mem _ hq)
    have hp : ((p.2 : ℤ) : ℤ⟦X⟧) * (((N / p.1 : ℕ) : ℤ) : ℤ⟦X⟧) * (p.1 : ℤ⟦X⟧) =
        ((p.2 : ℤ) : ℤ⟦X⟧) * (N : ℤ⟦X⟧) := by
      have h := hd p List.mem_cons_self
      have e : ((N / p.1 : ℕ) : ℤ⟦X⟧) * (p.1 : ℤ⟦X⟧) = (N : ℤ⟦X⟧) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel h]
      rw [mul_assoc, Int.cast_natCast, e]
    rw [Es_T]
    push_cast at ih' hp ⊢
    linear_combination (1 - 24 * sigk 1 p.1) * hp + ih'

theorem IsQN_E2comb (N : ℕ) [NeZero N] (l : List (ℕ × ℤ)) (c0 : ℤ)
    (hd : ∀ p ∈ l, 0 < p.1 ∧ p.1 ∣ N) (h1 : (l.map fun p => p.2 * ((N / p.1 : ℕ) : ℤ)).sum = 0)
    (h0 : 24 * c0 + (l.map fun p => p.2).sum = 0) :
    IsQN N 2 (C c0 + (l.map fun p => (C p.2) * sigk 1 p.1).sum) := by
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine IsQN.of_intCast_mul (-24 * N) (by simpa using hN) ?_
  refine (Es_comb_isQN N l hd).congr ?_
  rw [Es_comb_eq N l (fun p hp => (hd p hp).2), h1]
  have h0' : 24 * (c0 : ℤ⟦X⟧) + (((l.map fun p => p.2).sum : ℤ) : ℤ⟦X⟧) = 0 := by
    exact_mod_cast congrArg (Int.cast (R := ℤ⟦X⟧)) h0
  simp only [eq_intCast]
  push_cast at h0' ⊢
  linear_combination (N : ℤ⟦X⟧) * h0'

end

section
open UpperHalfPlane Complex
open scoped MatrixGroups Manifold ModularForm Pointwise
open EisensteinSeries Filter Topology

theorem Es_qParam_pow (z : ℂ) (n : ℕ) :
    Function.Periodic.qParam 1 z ^ n = Complex.exp (2 * Real.pi * Complex.I * n * z) := by
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A `q`-series can be differentiated term by term. -/
theorem Es_D_hasSum (c : ℕ → ℂ) (F : ℍ → ℂ)
    (hF : ∀ τ : ℍ, HasSum (fun n : ℕ => c n * Function.Periodic.qParam 1 (τ : ℂ) ^ n) (F τ)) (τ : ℍ) :
    HasSum (fun n : ℕ => ((n : ℂ) * c n) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (Derivative.normalizedDerivOfComplex F τ) := by
  set G : ℕ → ℂ → ℂ := fun n w => c n * Complex.exp (2 * Real.pi * Complex.I * n * w) with hG
  set r := τ.im / 2 with hr
  have r0 : 0 < r := by have := τ.im_pos; rw [hr]; linarith
  let U := Metric.ball (τ : ℂ) r
  have hU : ∀ w ∈ U, r ≤ w.im := by
    intro w hw
    have := Complex.abs_im_le_norm (w - (τ : ℂ))
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [sub_im] at this
    have := (abs_le.mp (this.trans hw.le)).1
    have : (τ : ℂ).im = τ.im := rfl
    linarith
  let τ0 : ℍ := ⟨r * Complex.I, by simpa using r0⟩
  have hsum := DBasic_summable_norm c (fun τ => (hF τ).summable) τ0
  have hd := hasSum_deriv_of_summable_norm (F := G) (U := U) hsum
    (fun n => by
      intro w _
      exact ((((hasDerivAt_id w).const_mul (2 * Real.pi * Complex.I * n)).cexp).const_mul (c n)
        |>.differentiableAt.differentiableWithinAt))
    Metric.isOpen_ball
    (fun n w hw => by
      rw [hG]; dsimp only
      rw [← Es_qParam_pow, norm_mul, norm_mul, norm_pow, norm_pow, Function.Periodic.norm_qParam,
        Function.Periodic.norm_qParam]
      have : (τ0 : ℂ).im = r := by simp [τ0]
      rw [this]
      have h1 := hU w hw
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr ?_) n) (norm_nonneg _)
      have := Real.pi_pos
      simp only [div_one]
      nlinarith)
    (Metric.mem_ball_self r0)
  have heq : (F ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] fun w => ∑' n, G n w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self r0)] with w hw
    have hw0 : 0 < w.im := lt_of_lt_of_le r0 (hU w hw)
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw0]
    rw [← (hF ⟨w, hw0⟩).tsum_eq]
    congr 1; funext n
    rw [hG]; dsimp only
    rw [Es_qParam_pow]
  unfold Derivative.normalizedDerivOfComplex
  rw [heq.deriv_eq]
  refine (hd.mul_left (2 * Real.pi * Complex.I)⁻¹).congr_fun (fun n => ?_)
  have h1 : deriv (G n) (τ : ℂ) = c n * (Complex.exp (2 * Real.pi * Complex.I * n * (τ : ℂ)) *
      (2 * Real.pi * Complex.I * n)) := by
    have := (((hasDerivAt_id (τ : ℂ)).const_mul (2 * Real.pi * Complex.I * n)).cexp).const_mul (c n)
    rw [hG]
    simpa using this.deriv
  rw [h1, Es_qParam_pow]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem Es_slash_SL {N : ℕ} {k : ℤ} (f : ModularForm (Gam N) k) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) : (⇑f) ∣[k] γ = ⇑f :=
  f.slash_action_eq' _ ⟨γ, hγ, rfl⟩

theorem Es_serre_bdd {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gam N) k) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (((12 : ℂ) • Derivative.serreDerivative (k : ℂ) f) ∣[k + 2] γ) := by
  rw [ModularForm.SL_smul_slash]
  have hf : MDiff (⇑f) := f.holo'
  rw [Derivative.serreDerivative_slash_equivariant hf]
  have hG : IsBoundedAtImInfty ((⇑f) ∣[k] γ) := ModularFormClass.bdd_at_infty_slash f γ
  have hGd : MDiff ((⇑f) ∣[k] γ) := by
    rw [ModularForm.SL_slash]; exact hf.slash _ _
  have hD := DBasic_D_bdd _ hGd hG
  have e2 : Derivative.serreDerivative (k : ℂ) ((⇑f) ∣[k] γ) =
      Derivative.normalizedDerivOfComplex ((⇑f) ∣[k] γ) +
        (-((k : ℂ) * 12⁻¹)) • (E2 * ((⇑f) ∣[k] γ)) := by
    funext z
    simp only [Derivative.serreDerivative_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul]
    ring
  rw [e2]
  exact Filter.BoundedAtFilter.smul _ (hD.add ((isBoundedAtImInfty_E2.mul hG).smul _))

/-- `12` times the Serre derivative, as a map of modular forms on `Γ₀(N)`. -/
noncomputable def Es_serreMF {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gam N) k) :
    ModularForm (Gam N) (k + 2) :=
  Es_mk N ((12 : ℂ) • Derivative.serreDerivative (k : ℂ) f)
    (fun γ hγ => by
      rw [ModularForm.SL_smul_slash]
      exact congrArg _ (Derivative.serreDerivative_slash_invariant f.holo' (Es_slash_SL f γ hγ)))
    ((Derivative.serreDerivative_mdifferentiable _ f.holo').const_smul (12 : ℂ))
    (Es_serre_bdd f)

theorem IsQN.serre {N : ℕ} [NeZero N] {k : ℤ} {s : ℤ⟦X⟧} (hs : IsQN N k s) :
    IsQN N (k + 2) (12 * (X * PowerSeries.derivative ℤ s) - (k : ℤ⟦X⟧) * E2z * s) := by
  obtain ⟨f, hf⟩ := hs
  have hfs : ∀ τ : ℍ, HasSum (fun n : ℕ => ((coeff n s : ℤ) : ℂ) *
      Function.Periodic.qParam 1 (τ : ℂ) ^ n) (f τ) := by
    intro τ
    have h := ModularForm.hasSum_qExpansion (f := f) one_pos (one_mem_Gam N) τ
    rw [hf] at h
    simpa [coeff_map] using h
  refine Es_isQN_of_hasSum (Es_serreMF f) _ (fun τ => ?_)
  have hD := Es_D_hasSum _ _ hfs τ
  have hM := DBasic_hasSum_mul (fun n => ((coeff n E2z : ℤ) : ℂ))
    (fun n => ((coeff n s : ℤ) : ℂ)) _ _ _ (DBasic_E2_hasSum τ) (hfs τ)
    (DBasic_summable_norm _ (fun τ => (DBasic_E2_hasSum τ).summable) τ)
    (DBasic_summable_norm _ (fun τ => (hfs τ).summable) τ)
  have e : (Es_serreMF f) τ = 12 * Derivative.normalizedDerivOfComplex f τ -
      (k : ℂ) * (E2 τ * f τ) := by
    show ((12 : ℂ) • Derivative.serreDerivative (k : ℂ) f) τ = _
    simp only [Pi.smul_apply, smul_eq_mul, Derivative.serreDerivative_apply]
    ring
  rw [e]
  refine ((hD.mul_left 12).sub (hM.mul_left (k : ℂ))).congr_fun (fun n => ?_)
  have e1 : coeff n (12 * (X * PowerSeries.derivative ℤ s) - (k : ℤ⟦X⟧) * E2z * s) =
      12 * ((n : ℤ) * coeff n s) - k * coeff n (E2z * s) := by
    rw [map_sub, ← map_ofNat (C (R := ℤ)) 12, coeff_C_mul, ← map_intCast (C (R := ℤ)), mul_assoc,
      coeff_C_mul, ← T_coeff_th]
    rfl
  rw [e1, coeff_mul]
  push_cast
  ring

end

theorem trC_sigk (L k d : ℕ) :
    trC L (sigk k d) = genC L fun n => if n ≠ 0 ∧ n % d = 0 then sigL k (n / d) else 0 :=
  trC_sig L k d

theorem trC_serre (L : ℕ) (k : ℤ) (s : ℤ⟦X⟧) :
    trC L (12 * (PowerSeries.X * derivative ℤ s) - (k : ℤ⟦X⟧) * E2z * s) =
      subC (smulC 12 (thC (trC L s))) (mulC (smulC k (trC L E2z)) (trC L s)) := by
  rw [trC_sub, show (12 : ℤ⟦X⟧) = ((12 : ℤ) : ℤ⟦X⟧) by norm_num, trC_smul, trC_th, trC_mul, trC_smul]

theorem IsQN_S3d (N d : ℕ) [NeZero N] (hd : d ∣ N) : IsQN N 4 (sigk 3 d - sigk 3 1) := by
  have h := (IsQN_E4d N d hd).sub (IsQN_E4d N 1 (one_dvd N))
  refine IsQN.of_intCast_mul 240 (by norm_num) (h.congr ?_)
  push_cast; ring

theorem IsQN_G2 (N : ℕ) [NeZero N] (c0 : ℤ) (l : List (ℕ × ℤ))
    (hd : ∀ p ∈ l, 0 < p.1 ∧ p.1 ∣ N) (h1 : (l.map fun p => p.2 * ((N / p.1 : ℕ) : ℤ)).sum = 0)
    (h0 : 24 * c0 + (l.map fun p => p.2).sum = 0) :
    IsQN N 2 ((c0 : ℤ⟦X⟧) + (l.map fun p => (p.2 : ℤ⟦X⟧) * sigk 1 p.1).sum) := by
  simpa only [eq_intCast] using IsQN_E2comb N l c0 hd h1 h0

end EtaCurves
