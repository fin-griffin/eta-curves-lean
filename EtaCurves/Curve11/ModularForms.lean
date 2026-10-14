import EtaCurves.Curve11.Basic
import EtaCurves.ModularForms.Eta
import EtaCurves.ModularForms.QExpansion

/-!
# Conductor 11: modular forms

The modular forms on `Γ₀(11)` that the identities for conductor 11 use.
-/

namespace EtaCurves.Curve11

section
open PowerSeries

/-- `E₄(11τ)`. -/
noncomputable def E411z : ℤ⟦X⟧ := expand 11 (by norm_num) E4z

/-- `E₂(τ) - 11 E₂(11τ)`. -/
noncomputable def E2sz : ℤ⟦X⟧ := E2z - 11 * expand 11 (by norm_num) E2z

/-- `F (E₂(τ) - 11 E₂(11τ))`. -/
noncomputable def Hz : ℤ⟦X⟧ := Fz * E2sz

/-- The discriminant `Δ = q ∏ (1 - qⁿ)²⁴`. -/
noncomputable def Dz : ℤ⟦X⟧ := X * Eu ℤ ^ 24

/-- A weight-8 form on `Γ₀(11)`. -/
noncomputable def G4z : ℤ⟦X⟧ :=
  262 * E4z * Fz ^ 2 + 72358 * E411z * Fz ^ 2 - 323 * Hz ^ 2 - 1152 * Fz ^ 2 * Hz

/-- A weight-12 form on `Γ₀(11)`. -/
noncomputable def G6z : ℤ⟦X⟧ :=
  121 * Hz ^ 3 + 9922 * Fz ^ 2 * Hz ^ 2 - 23232 * Fz ^ 4 * Hz - 243936 * Fz ^ 6
    - 100 * E4z * Fz ^ 2 * Hz - 3400 * E4z * Fz ^ 4

/-- A weight-8 form on `Γ₀(11)`. -/
noncomputable def R5e : ℤ⟦X⟧ :=
  61 * Hz ^ 2 + 1728 * Fz ^ 2 * Hz - 8064 * Fz ^ 4 - 50 * E4z * Fz ^ 2 - 6050 * E411z * Fz ^ 2

/-- A weight-24 form on `Γ₀(11)`. -/
noncomputable def I1e : ℤ⟦X⟧ :=
  40320 ^ 3 * G6z ^ 2 - 60000 ^ 2 * (4 * G4z ^ 3 - 4 * 40320 * G4z ^ 2 * Fz ^ 4
    - 40 * 40320 ^ 2 * G4z * Fz ^ 8 - 79 * 40320 ^ 3 * Fz ^ 12)

/-- A weight-20 form on `Γ₀(11)`. -/
noncomputable def I2e : ℤ⟦X⟧ :=
  2 * 40320 ^ 2 * 60000 * Dz * Fz ^ 4 - (1823 * 40320 ^ 2 * 60000 * Fz ^ 10
    - 485 * 40320 * 60000 * G4z * Fz ^ 6 - 105 * 40320 ^ 2 * G6z * Fz ^ 4
    - 34 * 60000 * G4z ^ 2 * Fz ^ 2 - 40320 * G4z * G6z)

/-- A weight-24 form on `Γ₀(11)`. -/
noncomputable def B24z : ℤ⟦X⟧ :=
  -485 * 40320 ^ 3 * 60000 * G6z * Fz ^ 6 - 68 * 40320 ^ 2 * 60000 * G4z * G6z * Fz ^ 2
    - 40320 ^ 3 * G6z ^ 2
    - 60000 ^ 2 * (6 * G4z ^ 2 - 4 * 40320 * G4z * Fz ^ 4 - 20 * 40320 ^ 2 * Fz ^ 8)
      * (105 * 40320 * Fz ^ 4 + G4z)

/-- A weight-28 form on `Γ₀(11)`. -/
noncomputable def I3e : ℤ⟦X⟧ :=
  40320 ^ 3 * 60000 ^ 2 * Hz * Dz * Fz ^ 6 - Fz ^ 2 * B24z

theorem T_th_mul (f g : ℤ⟦X⟧) : T_th (f * g) = T_th f * g + f * T_th g := by
  unfold T_th
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem T_th_X : T_th X = X := by simp [T_th]

theorem T_th_sub_one_log {f a : ℤ⟦X⟧} (h : T_th f = f * a) (n : ℕ) :
    T_th (f ^ n) = f ^ n * ((n : ℤ⟦X⟧) * a) := by
  induction n with
  | zero => simp [T_th]
  | succ n ih => rw [pow_succ, T_th_mul, ih, h]; push_cast; ring

theorem T_th_expand (p : ℕ) (hp : p ≠ 0) (f : ℤ⟦X⟧) :
    T_th (expand p hp f) = (p : ℤ⟦X⟧) * expand p hp (T_th f) := by
  ext n
  rw [T_coeff_th, coeff_expand, ← map_natCast (C (R := ℤ)), coeff_C_mul, coeff_expand]
  split_ifs with h
  · rw [T_coeff_th]; obtain ⟨q, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]; push_cast; ring
  · simp

/-- `1 / (1 - X^m)`. -/
noncomputable def T_G (m : ℕ) (hm : m ≠ 0) : ℤ⟦X⟧ := expand m hm (mk 1)

theorem T_G_mul (m : ℕ) (hm : m ≠ 0) : (1 - X ^ m) * T_G m hm = 1 := by
  have := congrArg (expand m hm) (mk_one_mul_one_sub_eq_one ℤ)
  rw [map_mul, map_sub, map_one, expand_X] at this
  rw [T_G, mul_comm, this]

theorem T_coeff_G (m : ℕ) (hm : m ≠ 0) (k : ℕ) : coeff k (T_G m hm) = if m ∣ k then 1 else 0 := by
  rw [T_G, coeff_expand]; split_ifs <;> simp

/-- The truncated Euler product `∏_{i < N} (1 - X^{i+1})`. -/
noncomputable def T_P (N : ℕ) : ℤ⟦X⟧ := ∏ i ∈ Finset.range N, (1 - X ^ (i + 1))

/-- The logarithmic derivative `θ T_P / T_P`, as a sum. -/
noncomputable def T_L (N : ℕ) : ℤ⟦X⟧ :=
  ∑ i ∈ Finset.range N, -(((i + 1 : ℕ) : ℤ⟦X⟧)) * X ^ (i + 1) * T_G (i + 1) (Nat.succ_ne_zero i)

/-- `-∑ σ₁(n) Xⁿ`. -/
noncomputable def T_S : ℤ⟦X⟧ := mk fun n => -(ArithmeticFunction.sigma 1 n : ℤ)

theorem T_th_one_sub (m : ℕ) : T_th (1 - X ^ m) = -((m : ℤ⟦X⟧)) * X ^ m := by
  unfold T_th
  rw [map_sub, derivative_one, Derivation.leibniz_pow, derivative_X]
  cases m with
  | zero => simp
  | succ m => simp [nsmul_eq_mul]; ring

theorem T_th_P (N : ℕ) : T_th (T_P N) = T_P N * T_L N := by
  induction N with
  | zero => simp [T_P, T_L, T_th]
  | succ N ih =>
    rw [T_P, Finset.prod_range_succ, ← T_P, T_th_mul, ih, T_th_one_sub]
    simp only [T_L, Finset.sum_range_succ]
    linear_combination (-T_P N * (-(((N + 1 : ℕ) : ℤ⟦X⟧)) * X ^ (N + 1))) *
      T_G_mul (N + 1) (Nat.succ_ne_zero N)

theorem T_coeff_L (N k : ℕ) (hk : k ≤ N) : coeff k (T_L N) = coeff k T_S := by
  rw [T_S, coeff_mk, T_L, map_sum]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have h1 : ∀ i ∈ Finset.range N, coeff k (-(((i + 1 : ℕ) : ℤ⟦X⟧)) * X ^ (i + 1) *
      T_G (i + 1) (Nat.succ_ne_zero i)) = -(if (1 + i) ∣ k then ((1 + i : ℕ) : ℤ) else 0) := by
    intro i _
    rw [← map_natCast (C (R := ℤ)), ← map_neg, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      T_coeff_G]
    by_cases hd : (1 + i) ∣ k
    · have hle : i + 1 ≤ k := by rw [add_comm]; exact Nat.le_of_dvd hk0 hd
      have : (i + 1) ∣ k - (i + 1) := Nat.dvd_sub (by rw [add_comm]; exact hd) dvd_rfl
      have hd' : i + 1 ∣ k := by rw [add_comm]; exact hd
      rw [if_pos hle, if_pos this, if_pos hd]; push_cast; ring
    · split_ifs with h2 h3 <;> try simp
      exfalso; apply hd
      have := Nat.dvd_add h3 (dvd_refl (i+1))
      rw [Nat.sub_add_cancel h2] at this
      rw [add_comm]; exact this
  rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, ArithmeticFunction.sigma_one_apply,
    Nat.divisors, Finset.sum_filter, Nat.cast_sum, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  congr 1
  push_cast
  symm
  apply Finset.sum_subset
  · intro i hi; simp at hi ⊢; omega
  · intro i hi hi'
    simp at hi hi'
    have : ¬ (1 + i) ∣ k := fun h => by have := Nat.le_of_dvd hk0 h; omega
    simp [this]

theorem T_coeff_mul_congr {a b : ℤ⟦X⟧} (c : ℤ⟦X⟧) (n : ℕ)
    (h : ∀ k ≤ n, coeff k a = coeff k b) : coeff n (a * c) = coeff n (b * c) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]

theorem T_P_approx (n : ℕ) : ∃ N, n ≤ N ∧ ∀ k ≤ n, coeff k (T_P N) = coeff k (Eu ℤ) := by
  have h : ∀ᶠ s in Filter.atTop, ∀ k ∈ Finset.range (n + 1),
      coeff k (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)) = coeff k (pentagonalSeries ℤ) :=
    (Filter.eventually_all_finset _).mpr (fun k _ => coeff_prod_one_sub_X_pow_eventually_eq ℤ k)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp h
  refine ⟨a.sup id + n + 1, by omega, fun k hk => ?_⟩
  have hsub : a ⊆ Finset.range (a.sup id + n + 1) := by
    intro x hx
    have : x ≤ a.sup id := Finset.le_sup (f := id) hx
    simp; omega
  exact ha _ hsub k (by simp; omega)

theorem T_th_Eu : T_th (Eu ℤ) = Eu ℤ * T_S := by
  ext n
  obtain ⟨N, hN, hP⟩ := T_P_approx n
  rw [T_coeff_th, ← hP n le_rfl, ← T_coeff_th, T_th_P, mul_comm (T_P N),
    T_coeff_mul_congr _ n (fun k hk => T_coeff_L N k (le_trans hk hN)), mul_comm,
    T_coeff_mul_congr _ n hP]

theorem T_th_log_mul {f g a b : ℤ⟦X⟧} (hf : T_th f = f * a) (hg : T_th g = g * b) :
    T_th (f * g) = f * g * (a + b) := by
  rw [T_th_mul, hf, hg]; ring

theorem T_th_log_expand {f a : ℤ⟦X⟧} (hf : T_th f = f * a) :
    T_th (expand 11 (by norm_num) f) =
      expand 11 (by norm_num) f * (11 * expand 11 (by norm_num) a) := by
  rw [T_th_expand, hf, map_mul]; push_cast; ring

theorem T_E2z : E2z = 1 + 24 * T_S := by
  ext n
  rw [E2z, T_S, coeff_mk, map_add, ← map_ofNat (C (R := ℤ)) 24, coeff_C_mul, coeff_mk, coeff_one]
  split_ifs with h
  · subst h; simp
  · ring

/-- `θΔ = Δ E₂`. -/
theorem T_Dz : X * derivative ℤ Dz = Dz * E2z := by
  have h := T_th_log_mul (f := X) (a := 1) (by rw [T_th_X, mul_one])
    (T_th_sub_one_log T_th_Eu 24)
  change T_th Dz = _
  rw [Dz, h, T_E2z]; push_cast; ring

/-- `12 θF = F (E₂(τ) + 11 E₂(11τ))`. -/
theorem T_Fz : 12 * (X * derivative ℤ Fz) = Fz * (E2z + 11 * expand 11 (by norm_num) E2z) := by
  have h1 := T_th_log_mul (f := X) (a := 1) (by rw [T_th_X, mul_one])
    (T_th_sub_one_log T_th_Eu 2)
  have h2 := T_th_log_mul h1 (T_th_sub_one_log (T_th_log_expand T_th_Eu) 2)
  change 12 * T_th Fz = _
  rw [Fz, h2, T_E2z, map_add, map_mul, map_one]
  have : expand 11 (by norm_num) (24 : ℤ⟦X⟧) = 24 := by
    rw [← map_ofNat (C (R := ℤ)) 24, expand_C]
  rw [this]; push_cast; ring

end

section
open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

/-- `τ ↦ 11τ` on the upper half-plane. -/
def m11 (τ : ℍ) : ℍ := ⟨11 * (τ : ℂ), by simpa using τ.im_pos⟩

@[simp] theorem coe_m11 (τ : ℍ) : ((m11 τ : ℍ) : ℂ) = 11 * (τ : ℂ) := rfl

/-- `F(τ) = η(τ)²η(11τ)²`. -/
noncomputable def Fan (τ : ℍ) : ℂ := ModularForm.eta (τ : ℂ) ^ 2 * ModularForm.eta (11 * (τ : ℂ)) ^ 2

theorem Fan_hasSum (τ : ℍ) :
    HasSum (fun n : ℕ => (cF n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n) (Fan τ) := by
  set q := Function.Periodic.qParam 1 (τ : ℂ) with hqdef
  have hq : ‖q‖ < 1 := by simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  have hq11 : ‖q ^ 11‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have A := DEta_eu_summable hq
  have B := DEta_eu_summable hq11
  have hE := DEta_expand (s := Eu ℤ) (x := q) B
  have h1 := DEta_mul (DEta_X q).1 (DEta_pow A 2).1
  have h2 := DEta_mul h1.1 (DEta_pow hE.1 2).1
  have e1 : Function.Periodic.qParam 1 (11 * (τ : ℂ)) = q ^ 11 := by
    simp only [hqdef, Function.Periodic.qParam]
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Function.Periodic.qParam 24 (τ : ℂ) ^ 2 * Function.Periodic.qParam 24 (11 * (τ : ℂ)) ^ 2 = q := by
    simp only [hqdef, Function.Periodic.qParam]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have key : DEta_ev Fz q = Fan τ := by
    unfold Fz
    rw [h2.2, h1.2, (DEta_X q).2, (DEta_pow A 2).2, (DEta_pow hE.1 2).2, hE.2, DEta_eu_ev hq,
      DEta_eu_ev hq11]
    unfold Fan ModularForm.eta
    simp only [ModularForm.eta_q]
    rw [e1]
    generalize (∏' n : ℕ, (1 - q ^ (n + 1))) = P
    generalize (∏' n : ℕ, (1 - (q ^ 11) ^ (n + 1))) = P11
    linear_combination (-(P ^ 2 * P11 ^ 2)) * e2
  unfold cF
  rw [← key]
  exact DEta_S_hasSum h2.1

theorem Delta_hasSum (τ : ℍ) :
    HasSum (fun n : ℕ => ((PowerSeries.coeff n Dz : ℤ) : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (ModularForm.discriminant τ) := by
  set q := Function.Periodic.qParam 1 (τ : ℂ) with hqdef
  have hq : ‖q‖ < 1 := by simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
  have A := DEta_eu_summable hq
  have h1 := DEta_mul (DEta_X q).1 (DEta_pow A 24).1
  have key : DEta_ev Dz q = ModularForm.discriminant τ := by
    unfold Dz
    rw [h1.2, (DEta_X q).2, (DEta_pow A 24).2, DEta_eu_ev hq, ModularForm.discriminant_eq_q_prod]
    simp only [ModularForm.eta_q]
    rw [(ModularForm.multipliable_one_sub_pow hq).tprod_pow]
  rw [← key]
  exact DEta_S_hasSum h1.1

theorem DEta_G_diff {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta w ^ 2 * ModularForm.eta (11 * w) ^ 2) z := by
  have h1 := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (z := z) hz
  have h11 : (11 * z) ∈ upperHalfPlaneSet := (m11 ⟨z, hz⟩).2
  have h2 := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h11
  have hc : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta (11 * w)) z :=
    h2.comp z (differentiableAt_id.const_mul 11)
  exact (h1.pow 2).mul (hc.pow 2)

theorem DEta_Fan_eq_nhds (τ : ℍ) :
    (Fan ∘ ofComplex) =ᶠ[nhds (τ : ℂ)]
      (fun w : ℂ => ModularForm.eta w ^ 2 * ModularForm.eta (11 * w) ^ 2) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.2] with z hz
  simp [Fan, ofComplex_apply_of_im_pos hz]

theorem Fan_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Fan := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun w : ℂ => ModularForm.eta w ^ 2 * ModularForm.eta (11 * w) ^ 2)
    (fun z hz => (DEta_G_diff hz).differentiableWithinAt) ?_
  intro z hz
  simp [Fan, ofComplex_apply_of_im_pos hz]

theorem DEta_V_pair (γ γ' : SL(2, ℤ)) (h00 : γ' 0 0 = γ 0 0) (h01 : γ' 0 1 = 11 * γ 0 1)
    (h10 : γ 1 0 = 11 * γ' 1 0) (h11 : γ' 1 1 = γ 1 1) : DEta_V γ * DEta_V γ' = 1 := by
  have c4 := DEta_chiZ_conj (by norm_num) DEta_conjCheck4 (DEta_det γ)
  have c3 := DEta_chiZ_conj (by norm_num) DEta_conjCheck3 (DEta_det γ)
  have e4 : DEta_chiZ 4 DEta_tab4 (γ' 0 0) (γ' 0 1) (γ' 1 0) (γ' 1 1) =
      DEta_chiZ 4 DEta_tab4 (γ 0 0) (-γ 0 1) (-γ 1 0) (γ 1 1) := by
    unfold DEta_chiZ
    rw [h00, h11]
    congr 1
    · rw [DEta_r_eq_iff (by norm_num), h01]; push_cast; omega
    · rw [DEta_r_eq_iff (by norm_num), h10]; push_cast; omega
  have e3 : DEta_chiZ 3 DEta_tab3 (γ' 0 0) (γ' 0 1) (γ' 1 0) (γ' 1 1) =
      DEta_chiZ 3 DEta_tab3 (γ 0 0) (-γ 0 1) (-γ 1 0) (γ 1 1) := by
    unfold DEta_chiZ
    rw [h00, h11]
    congr 1
    · rw [DEta_r_eq_iff (by norm_num), h01]; push_cast; omega
    · rw [DEta_r_eq_iff (by norm_num), h10]; push_cast; omega
  have he : (DEta_e γ + DEta_e γ') % 12 = 0 := by
    unfold DEta_e
    rw [e4, e3]
    omega
  unfold DEta_V
  rw [← pow_add, DEta_ζ_pow_mod, he, pow_zero]

theorem DEta_Fan_smul_aux (γ γ' : SL(2, ℤ)) (h00 : γ' 0 0 = γ 0 0) (h01 : γ' 0 1 = 11 * γ 0 1)
    (h10 : γ 1 0 = 11 * γ' 1 0) (h11 : γ' 1 1 = γ 1 1) (τ : ℍ) :
    Fan (γ • τ) = (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 2 * Fan τ := by
  have hm : m11 (γ • τ) = γ' • m11 τ := by
    apply UpperHalfPlane.ext
    rw [coe_m11, DEta_coe_smul, DEta_coe_smul]
    have hn := DEta_den_ne γ τ
    have hn' := DEta_den_ne γ' (m11 τ)
    unfold DEta_den at hn hn' ⊢
    rw [h00, h01, h11, coe_m11] at *
    rw [h10] at hn ⊢
    push_cast at hn hn' ⊢
    field_simp
  have hd : DEta_den γ' (m11 τ) = DEta_den γ τ := by
    unfold DEta_den
    rw [h11, h10, coe_m11]; push_cast; ring
  have h1 := DEta_P_all γ τ
  have h2 := DEta_P_all γ' (m11 τ)
  rw [← hm, coe_m11, hd, coe_m11] at h2
  have hv := DEta_V_pair γ γ' h00 h01 h10 h11
  unfold Fan
  rw [h1, h2]
  unfold DEta_den
  linear_combination ((((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 2 *
    ModularForm.eta (τ : ℂ) ^ 2 * ModularForm.eta (11 * (τ : ℂ)) ^ 2) * hv

/-- `F` has weight 2 for `Γ₀(11)`. -/
theorem Fan_smul (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 11) (τ : ℍ) :
    Fan (γ • τ) = (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 2 * Fan τ := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  obtain ⟨k, hk⟩ := hγ
  have hdet := DEta_det γ
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, 11 * γ 0 1; k, γ 1 1], by
    rw [Matrix.det_fin_two_of]; push_cast at hk; rw [hk] at hdet; linarith⟩
  exact DEta_Fan_smul_aux γ γ' rfl rfl (by push_cast at hk; exact hk) rfl τ

/-- `D F = F (E₂(τ) + 11 E₂(11τ)) / 12`, where `D = (2πi)⁻¹ d/dτ`. -/
theorem Fan_normalizedDeriv (τ : ℍ) :
    Derivative.normalizedDerivOfComplex Fan τ =
      Fan τ * (EisensteinSeries.E2 τ + 11 * EisensteinSeries.E2 (m11 τ)) / 12 := by
  unfold Derivative.normalizedDerivOfComplex
  rw [(DEta_Fan_eq_nhds τ).deriv_eq]
  have hd1 : HasDerivAt ModularForm.eta (deriv ModularForm.eta (τ : ℂ)) (τ : ℂ) :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.2).hasDerivAt
  have hd2 : HasDerivAt ModularForm.eta (deriv ModularForm.eta (11 * (τ : ℂ))) (11 * (τ : ℂ)) :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (m11 τ).2).hasDerivAt
  have hl : HasDerivAt (fun z : ℂ => 11 * z) 11 (τ : ℂ) := by
    simpa using (hasDerivAt_id (τ : ℂ)).const_mul (11 : ℂ)
  have hc : HasDerivAt (fun z : ℂ => ModularForm.eta (11 * z)) (deriv ModularForm.eta (11 * (τ : ℂ)) * 11) (τ : ℂ) :=
    hd2.comp (τ : ℂ) hl
  have hG := (hd1.fun_pow 2).fun_mul (hc.fun_pow 2)
  rw [hG.deriv]
  have l1 := ModularForm.logDeriv_eta_eq_E2 τ
  have l2 := ModularForm.logDeriv_eta_eq_E2 (m11 τ)
  rw [coe_m11, logDeriv_apply] at l2
  rw [logDeriv_apply] at l1
  have n1 := ModularForm.eta_ne_zero τ.2
  have n2 := ModularForm.eta_ne_zero (m11 τ).2
  rw [coe_m11] at n2
  rw [div_eq_iff n1] at l1
  rw [div_eq_iff n2] at l2
  rw [l1, l2]
  unfold Fan
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  push_cast
  ring

end

section
open UpperHalfPlane Complex PowerSeries
open scoped MatrixGroups Manifold

/-- `Γ₀(11)` as a subgroup of `GL(2, ℝ)`. -/
abbrev G0 : Subgroup (GL (Fin 2) ℝ) := ((CongruenceSubgroup.Gamma0 11 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

/-- `s` is the `q`-expansion of a weight-`k` modular form on `Γ₀(11)`. -/
def IsQ (k : ℤ) (s : ℤ⟦X⟧) : Prop :=
  ∃ f : ModularForm G0 k, qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) s

theorem DQ_one_mem : (1 : ℝ) ∈ G0.strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]; exact AddSubgroup.mem_zmultiples 1

theorem DQ_prime11 : Nat.Prime 11 := by norm_num

/-- The first column of `γ` modulo 11, as a projective point. -/
noncomputable def DQ_pt (γ : SL(2, ℤ)) : Option (ZMod 11) :=
  if ((γ 1 0 : ℤ) : ZMod 11) = 0 then none else some (((γ 0 0 : ℤ) : ZMod 11) * ((γ 1 0 : ℤ) : ZMod 11)⁻¹)

theorem DQ_pt_inj {γ δ : SL(2, ℤ)} (h : DQ_pt γ = DQ_pt δ) :
    γ⁻¹ * δ ∈ CongruenceSubgroup.Gamma0 11 := by
  have := Fact.mk DQ_prime11
  rw [CongruenceSubgroup.Gamma0_mem]
  have e : ((γ⁻¹ * δ) 1 0 : ℤ) = -γ 1 0 * δ 0 0 + γ 0 0 * δ 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  rw [e]; push_cast
  unfold DQ_pt at h
  generalize ((γ 0 0 : ℤ) : ZMod 11) = a, ((γ 1 0 : ℤ) : ZMod 11) = c,
    ((δ 0 0 : ℤ) : ZMod 11) = a', ((δ 1 0 : ℤ) : ZMod 11) = c' at h ⊢
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]; ring
  · rw [Option.some_inj] at h
    have h3 := congrArg (· * (c * c')) h
    rw [show a * c⁻¹ * (c * c') = a * c' * (c * c⁻¹) by ring,
      show a' * c'⁻¹ * (c * c') = a' * c * (c' * c'⁻¹) by ring, mul_inv_cancel₀ h1,
      mul_inv_cancel₀ h2] at h3
    linear_combination h3

theorem DQ_index : (CongruenceSubgroup.Gamma0 11).index ≤ 12 := by
  rw [Subgroup.index]
  have : Nat.card (Option (ZMod 11)) = 12 := by simp
  rw [← this]
  apply Nat.card_le_card_of_injective (fun q => DQ_pt (Quotient.out q))
  intro q1 q2 h
  have := DQ_pt_inj h
  rw [← Quotient.out_eq q1, ← Quotient.out_eq q2]
  exact (QuotientGroup.eq).mpr this

theorem DQ_relIndex : G0.relIndex 𝒮ℒ ≤ 12 := by
  rw [← Subgroup.index_comap, Subgroup.comap_map_eq_self_of_injective
    Matrix.SpecialLinearGroup.mapGL_injective]
  exact DQ_index

theorem DQ_card : Nat.card (𝒮ℒ ⧸ G0.subgroupOf 𝒮ℒ) ≤ 12 := DQ_relIndex

end

section
open UpperHalfPlane Complex PowerSeries
open scoped MatrixGroups Manifold
open Filter Asymptotics Topology

theorem DQ_norm_bigO {k : ℤ} (f : ModularForm G0 k) (E : ℍ → ℝ) (hf : (⇑f) =O[atImInfty] E) :
    (⇑(ModularForm.norm 𝒮ℒ f)) =O[atImInfty] E := by
  let := Fintype.ofFinite (𝒮ℒ ⧸ G0.subgroupOf 𝒮ℒ)
  classical
  let q0 : 𝒮ℒ ⧸ G0.subgroupOf 𝒮ℒ := QuotientGroup.mk 1
  have hfac : ∀ q ∈ (Finset.univ : Finset (𝒮ℒ ⧸ G0.subgroupOf 𝒮ℒ)),
      SlashInvariantForm.quotientFunc f q =O[atImInfty]
        (fun τ => if q = q0 then E τ else 1) := by
    intro q _
    by_cases hq : q = q0
    · simp only [hq, if_true, q0]
      simpa using hf
    · simp only [hq, if_false]
      induction q using QuotientGroup.induction_on with
      | H h =>
        obtain ⟨g, hg⟩ := h.2
        have := ModularFormClass.bdd_at_infty_slash f g⁻¹
        have e : SlashAction.map k (h : GL (Fin 2) ℝ)⁻¹ ⇑f = SlashAction.map k g⁻¹ ⇑f := by
          rw [ModularForm.SL_slash]
          congr 1
          rw [← hg]; simp [map_inv]; rfl
        rw [SlashInvariantForm.quotientFunc_mk, e]
        exact this
  have := IsBigO.finsetProd hfac
  refine this.congr (fun τ => ?_) (fun τ => ?_)
  · simp [ModularForm.coe_norm]
  · simp [Finset.prod_ite_eq']

theorem IsQ.cast {a b : ℤ} {s : ℤ⟦X⟧} (h : IsQ a s) (hab : a = b) : IsQ b s := hab ▸ h

theorem IsQ.add {k : ℤ} {s t : ℤ⟦X⟧} (hs : IsQ k s) (ht : IsQ k t) : IsQ k (s + t) := by
  obtain ⟨f, hf⟩ := hs; obtain ⟨g, hg⟩ := ht
  exact ⟨f + g, by rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos DQ_one_mem f g, hf, hg, map_add]⟩

theorem IsQ.neg {k : ℤ} {s : ℤ⟦X⟧} (hs : IsQ k s) : IsQ k (-s) := by
  obtain ⟨f, hf⟩ := hs
  exact ⟨-f, by rw [FunLike.coe_neg, ModularForm.qExpansion_neg one_pos DQ_one_mem f, hf, map_neg]⟩

theorem IsQ.sub {k : ℤ} {s t : ℤ⟦X⟧} (hs : IsQ k s) (ht : IsQ k t) : IsQ k (s - t) := by
  rw [sub_eq_add_neg]; exact hs.add ht.neg

theorem IsQ.mul {a b : ℤ} {s t : ℤ⟦X⟧} (hs : IsQ a s) (ht : IsQ b t) : IsQ (a + b) (s * t) := by
  obtain ⟨f, hf⟩ := hs; obtain ⟨g, hg⟩ := ht
  exact ⟨f.mul g, by rw [ModularForm.qExpansion_mul one_pos DQ_one_mem f g, hf, hg, map_mul]⟩

theorem IsQ.pow {a : ℤ} {s : ℤ⟦X⟧} (hs : IsQ a s) (n : ℕ) : IsQ (n * a) (s ^ n) := by
  obtain ⟨f, hf⟩ := hs
  exact ⟨f.pow n, by rw [ModularForm.qExpansion_pow one_pos DQ_one_mem f n, hf, map_pow]⟩

theorem IsQ.intCast_mul {k : ℤ} {s : ℤ⟦X⟧} (c : ℤ) (hs : IsQ k s) : IsQ k ((c : ℤ⟦X⟧) * s) := by
  obtain ⟨f, hf⟩ := hs
  refine ⟨(c : ℂ) • f, ?_⟩
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos DQ_one_mem _ f, hf, map_mul, map_intCast]
  rw [smul_eq_C_mul]; congr 1; simp

/-- Sturm bound for `Γ₀(11)`, which has index 12. -/
theorem IsQ.eq_zero {k : ℤ} {s : ℤ⟦X⟧} (hs : IsQ k s)
    (hc : ∀ n : ℕ, (n : ℤ) ≤ k → coeff n s = 0) : s = 0 := by
  obtain ⟨f, hf⟩ := hs
  suffices hq : qExpansion 1 f = 0 by
    rw [hq] at hf
    ext n
    have := congrArg (coeff n) hf
    simp only [map_zero, coeff_map] at this
    simpa using this.symm
  suffices f = 0 by rw [this]; simp [qExpansion_zero]
  rcases lt_or_ge k 0 with hk | hk
  · exact ModularForm.isZero_of_neg_weight hk f
  · obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hcf : ∀ n ≤ K, coeff n (qExpansion 1 f) = 0 := by
      intro n hn; rw [hf, coeff_map, hc n (by omega)]; simp
    have hN := DQ_norm_bigO f _ (DQ_bigO_of_coeff f DQ_one_mem K hcf)
    have hNc := DQ_coeff_of_bigO (ModularForm.norm 𝒮ℒ f) one_mem_strictPeriods_SL K hN
    have h0 : ModularForm.norm 𝒮ℒ f = 0 := by
      apply ModularForm.sturm_bound_levelOne
      have hcard := DQ_card
      have hle : ((K : ℤ) * (Nat.card (𝒮ℒ ⧸ G0.subgroupOf 𝒮ℒ) : ℤ)).toNat / 12 ≤ K := by
        rw [show ((K : ℤ) * (Nat.card (𝒮ℒ ⧸ G0.subgroupOf 𝒮ℒ) : ℤ)) =
          ((K * Nat.card (𝒮ℒ ⧸ G0.subgroupOf 𝒮ℒ) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        exact Nat.div_le_of_le_mul (by nlinarith)
      refine lt_of_lt_of_le (b := ((K + 1 : ℕ) : ℕ∞)) (by exact_mod_cast (by omega)) ?_
      exact PowerSeries.nat_le_order _ _ (fun i hi => hNc i (by omega))
    have := (ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp h0
    ext τ; exact congrFun this τ

end

section
open UpperHalfPlane Complex PowerSeries
open scoped MatrixGroups Manifold
open scoped ModularForm Pointwise

theorem DBasic_isQ_of_hasSum {k : ℤ} (f : ModularForm G0 k) (s : ℤ⟦X⟧)
    (h : ∀ τ : ℍ, HasSum (fun n : ℕ => ((coeff n s : ℤ) : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n) (f τ)) :
    IsQ k s := by
  refine ⟨f, ?_⟩
  ext n
  rw [coeff_map]
  exact (ModularFormClass.qExpansion_coeff_unique one_pos (by simp) (f := f)
    (c := fun n => ((coeff n s : ℤ) : ℂ)) h n).symm

/-- A modular form on `Γ₀(11)` from a function with the transformation law, holomorphy and
boundedness at the cusps. -/
noncomputable def DBasic_mk {k : ℤ} (F : ℍ → ℂ)
    (hslash : ∀ γ ∈ CongruenceSubgroup.Gamma0 11, F ∣[k] γ = F) (hol : MDiff F)
    (hb : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (F ∣[k] γ)) : ModularForm G0 k where
  toFun := F
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    exact hslash g hg
  holo' := hol
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ => hb γ

theorem DBasic_G0_le : G0 ≤ 𝒮ℒ := by
  rintro _ ⟨g, -, rfl⟩
  exact ⟨g, rfl⟩

/-- The matrix `diag(11, 1)`. -/
noncomputable def DBasic_g11 : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![11, 0; 0, 1] (by simp [Matrix.det_fin_two])

theorem DBasic_g11_det : (DBasic_g11.det : ℝ) = 11 := by
  simp [DBasic_g11, Matrix.det_fin_two]

theorem DBasic_g11_denom (τ : ℍ) : denom DBasic_g11 (τ : ℂ) = 1 := by
  simp [DBasic_g11, denom]

theorem DBasic_g11_smul (τ : ℍ) : DBasic_g11 • τ = m11 τ := by
  ext
  rw [coe_smul_of_det_pos (by rw [DBasic_g11_det]; norm_num), DBasic_g11_denom]
  simp [DBasic_g11, num]

theorem DBasic_slash_g11 (f : ℍ → ℂ) (k : ℤ) (τ : ℍ) :
    (f ∣[k] DBasic_g11) τ = (11 : ℂ) ^ (k - 1) * f (m11 τ) := by
  rw [ModularForm.slash_apply, DBasic_g11_smul, DBasic_g11_denom, DBasic_g11_det]
  have h : (0:ℝ) < (DBasic_g11 : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, DBasic_g11_det]; norm_num
  simp [σ, h]
  ring

theorem DBasic_G0_le_conj : G0 ≤ ConjAct.toConjAct DBasic_g11⁻¹ • 𝒮ℒ := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  rw [SetLike.mem_coe, CongruenceSubgroup.Gamma0_mem] at hγ
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hγ
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, 11 * γ 0 1; t, γ 1 1], by
    rw [Matrix.det_fin_two]; simp; rw [ht] at hdet; linear_combination hdet⟩
  refine ⟨γ', ?_⟩
  rw [_root_.eq_mul_inv_iff_mul_eq]
  have key : ∀ (g : SL(2, ℤ)) i j, (Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) i j = ((g i j : ℤ) : ℝ) :=
    fun _ _ _ => rfl
  ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, key]
  fin_cases i <;> fin_cases j <;>
    simp [γ', DBasic_g11, ht] <;> ring

/-- `f(τ) ↦ f(11τ)` from level 1 to level 11. -/
noncomputable def DBasic_lift11 {k : ℤ} (f : ModularForm 𝒮ℒ k) : ModularForm G0 k :=
  DBasic_restrict (ModularForm.translate f DBasic_g11) DBasic_G0_le_conj

theorem DBasic_lift11_apply {k : ℤ} (f : ModularForm 𝒮ℒ k) (τ : ℍ) :
    DBasic_lift11 f τ = (11 : ℂ) ^ (k - 1) * f (m11 τ) := by
  rw [DBasic_lift11, DBasic_coe_restrict, ModularForm.coe_translate, DBasic_slash_g11]

theorem DBasic_qParam_m11 (τ : ℍ) :
    Function.Periodic.qParam 1 ((m11 τ : ℍ) : ℂ) = Function.Periodic.qParam 1 (τ : ℂ) ^ 11 := by
  simp only [Function.Periodic.qParam, coe_m11, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem DBasic_hasSum_expand (s : ℤ⟦X⟧) (x A : ℂ)
    (h : HasSum (fun n : ℕ => ((coeff n s : ℤ) : ℂ) * (x ^ 11) ^ n) A) :
    HasSum (fun n : ℕ => ((coeff n (expand 11 (by norm_num) s) : ℤ) : ℂ) * x ^ n) A := by
  have hinj : Function.Injective (fun m : ℕ => 11 * m) := fun a b hab => by simpa using hab
  rw [← hinj.hasSum_iff]
  · convert h using 1
    ext m
    simp [pow_mul]
  · intro n hn
    have : ¬ 11 ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    simp [coeff_expand_of_not_dvd _ _ _ this]

theorem IsQ_Dz : IsQ 12 Dz :=
  DBasic_isQ_of_hasSum (DBasic_restrict DBasic_DeltaMF DBasic_G0_le) Dz (fun τ => Delta_hasSum τ)

theorem IsQ_E4z : IsQ 4 E4z :=
  DBasic_isQ_of_hasSum (DBasic_restrict ModularForm.E₄ DBasic_G0_le) E4z DBasic_E4_hasSum

theorem IsQ_E411z : IsQ 4 E411z := by
  refine DBasic_isQ_of_hasSum (((11 : ℂ) ^ 3)⁻¹ • DBasic_lift11 ModularForm.E₄) E411z (fun τ => ?_)
  have h := DBasic_E4_hasSum (m11 τ)
  rw [DBasic_qParam_m11] at h
  have e : (((11 : ℂ) ^ 3)⁻¹ • DBasic_lift11 ModularForm.E₄) τ = ModularForm.E₄ (m11 τ) := by
    rw [smul_apply, DBasic_lift11_apply, smul_eq_mul]
    norm_num
    ring
  rw [e]
  exact DBasic_hasSum_expand E4z _ _ h

theorem DBasic_Fan_slash (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 11) :
    Fan ∣[(2 : ℤ)] γ = Fan := by
  funext z
  rw [ModularForm.slash_action_eq'_iff, Fan_smul γ hγ z]
  norm_cast

theorem DBasic_Fan_pow12 (τ : ℍ) :
    ModularForm.discriminant τ * ((11 : ℂ) ^ ((12 : ℤ) - 1) * ModularForm.discriminant (m11 τ)) =
      (11 : ℂ) ^ 11 * Fan τ ^ 12 := by
  simp only [ModularForm.discriminant, Fan, coe_m11]
  norm_num
  ring

theorem DBasic_Fan_bdd (γ : SL(2, ℤ)) : IsBoundedAtImInfty (Fan ∣[(2 : ℤ)] γ) := by
  let P : ModularForm G0 (12 + 12) :=
    (DBasic_restrict DBasic_DeltaMF DBasic_G0_le).mul (DBasic_lift11 DBasic_DeltaMF)
  have hP := ModularFormClass.bdd_at_infty_slash P γ
  have hPv : ∀ τ, (⇑P ∣[(12 + 12 : ℤ)] γ) τ = (11 : ℂ) ^ 11 * ((Fan ∣[(2 : ℤ)] γ) τ) ^ 12 := by
    intro τ
    rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply]
    have : P (γ • τ) = (11 : ℂ) ^ 11 * Fan (γ • τ) ^ 12 := by
      rw [← DBasic_Fan_pow12]
      simp only [P, ModularForm.coe_mul, Pi.mul_apply, DBasic_coe_restrict, DBasic_lift11_apply]
      rfl
    rw [this, mul_pow, ← zpow_natCast (denom _ _ ^ _), ← zpow_mul]
    norm_num
    ring
  rw [isBoundedAtImInfty_iff] at hP ⊢
  obtain ⟨M, A, hM⟩ := hP
  refine ⟨max 1 M, A, fun z hz => ?_⟩
  have h1 := hM z hz
  rw [hPv, norm_mul, norm_pow, norm_pow] at h1
  set r := ‖(Fan ∣[(2 : ℤ)] γ) z‖
  rcases le_or_gt r 1 with h | h
  · exact le_max_of_le_left h
  · refine le_max_of_le_right ?_
    have h2 : r ≤ r ^ 12 := le_self_pow₀ h.le (by norm_num)
    have h3 : (1 : ℝ) ≤ ‖(11 : ℂ)‖ ^ 11 := one_le_pow₀ (by norm_num)
    nlinarith [pow_nonneg (norm_nonneg ((Fan ∣[(2 : ℤ)] γ) z)) 12]

/-- `F` as a modular form of weight 2 on `Γ₀(11)`. -/
noncomputable def DBasic_FanMF : ModularForm G0 2 :=
  DBasic_mk Fan DBasic_Fan_slash Fan_mdifferentiable DBasic_Fan_bdd

theorem IsQ_Fz : IsQ 2 Fz := DBasic_isQ_of_hasSum DBasic_FanMF Fz (fun τ => Fan_hasSum τ)

/-- `-12` times the Serre derivative of `F`. -/
noncomputable def DBasic_Hfun : ℍ → ℂ :=
  (-12 : ℂ) • Derivative.serreDerivative ((2 : ℤ) : ℂ) Fan

theorem DBasic_Hfun_apply (τ : ℍ) : DBasic_Hfun τ =
    Fan τ * (EisensteinSeries.E2 τ - 11 * EisensteinSeries.E2 (m11 τ)) := by
  simp only [DBasic_Hfun, Pi.smul_apply, smul_eq_mul, Derivative.serreDerivative_apply,
    Fan_normalizedDeriv]
  push_cast
  ring

theorem DBasic_Hfun_slash (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 11) :
    DBasic_Hfun ∣[(4 : ℤ)] γ = DBasic_Hfun := by
  have := Derivative.serreDerivative_slash_invariant (k := 2) Fan_mdifferentiable
    (DBasic_Fan_slash γ hγ)
  rw [DBasic_Hfun, ModularForm.SL_smul_slash]
  exact congrArg _ this

theorem DBasic_Hfun_mdiff : MDiff DBasic_Hfun :=
  (Derivative.serreDerivative_mdifferentiable _ Fan_mdifferentiable).const_smul (-12 : ℂ)

theorem DBasic_Hfun_bdd (γ : SL(2, ℤ)) : IsBoundedAtImInfty (DBasic_Hfun ∣[(4 : ℤ)] γ) := by
  rw [DBasic_Hfun, ModularForm.SL_smul_slash]
  have e : Derivative.serreDerivative ((2 : ℤ) : ℂ) Fan ∣[(4 : ℤ)] γ =
      Derivative.serreDerivative ((2 : ℤ) : ℂ) (Fan ∣[(2 : ℤ)] γ) :=
    Derivative.serreDerivative_slash_equivariant Fan_mdifferentiable
  rw [e]
  have hG := DBasic_Fan_bdd γ
  have hGd : MDiff (Fan ∣[(2 : ℤ)] γ) := by
    rw [ModularForm.SL_slash]; exact Fan_mdifferentiable.slash _ _
  have hD := DBasic_D_bdd _ hGd hG
  have e2 : Derivative.serreDerivative ((2 : ℤ) : ℂ) (Fan ∣[(2 : ℤ)] γ) =
      Derivative.normalizedDerivOfComplex (Fan ∣[(2 : ℤ)] γ) +
        (-(((2 : ℤ) : ℂ) * 12⁻¹)) • (EisensteinSeries.E2 * (Fan ∣[(2 : ℤ)] γ)) := by
    funext z
    simp only [Derivative.serreDerivative_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul]
    ring
  rw [e2]
  exact Filter.BoundedAtFilter.smul _
    (hD.add ((EisensteinSeries.isBoundedAtImInfty_E2.mul hG).smul _))

/-- `DBasic_Hfun` as a modular form of weight 4 on `Γ₀(11)`. -/
noncomputable def DBasic_HMF : ModularForm G0 4 :=
  DBasic_mk DBasic_Hfun DBasic_Hfun_slash DBasic_Hfun_mdiff DBasic_Hfun_bdd

theorem DBasic_E2s_hasSum (τ : ℍ) :
    HasSum (fun n : ℕ => ((coeff n E2sz : ℤ) : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (EisensteinSeries.E2 τ - 11 * EisensteinSeries.E2 (m11 τ)) := by
  have h1 := DBasic_E2_hasSum τ
  have h2 := DBasic_hasSum_expand E2z _ _ (by rw [← DBasic_qParam_m11]; exact DBasic_E2_hasSum (m11 τ))
  have e : (fun n : ℕ => ((coeff n E2sz : ℤ) : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n) =
      fun n : ℕ => ((coeff n E2z : ℤ) : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n -
        11 * (((coeff n (expand 11 (by norm_num) E2z) : ℤ) : ℂ) *
          Function.Periodic.qParam 1 (τ : ℂ) ^ n) := by
    funext n
    have h11 : (11 : ℤ⟦X⟧) = C (11 : ℤ) := (map_ofNat C 11).symm
    rw [E2sz, h11, map_sub, coeff_C_mul]
    push_cast
    ring
  rw [e]
  exact h1.sub (h2.mul_left 11)

theorem IsQ_Hz : IsQ 4 Hz := by
  refine DBasic_isQ_of_hasSum DBasic_HMF Hz (fun τ => ?_)
  show HasSum _ (DBasic_Hfun τ)
  rw [DBasic_Hfun_apply]
  have := DBasic_hasSum_mul (fun n => ((coeff n Fz : ℤ) : ℂ)) (fun n => ((coeff n E2sz : ℤ) : ℂ))
    _ _ _ (Fan_hasSum τ) (DBasic_E2s_hasSum τ)
    (DBasic_summable_norm _ (fun τ => (Fan_hasSum τ).summable) τ)
    (DBasic_summable_norm _ (fun τ => (DBasic_E2s_hasSum τ).summable) τ)
  convert this using 3 with n
  simp [Hz, coeff_mul]

end

end EtaCurves.Curve11
