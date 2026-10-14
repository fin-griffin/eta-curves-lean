import EtaCurves.Basic

/-!
# Dedekind eta function

The transformation law of `η` under `SL₂(ℤ)` and the product and sum expansions of `η`.
-/

namespace EtaCurves

/-- The mod-4 part of the multiplier of `η²`, as a table. -/
def DEta_tab4 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0]

/-- The mod-3 part of the multiplier of `η²`, as a table. -/
def DEta_tab3 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0]

/-- The entry of `tab` at `(a, b, c, d)`. -/
def DEta_chiN (N : ℕ) (tab : List ℕ) (a b c d : ℕ) : ℕ := tab.getD (a + N * b + N * N * c + N * N * N * d) 0

/-- The elements of `SL(2, ZMod N)`, as quadruples. -/
def DEta_quads (N : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range N).flatMap fun a => (List.range N).flatMap fun b => (List.range N).flatMap fun c =>
    (List.range N).map fun d => (a, b, c, d)).filter fun p => (p.1 * p.2.2.2) % N == (p.2.1 * p.2.2.1 + 1) % N

/-- `tab` is a homomorphism on `SL(2, ZMod N)`. -/
def DEta_homCheck (N : ℕ) (tab : List ℕ) : Bool :=
  (DEta_quads N).all fun p => (DEta_quads N).all fun q =>
    DEta_chiN N tab ((p.1 * q.1 + p.2.1 * q.2.2.1) % N) ((p.1 * q.2.1 + p.2.1 * q.2.2.2) % N)
      ((p.2.2.1 * q.1 + p.2.2.2 * q.2.2.1) % N) ((p.2.2.1 * q.2.1 + p.2.2.2 * q.2.2.2) % N)
    == (DEta_chiN N tab p.1 p.2.1 p.2.2.1 p.2.2.2 + DEta_chiN N tab q.1 q.2.1 q.2.2.1 q.2.2.2) % N

/-- `tab` changes sign under `(a, b, c, d) ↦ (a, -b, -c, d)`. -/
def DEta_conjCheck (N : ℕ) (tab : List ℕ) : Bool :=
  (DEta_quads N).all fun p =>
    (DEta_chiN N tab p.1 ((N - p.2.1) % N) ((N - p.2.2.1) % N) p.2.2.2 + DEta_chiN N tab p.1 p.2.1 p.2.2.1 p.2.2.2) % N == 0

theorem DEta_homCheck4 : DEta_homCheck 4 DEta_tab4 = true := rfl

theorem DEta_homCheck3 : DEta_homCheck 3 DEta_tab3 = true := rfl

theorem DEta_conjCheck4 : DEta_conjCheck 4 DEta_tab4 = true := rfl

theorem DEta_conjCheck3 : DEta_conjCheck 3 DEta_tab3 = true := rfl

/-- `x mod N` as a natural number. -/
def DEta_r (N : ℕ) (x : ℤ) : ℕ := (x % (N : ℤ)).toNat

theorem DEta_r_cast {N : ℕ} (hN : 0 < N) (x : ℤ) : ((DEta_r N x : ℕ) : ℤ) = x % N := by
  unfold DEta_r
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN.ne'))]

theorem DEta_r_lt {N : ℕ} (hN : 0 < N) (x : ℤ) : DEta_r N x < N := by
  have h := DEta_r_cast hN x
  have : x % (N : ℤ) < N := Int.emod_lt_of_pos _ (by exact_mod_cast hN)
  omega

theorem DEta_r_eq_iff {N : ℕ} (hN : 0 < N) (x y : ℤ) : DEta_r N x = DEta_r N y ↔ x % N = y % N := by
  rw [← DEta_r_cast hN, ← DEta_r_cast hN]; exact_mod_cast Iff.rfl

theorem DEta_r_mm {N : ℕ} (hN : 0 < N) (x y z w : ℤ) :
    (DEta_r N x * DEta_r N y + DEta_r N z * DEta_r N w) % N = DEta_r N (x * y + z * w) := by
  have : (((DEta_r N x * DEta_r N y + DEta_r N z * DEta_r N w) % N : ℕ) : ℤ) = ((DEta_r N (x * y + z * w) : ℕ) : ℤ) := by
    push_cast
    rw [DEta_r_cast hN, DEta_r_cast hN, DEta_r_cast hN, DEta_r_cast hN, DEta_r_cast hN]
    conv_rhs => rw [Int.add_emod, Int.mul_emod x y, Int.mul_emod z w]
    rw [← Int.add_emod]
  exact_mod_cast this

theorem DEta_r_neg {N : ℕ} (hN : 0 < N) (x : ℤ) : (N - DEta_r N x) % N = DEta_r N (-x) := by
  have hl := DEta_r_lt hN x
  have : (((N - DEta_r N x) % N : ℕ) : ℤ) = ((DEta_r N (-x) : ℕ) : ℤ) := by
    push_cast [hl.le]
    rw [DEta_r_cast hN, DEta_r_cast hN]
    have e : (N : ℤ) - x % N = -x + N * (1 + x / N) := by rw [Int.emod_def]; ring
    rw [e, Int.add_mul_emod_self_left]
  exact_mod_cast this

theorem DEta_mem_quads {N : ℕ} (hN : 0 < N) {a b c d : ℤ} (h : a * d - b * c = 1) :
    (DEta_r N a, DEta_r N b, DEta_r N c, DEta_r N d) ∈ DEta_quads N := by
  simp only [DEta_quads, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨⟨_, DEta_r_lt hN a, _, DEta_r_lt hN b, _, DEta_r_lt hN c, _, DEta_r_lt hN d, rfl⟩, ?_⟩
  simp only [beq_iff_eq]
  have : (((DEta_r N a * DEta_r N d) % N : ℕ) : ℤ) = (((DEta_r N b * DEta_r N c + 1) % N : ℕ) : ℤ) := by
    push_cast
    rw [DEta_r_cast hN, DEta_r_cast hN, DEta_r_cast hN, DEta_r_cast hN, ← Int.mul_emod,
      show a * d = b * c + 1 by linarith]
    conv_rhs => rw [Int.add_emod, ← Int.mul_emod, ← Int.add_emod]
  exact_mod_cast this

/-- `DEta_chiN` on integer entries. -/
def DEta_chiZ (N : ℕ) (tab : List ℕ) (a b c d : ℤ) : ℕ :=
  DEta_chiN N tab (DEta_r N a) (DEta_r N b) (DEta_r N c) (DEta_r N d)

theorem DEta_chiZ_mul {N : ℕ} (hN : 0 < N) {tab : List ℕ} (hc : DEta_homCheck N tab = true)
    {a b c d a' b' c' d' : ℤ} (h : a * d - b * c = 1) (h' : a' * d' - b' * c' = 1) :
    DEta_chiZ N tab (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') =
      (DEta_chiZ N tab a b c d + DEta_chiZ N tab a' b' c' d') % N := by
  unfold DEta_homCheck at hc
  rw [List.all_eq_true] at hc
  have h1 := hc _ (DEta_mem_quads hN h)
  rw [List.all_eq_true] at h1
  have h2 := h1 _ (DEta_mem_quads hN h')
  simp only [beq_iff_eq] at h2
  rw [DEta_r_mm hN, DEta_r_mm hN, DEta_r_mm hN, DEta_r_mm hN] at h2
  exact h2

theorem DEta_chiZ_conj {N : ℕ} (hN : 0 < N) {tab : List ℕ} (hc : DEta_conjCheck N tab = true)
    {a b c d : ℤ} (h : a * d - b * c = 1) :
    (DEta_chiZ N tab a (-b) (-c) d + DEta_chiZ N tab a b c d) % N = 0 := by
  unfold DEta_conjCheck at hc
  rw [List.all_eq_true] at hc
  have h1 := hc _ (DEta_mem_quads hN h)
  simp only [beq_iff_eq] at h1
  rw [DEta_r_neg hN, DEta_r_neg hN] at h1
  exact h1

section
open UpperHalfPlane hiding I
open Complex
open scoped MatrixGroups Real

/-- The exponent `e(γ)` such that `η(γτ)² = ζ₁₂^e(γ) (cτ + d) η(τ)²`. -/
def DEta_e (γ : SL(2, ℤ)) : ℕ :=
  3 * DEta_chiZ 4 DEta_tab4 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) +
    4 * DEta_chiZ 3 DEta_tab3 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)

theorem DEta_det (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.2
  rw [Matrix.det_fin_two] at this
  exact this

theorem DEta_e_mul (g h : SL(2, ℤ)) : DEta_e (g * h) % 12 = (DEta_e g + DEta_e h) % 12 := by
  have e : ∀ i j, (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
    intro i j
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h4 := DEta_chiZ_mul (by norm_num) DEta_homCheck4 (DEta_det g) (DEta_det h)
  have h3 := DEta_chiZ_mul (by norm_num) DEta_homCheck3 (DEta_det g) (DEta_det h)
  unfold DEta_e
  rw [e, e, e, e, h4, h3]
  omega

/-- `ζ₁₂ = exp(2πi/12)`. -/
noncomputable def DEta_ζ : ℂ := cexp (2 * π * I / 12)

theorem DEta_ζ_pow12 : DEta_ζ ^ 12 = 1 := by
  unfold DEta_ζ
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast; ring

theorem DEta_ζ_pow_mod (m : ℕ) : DEta_ζ ^ m = DEta_ζ ^ (m % 12) := by
  conv_lhs => rw [← Nat.mod_add_div m 12, pow_add, pow_mul, DEta_ζ_pow12, one_pow, mul_one]

/-- The multiplier `ζ₁₂^e(γ)` of `η²`. -/
noncomputable def DEta_V (γ : SL(2, ℤ)) : ℂ := DEta_ζ ^ DEta_e γ

theorem DEta_V_mul (g h : SL(2, ℤ)) : DEta_V (g * h) = DEta_V g * DEta_V h := by
  unfold DEta_V
  rw [← pow_add, DEta_ζ_pow_mod, DEta_e_mul, ← DEta_ζ_pow_mod]

theorem DEta_V_one : DEta_V 1 = 1 := by
  have : DEta_e 1 = 0 := by
    simp [DEta_e]
    exact ⟨rfl, rfl⟩
  simp [DEta_V, this]

theorem DEta_V_T : DEta_V ModularGroup.T = DEta_ζ := by
  have : DEta_e ModularGroup.T = 13 := by
    simp [DEta_e, ModularGroup.T]
    rfl
  rw [DEta_V, this, DEta_ζ_pow_mod]; norm_num

theorem DEta_V_S : DEta_V ModularGroup.S = -I := by
  have : DEta_e ModularGroup.S = 9 := by
    simp [DEta_e, ModularGroup.S]
    rfl
  rw [DEta_V, this]
  have h3 : DEta_ζ ^ 3 = I := by
    unfold DEta_ζ
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast; ring
  rw [show 9 = 3 * 3 by rfl, pow_mul, h3]
  simp [pow_succ, I_mul_I]

/-- `cτ + d`. -/
def DEta_den (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)

theorem DEta_coe_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = (((γ 0 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 0 1 : ℤ) : ℂ)) / DEta_den γ τ := by
  rw [coe_specialLinearGroup_apply]; simp [DEta_den]

theorem DEta_den_ne (γ : SL(2, ℤ)) (τ : ℍ) : DEta_den γ τ ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp [DEta_den] at him hre
  have hτ := τ.im_pos
  rcases him with h1 | h1
  · rw [h1] at hre
    simp at hre
    have := DEta_det γ
    rw [h1, hre] at this
    simp at this
  · linarith

theorem DEta_den_mul (g h : SL(2, ℤ)) (τ : ℍ) :
    DEta_den (g * h) τ = DEta_den g (h • τ) * DEta_den h τ := by
  have e : ∀ i j, (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
    intro i j
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hn := DEta_den_ne h τ
  unfold DEta_den
  rw [DEta_coe_smul, e, e]
  unfold DEta_den at hn ⊢
  push_cast
  field_simp
  ring

theorem DEta_eta_T (z : ℂ) : ModularForm.eta (1 + z) ^ 2 = DEta_ζ * ModularForm.eta z ^ 2 := by
  have h1 : Function.Periodic.qParam 1 (1 + z) = Function.Periodic.qParam 1 z := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have h24 : Function.Periodic.qParam 24 (1 + z) = cexp (2 * π * I / 24) * Function.Periodic.qParam 24 z := by
    simp only [Function.Periodic.qParam]
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  have hz : DEta_ζ = cexp (2 * π * I / 24) ^ 2 := by
    unfold DEta_ζ
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp only [ModularForm.eta, ModularForm.eta_q, h1, h24, hz]
  ring

theorem DEta_eta_S (τ : ℍ) :
    ModularForm.eta (-(τ : ℂ))⁻¹ ^ 2 = -I * (τ : ℂ) * ModularForm.eta τ ^ 2 := by
  have he : ModularForm.eta (-(τ : ℂ))⁻¹ = (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * ModularForm.eta τ) := by
    have := ModularForm.eta_comp_eq_csqrt_I_inv τ.2
    rw [show (-(τ : ℂ))⁻¹ = -1 / (τ : ℂ) by rw [neg_div, one_div, inv_neg]]
    simpa using this
  have hs : ∀ w : ℂ, Complex.sqrt w ^ 2 = w := by
    intro w
    unfold Complex.sqrt
    rw [← Complex.cpow_nat_mul]
    norm_num
  rw [he, mul_pow, mul_pow, inv_pow, hs, hs, Complex.inv_I]
  ring

/-- The transformation law of `η²` under `γ`. -/
def DEta_P (γ : SL(2, ℤ)) : Prop :=
  ∀ τ : ℍ, ModularForm.eta ((γ • τ : ℍ) : ℂ) ^ 2 = DEta_V γ * DEta_den γ τ * ModularForm.eta τ ^ 2

theorem DEta_P_all (γ : SL(2, ℤ)) : DEta_P γ := by
  have : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction this using Subgroup.closure_induction with
  | one => intro τ; simp [DEta_V_one, DEta_den]
  | mem g hg =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · intro τ
      rw [modular_S_smul, DEta_V_S]
      rw [coe_mk, DEta_eta_S]
      simp [DEta_den, ModularGroup.S]
    · intro τ
      rw [modular_T_smul, DEta_V_T, coe_vadd]
      push_cast
      rw [DEta_eta_T]
      simp [DEta_den, ModularGroup.T]
  | mul g h _ _ ig ih =>
    intro τ
    rw [mul_smul, ig, ih, DEta_V_mul, DEta_den_mul]
    ring
  | inv g _ ig =>
    intro τ
    have h1 := ig (g⁻¹ • τ)
    rw [smul_inv_smul] at h1
    have hd := DEta_den_mul g g⁻¹ τ
    have hv := DEta_V_mul g g⁻¹
    rw [mul_inv_cancel, DEta_V_one] at hv
    have hd1 : DEta_den 1 τ = 1 := by simp [DEta_den]
    rw [mul_inv_cancel, hd1] at hd
    rw [h1]
    linear_combination (ModularForm.eta ((g⁻¹ • τ : ℍ) : ℂ) ^ 2) * (hv + DEta_V g * DEta_V g⁻¹ * hd)

end

section
open Filter Topology

theorem DEta_eu_bound (n : ℕ) : |PowerSeries.coeff n (Eu ℤ)| ≤ 1 := by
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    exact (Int.abs_negOnePow k).le
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h]; simp

theorem DEta_eu_norm_le {x : ℂ} (n : ℕ) :
    ‖((PowerSeries.coeff n (Eu ℤ) : ℤ) : ℂ) * x ^ n‖ ≤ ‖x‖ ^ n := by
  rw [norm_mul, norm_pow]
  have h : ‖((PowerSeries.coeff n (Eu ℤ) : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast DEta_eu_bound n
  nlinarith [pow_nonneg (norm_nonneg x) n]

theorem DEta_eu_summable {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n => ‖((PowerSeries.coeff n (Eu ℤ) : ℤ) : ℂ) * x ^ n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) DEta_eu_norm_le
    (summable_geometric_of_lt_one (norm_nonneg _) hx)

theorem DEta_prod_bound {x : ℂ} (hx : ‖x‖ < 1) (k n : ℕ) :
    ‖∏ i ∈ Finset.range n, (1 - x ^ (k + i + 1))‖ ≤ Real.exp ((1 - ‖x‖)⁻¹) := by
  rw [norm_prod]
  calc ∏ i ∈ Finset.range n, ‖1 - x ^ (k + i + 1)‖
      ≤ ∏ i ∈ Finset.range n, Real.exp (‖x‖ ^ i) := by
        apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        intro i _
        calc ‖1 - x ^ (k + i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖x ^ (k + i + 1)‖ := norm_sub_le _ _
          _ ≤ ‖x‖ ^ i + 1 := by
              rw [norm_one, norm_pow]
              have := pow_le_pow_of_le_one (norm_nonneg x) hx.le (show i ≤ k + i + 1 by omega)
              linarith
          _ ≤ Real.exp (‖x‖ ^ i) := Real.add_one_le_exp _
    _ = Real.exp (∑ i ∈ Finset.range n, ‖x‖ ^ i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((1 - ‖x‖)⁻¹) := by
        apply Real.exp_le_exp.mpr
        rw [← tsum_geometric_of_lt_one (norm_nonneg x) hx]
        exact (summable_geometric_of_lt_one (norm_nonneg x) hx).sum_le_tsum _
          (fun i _ => pow_nonneg (norm_nonneg x) i)

theorem DEta_term_bound {x : ℂ} (hx : ‖x‖ < 1) (k n : ℕ) :
    ‖x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
      ‖x‖ ^ n * Real.exp ((1 - ‖x‖)⁻¹) := by
  rw [norm_mul, norm_pow]
  apply mul_le_mul _ (DEta_prod_bound hx k (n + 1)) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  apply pow_le_pow_of_le_one (norm_nonneg x) hx.le
  nlinarith

theorem DEta_pent_ge (k : ℕ) : k ≤ pentagonal (-(k : ℤ)) ∧ k ≤ pentagonal ((k : ℤ) + 1) := by
  have h1 := two_mul_natCast_pentagonal_neg (k : ℤ)
  have h2 := two_mul_natCast_pentagonal ((k : ℤ) + 1)
  constructor
  · have : (k : ℤ) ≤ pentagonal (-(k : ℤ)) := by nlinarith
    exact_mod_cast this
  · have : (k : ℤ) ≤ pentagonal ((k : ℤ) + 1) := by nlinarith
    exact_mod_cast this

theorem DEta_tprod_eq_tsum {x : ℂ} (hx : ‖x‖ < 1) :
    ∏' n, (1 - x ^ (n + 1)) =
      ∑' (k : ℕ), (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1)) := by
  have hr0 := norm_nonneg x
  set M := Real.exp ((1 - ‖x‖)⁻¹)
  have hgeo := summable_geometric_of_lt_one hr0 hx
  refine Pentagonal.tprod_one_sub_pow ?_ ?_ ?_ ?_ ?_
  · exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  · intro k
    exact Summable.of_norm_bounded (hgeo.mul_right M) (DEta_term_bound hx k)
  · intro k
    have hs : Summable fun n : ℕ => ‖-x ^ (n + k + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeo
      rw [norm_neg, norm_pow]
      exact pow_le_pow_of_le_one hr0 hx.le (by omega)
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hs
  · refine Summable.of_norm_bounded (hgeo.mul_left 2) (fun k => ?_)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    have := DEta_pent_ge k
    have h1 := pow_le_pow_of_le_one hr0 hx.le this.1
    have h2 := pow_le_pow_of_le_one hr0 hx.le this.2
    linarith
  · have hb : ∀ k : ℕ, ‖(-1 : ℂ) ^ (k + 1) * x ^ ((k + 1) * (3 * k + 4) / 2) *
        ∑' (n : ℕ), x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
        ‖x‖ ^ k * (M * (1 - ‖x‖)⁻¹) := by
      intro k
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      apply mul_le_mul _ _ (norm_nonneg _) (pow_nonneg hr0 _)
      · apply pow_le_pow_of_le_one hr0 hx.le
        apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
        nlinarith
      · rw [mul_comm M]
        exact tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hr0 hx).mul_right M)
          (DEta_term_bound hx k)
    refine squeeze_zero_norm hb ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hx).mul_const (M * (1 - ‖x‖)⁻¹)

theorem DEta_euler {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n => ((PowerSeries.coeff n (Eu ℤ) : ℤ) : ℂ) * x ^ n) (∏' n, (1 - x ^ (n + 1))) := by
  have hs := (DEta_eu_summable hx).of_norm
  set T := ∑' n, ((PowerSeries.coeff n (Eu ℤ) : ℤ) : ℂ) * x ^ n
  have h := hs.hasSum
  have hZ : HasSum (fun k : ℤ => ((Int.negOnePow k : ℤ) : ℂ) * x ^ pentagonal k) T := by
    have e := pentagonal_injective.hasSum_iff (f := fun n => ((PowerSeries.coeff n (Eu ℤ) : ℤ) : ℂ) * x ^ n)
      (a := T) (fun n hn => by simp [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn])
    rw [← e] at h
    convert h using 1
    ext k
    simp
  rw [← neg_injective.hasSum_iff (fun y hy => by absurd hy; use -y; simp)] at hZ
  have h2 := hZ.nat_add_neg_add_one
  have h3 : HasSum (fun k : ℕ => (-1 : ℂ) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1))) T := by
    convert h2 using 1
    ext k
    simp only [Function.comp_apply, neg_neg, Int.negOnePow_add]
    rw [Int.negOnePow_neg, Int.negOnePow_one, Units.val_mul, Int.coe_negOnePow_natCast]
    push_cast
    ring
  rw [DEta_tprod_eq_tsum hx, h3.tsum_eq]
  exact h

/-- The value of an integer power series at `x`. -/
noncomputable def DEta_ev (s : PowerSeries ℤ) (x : ℂ) : ℂ := ∑' n, ((PowerSeries.coeff n s : ℤ) : ℂ) * x ^ n

/-- The power series `s` converges absolutely at `x`. -/
def DEta_S (s : PowerSeries ℤ) (x : ℂ) : Prop :=
  Summable (fun n => ‖((PowerSeries.coeff n s : ℤ) : ℂ) * x ^ n‖)

theorem DEta_S_hasSum {s : PowerSeries ℤ} {x : ℂ} (h : DEta_S s x) :
    HasSum (fun n => ((PowerSeries.coeff n s : ℤ) : ℂ) * x ^ n) (DEta_ev s x) :=
  (Summable.of_norm h).hasSum

theorem DEta_mul {s t : PowerSeries ℤ} {x : ℂ} (hs : DEta_S s x) (ht : DEta_S t x) :
    DEta_S (s * t) x ∧ DEta_ev (s * t) x = DEta_ev s x * DEta_ev t x := by
  have e : ∀ n, ((PowerSeries.coeff n (s * t) : ℤ) : ℂ) * x ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, (((PowerSeries.coeff kl.1 s : ℤ) : ℂ) * x ^ kl.1) *
        (((PowerSeries.coeff kl.2 t : ℤ) : ℂ) * x ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun kl hkl => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]
    ring
  unfold DEta_S at hs ht
  constructor
  · unfold DEta_S
    simp_rw [e]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm (f := fun n => ((PowerSeries.coeff n s : ℤ) : ℂ) * x ^ n)
      (g := fun n => ((PowerSeries.coeff n t : ℤ) : ℂ) * x ^ n) hs ht
  · unfold DEta_ev
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := fun n => ((PowerSeries.coeff n s : ℤ) : ℂ) * x ^ n)
      (g := fun n => ((PowerSeries.coeff n t : ℤ) : ℂ) * x ^ n) hs ht]
    simp_rw [e]

theorem DEta_one (x : ℂ) : DEta_S 1 x ∧ DEta_ev 1 x = 1 := by
  have e : (fun n => ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * x ^ n) =
      fun n => if n = 0 then 1 else 0 := by
    ext n
    rw [PowerSeries.coeff_one]
    split_ifs with h <;> simp [h]
  constructor
  · unfold DEta_S
    simp_rw [fun n => congrFun e n]
    exact summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp at hn; simp [hn])
  · unfold DEta_ev
    rw [e]
    simp

theorem DEta_X (x : ℂ) : DEta_S PowerSeries.X x ∧ DEta_ev PowerSeries.X x = x := by
  have e : (fun n => ((PowerSeries.coeff n (PowerSeries.X : PowerSeries ℤ) : ℤ) : ℂ) * x ^ n) =
      fun n => if n = 1 then x else 0 := by
    ext n
    rw [PowerSeries.coeff_X]
    split_ifs with h <;> simp [h]
  constructor
  · unfold DEta_S
    simp_rw [fun n => congrFun e n]
    exact summable_of_ne_finset_zero (s := {1}) (fun n hn => by simp at hn; simp [hn])
  · unfold DEta_ev
    rw [e]
    simp

theorem DEta_pow {s : PowerSeries ℤ} {x : ℂ} (hs : DEta_S s x) (m : ℕ) :
    DEta_S (s ^ m) x ∧ DEta_ev (s ^ m) x = DEta_ev s x ^ m := by
  induction m with
  | zero => simpa using DEta_one x
  | succ m ih =>
    have := DEta_mul ih.1 hs
    rw [pow_succ, pow_succ, this.2, ih.2]
    exact ⟨this.1, rfl⟩

theorem DEta_expand {s : PowerSeries ℤ} {x : ℂ} (hs : DEta_S s (x ^ 11)) :
    DEta_S (PowerSeries.expand 11 (by norm_num) s) x ∧
      DEta_ev (PowerSeries.expand 11 (by norm_num) s) x = DEta_ev s (x ^ 11) := by
  have inj : Function.Injective (fun m : ℕ => 11 * m) := fun a b h => by simpa using h
  have hsupp : ∀ n ∉ Set.range (fun m : ℕ => 11 * m),
      ((PowerSeries.coeff n (PowerSeries.expand 11 (by norm_num) s) : ℤ) : ℂ) * x ^ n = 0 := by
    intro n hn
    rw [PowerSeries.coeff_expand_of_not_dvd]
    · simp
    · rintro ⟨m, rfl⟩; exact hn ⟨m, rfl⟩
  have hc : ∀ m, ((PowerSeries.coeff (11 * m) (PowerSeries.expand 11 (by norm_num) s) : ℤ) : ℂ) *
      x ^ (11 * m) = ((PowerSeries.coeff m s : ℤ) : ℂ) * (x ^ 11) ^ m := by
    intro m
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  have h1 : HasSum (fun n => ((PowerSeries.coeff n (PowerSeries.expand 11 (by norm_num) s) : ℤ) : ℂ) * x ^ n)
      (DEta_ev s (x ^ 11)) := by
    rw [← inj.hasSum_iff hsupp]
    convert DEta_S_hasSum hs using 1
    ext m
    exact hc m
  constructor
  · unfold DEta_S
    rw [← inj.summable_iff (fun n hn => by rw [hsupp n hn, norm_zero])]
    unfold DEta_S at hs
    refine hs.congr (fun m => ?_)
    simp only [Function.comp_apply]
    rw [hc m]
  · exact h1.tsum_eq

end

section
open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

theorem DEta_eu_ev {x : ℂ} (hx : ‖x‖ < 1) : DEta_ev (Eu ℤ) x = ∏' n, (1 - x ^ (n + 1)) :=
  (DEta_euler hx).tsum_eq

theorem DEta_V_norm (γ : SL(2, ℤ)) : ‖DEta_V γ‖ = 1 := by
  have h : ‖DEta_ζ‖ = 1 := norm_eq_one_of_pow_eq_one DEta_ζ_pow12 (by norm_num)
  simp [DEta_V, h]

/-- `|η(γτ)|² = |cτ + d| |η(τ)|²` for `γ ∈ SL(2, ℤ)`. -/
theorem norm_eta_sq_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ‖ModularForm.eta ((γ • τ : ℍ) : ℂ)‖ ^ 2 = ‖((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)‖ * ‖ModularForm.eta (τ : ℂ)‖ ^ 2 := by
  have h := congrArg norm (DEta_P_all γ τ)
  rw [norm_mul, norm_mul, DEta_V_norm, one_mul, norm_pow, norm_pow] at h
  exact h

end

end EtaCurves
