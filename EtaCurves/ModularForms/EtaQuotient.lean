import EtaCurves.ModularForms.Eta
import EtaCurves.ModularForms.QExpansion

/-!
# Eta quotients

An eta quotient that satisfies the usual conditions on its exponents is a modular form on `Γ₀(N)`.
-/

open PowerSeries
open UpperHalfPlane Complex

namespace EtaCurves

section
open scoped MatrixGroups Manifold

theorem Et_expand {d : ℕ} (hd : d ≠ 0) {s : ℤ⟦X⟧} {x : ℂ} (hs : DEta_S s (x ^ d)) :
    DEta_S (expand d hd s) x ∧ DEta_ev (expand d hd s) x = DEta_ev s (x ^ d) := by
  have inj : Function.Injective (fun m : ℕ => d * m) := fun a b h => by
    simpa [Nat.pos_of_ne_zero hd, hd] using h
  have hsupp : ∀ n ∉ Set.range (fun m : ℕ => d * m),
      ((coeff n (expand d hd s) : ℤ) : ℂ) * x ^ n = 0 := by
    intro n hn
    rw [coeff_expand_of_not_dvd]
    · simp
    · rintro ⟨m, rfl⟩; exact hn ⟨m, rfl⟩
  have hc : ∀ m, ((coeff (d * m) (expand d hd s) : ℤ) : ℂ) *
      x ^ (d * m) = ((coeff m s : ℤ) : ℂ) * (x ^ d) ^ m := by
    intro m
    rw [coeff_expand_mul, pow_mul]
  have h1 : HasSum (fun n => ((coeff n (expand d hd s) : ℤ) : ℂ) * x ^ n)
      (DEta_ev s (x ^ d)) := by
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

theorem Et_ef {d : ℕ} (hd : 0 < d) {x : ℂ} (hx : ‖x‖ < 1) :
    DEta_S (ef d) x ∧ DEta_ev (ef d) x = ∏' n : ℕ, (1 - (x ^ d) ^ (n + 1)) := by
  have hxd : ‖x ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx hd.ne'
  rw [ef_of_ne hd.ne']
  have := Et_expand hd.ne' (DEta_eu_summable hxd)
  exact ⟨this.1, by rw [this.2, DEta_eu_ev hxd]⟩

theorem Et_prod (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1) {x : ℂ} (hx : ‖x‖ < 1) :
    DEta_S (l.map fun p => ef p.1 ^ p.2).prod x ∧ DEta_ev (l.map fun p => ef p.1 ^ p.2).prod x =
      (l.map fun p => (∏' n : ℕ, (1 - (x ^ p.1) ^ (n + 1))) ^ p.2).prod := by
  induction l with
  | nil => simpa using DEta_one x
  | cons a l ih =>
    have ih := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    have ha := Et_ef (hl a List.mem_cons_self) hx
    have hp := DEta_pow ha.1 a.2
    have hm := DEta_mul hp.1 ih.1
    simp only [List.map_cons, List.prod_cons]
    exact ⟨hm.1, by rw [hm.2, hp.2, ha.2, ih.2]⟩

theorem Et_qprod (l : List (ℕ × ℕ)) (τ : ℂ) :
    (l.map fun p => Function.Periodic.qParam 24 ((p.1 : ℂ) * τ) ^ p.2).prod =
      Complex.exp (2 * Real.pi * Complex.I * τ * (((l.map fun p => p.1 * p.2).sum : ℕ) : ℂ) / 24) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring

theorem etaP_hasSum (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1)
    (h24 : 24 ∣ (l.map fun p => p.1 * p.2).sum) (τ : UpperHalfPlane) :
    HasSum (fun n : ℕ => ((coeff n (etaP l) : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n)
      ((l.map fun p => ModularForm.eta ((p.1 : ℂ) * τ) ^ p.2).prod) := by
  set q := Complex.exp (2 * Real.pi * Complex.I * τ) with hqdef
  have hq : ‖q‖ < 1 := by
    simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_qParam_lt_one 1 τ
  set m := (l.map fun p => p.1 * p.2).sum / 24 with hm
  have hP := Et_prod l hl hq
  have hX := DEta_pow (DEta_X q).1 m
  have h := DEta_mul hX.1 hP.1
  have key : DEta_ev (etaP l) q = (l.map fun p => ModularForm.eta ((p.1 : ℂ) * τ) ^ p.2).prod := by
    unfold etaP
    rw [h.2, hX.2, (DEta_X q).2, hP.2]
    unfold ModularForm.eta
    simp only [mul_pow, List.prod_map_mul, Et_qprod]
    congr 1
    · rw [hqdef, ← Complex.exp_nat_mul]; congr 1
      obtain ⟨k, hk⟩ := h24
      rw [hm, hk]; push_cast; rw [Nat.mul_div_cancel_left _ (by norm_num)]; ring
    · congr 1; apply List.map_congr_left; intro p _
      congr 2; ext n; congr 1
      rw [ModularForm.eta_q_eq_pow, hqdef, ← Complex.exp_nat_mul]
      congr 2; ring
  rw [← key]
  exact DEta_S_hasSum h.1

end

section
open scoped MatrixGroups Manifold ModularForm Pointwise

/-- The character sum of the eta product `l` modulo `M`. -/
def Et_cs (M : ℕ) (tab : List ℕ) (N : ℕ) (l : List (ℕ × ℕ)) (a b t d : ℕ) : ℕ :=
  (l.map fun p => p.2 / 2 * DEta_chiN M tab a (b * p.1 % M) (N / p.1 * t % M) d).sum

/-- The character sum vanishes modulo `M` for every `(a, b, t, d)`. -/
def Et_chk (M : ℕ) (tab : List ℕ) (N : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  (List.range M).all fun a => (List.range M).all fun b => (List.range M).all fun t =>
    (List.range M).all fun d => Et_cs M tab N l a b t d % M == 0

/-- A computable criterion for `∏ η(dτ)^r` to be a modular form of weight `k` on `Γ₀(N)`. -/
def Et_ok (N : ℕ) (l : List (ℕ × ℕ)) (k : ℤ) : Bool :=
  l.all (fun p => p.1 != 0 && N % p.1 == 0 && p.2 % 2 == 0) &&
  (l.map fun p => p.1 * p.2).sum % 24 == 0 &&
  k == (((l.map fun p => p.2 / 2).sum : ℕ) : ℤ) &&
  Et_chk 4 DEta_tab4 N l && Et_chk 3 DEta_tab3 N l

theorem Et_r_mul {M : ℕ} (hM : 0 < M) (x : ℤ) (n : ℕ) :
    DEta_r M (x * n) = DEta_r M x * n % M := by
  have : ((DEta_r M (x * n) : ℕ) : ℤ) = ((DEta_r M x * n % M : ℕ) : ℤ) := by
    push_cast
    rw [DEta_r_cast hM, DEta_r_cast hM]
    exact ((Int.mod_modEq x M).mul_right _).symm
  exact_mod_cast this

theorem Et_r_mul' {M : ℕ} (hM : 0 < M) (x : ℤ) (n : ℕ) :
    DEta_r M (n * x) = n * DEta_r M x % M := by
  rw [mul_comm, Et_r_mul hM, mul_comm]

/-- `Et_cs` on integer entries. -/
def Et_csZ (M : ℕ) (tab : List ℕ) (N : ℕ) (l : List (ℕ × ℕ)) (a b t d : ℤ) : ℕ :=
  (l.map fun p => p.2 / 2 * DEta_chiZ M tab a (b * p.1) ((N / p.1 : ℕ) * t) d).sum

theorem Et_csZ_eq {M : ℕ} (hM : 0 < M) (tab : List ℕ) (N : ℕ) (l : List (ℕ × ℕ)) (a b t d : ℤ) :
    Et_csZ M tab N l a b t d = Et_cs M tab N l (DEta_r M a) (DEta_r M b) (DEta_r M t) (DEta_r M d) := by
  unfold Et_csZ Et_cs DEta_chiZ
  congr 1
  apply List.map_congr_left
  intro p _
  rw [Et_r_mul hM, Et_r_mul' hM]

theorem Et_csZ_mod {M : ℕ} (hM : 0 < M) {tab : List ℕ} {N : ℕ} {l : List (ℕ × ℕ)}
    (h : Et_chk M tab N l = true) (a b t d : ℤ) : Et_csZ M tab N l a b t d % M = 0 := by
  rw [Et_csZ_eq hM]
  unfold Et_chk at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h _ (DEta_r_lt hM a) _ (DEta_r_lt hM b) _ (DEta_r_lt hM t) _ (DEta_r_lt hM d)

/-- The exponent of the multiplier of `η²`, from the matrix entries. -/
def Et_ee (a b c d : ℤ) : ℕ := 3 * DEta_chiZ 4 DEta_tab4 a b c d + 4 * DEta_chiZ 3 DEta_tab3 a b c d

/-- The exponent of the multiplier of the eta product `l`. -/
def Et_E (N : ℕ) (l : List (ℕ × ℕ)) (a b t d : ℤ) : ℕ :=
  (l.map fun p => p.2 / 2 * Et_ee a (b * p.1) ((N / p.1 : ℕ) * t) d).sum

theorem Et_E_eq (N : ℕ) (l : List (ℕ × ℕ)) (a b t d : ℤ) :
    Et_E N l a b t d = 3 * Et_csZ 4 DEta_tab4 N l a b t d + 4 * Et_csZ 3 DEta_tab3 N l a b t d := by
  induction l with
  | nil => simp [Et_E, Et_csZ]
  | cons p l ih =>
    simp only [Et_E, Et_csZ, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Et_ee]; ring

theorem Et_E_mod {N : ℕ} {l : List (ℕ × ℕ)} (h4 : Et_chk 4 DEta_tab4 N l = true)
    (h3 : Et_chk 3 DEta_tab3 N l = true) (a b t d : ℤ) : Et_E N l a b t d % 12 = 0 := by
  rw [Et_E_eq]
  have := Et_csZ_mod (by norm_num) h4 a b t d
  have := Et_csZ_mod (by norm_num) h3 a b t d
  omega

theorem Et_factor (γ : SL(2, ℤ)) {d : ℕ} (hd : 0 < d) (e : ℤ) (he : γ 1 0 = d * e) (τ : ℍ) :
    ModularForm.eta ((d : ℂ) * ((γ • τ : ℍ) : ℂ)) ^ 2 =
      DEta_ζ ^ Et_ee (γ 0 0) (γ 0 1 * d) e (γ 1 1) * DEta_den γ τ * ModularForm.eta ((d : ℂ) * τ) ^ 2 := by
  have hdet := DEta_det γ
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, γ 0 1 * d; e, γ 1 1], by
    rw [Matrix.det_fin_two_of]; rw [he] at hdet; linarith⟩
  have h00 : γ' 0 0 = γ 0 0 := rfl
  have h01 : γ' 0 1 = γ 0 1 * d := rfl
  have h10 : γ' 1 0 = e := rfl
  have h11 : γ' 1 1 = γ 1 1 := rfl
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let w : ℍ := ⟨(d : ℂ) * τ, by simpa using mul_pos hd' τ.im_pos⟩
  have hw : (w : ℂ) = (d : ℂ) * τ := rfl
  have h2 := DEta_P_all γ' w
  have hm : ((γ' • w : ℍ) : ℂ) = (d : ℂ) * ((γ • τ : ℍ) : ℂ) := by
    rw [DEta_coe_smul, DEta_coe_smul]
    have hn := DEta_den_ne γ τ
    have hn' := DEta_den_ne γ' w
    unfold DEta_den at hn hn' ⊢
    rw [h00, h01, h10, h11, hw] at *
    rw [he] at hn ⊢
    push_cast at hn hn' ⊢
    field_simp
  have hden : DEta_den γ' w = DEta_den γ τ := by
    unfold DEta_den
    rw [h10, h11, hw, he]; push_cast; ring
  have hV : DEta_V γ' = DEta_ζ ^ Et_ee (γ 0 0) (γ 0 1 * d) e (γ 1 1) := by
    simp only [DEta_V, DEta_e, Et_ee, h00, h01, h10, h11]
  rw [hm, hden, hV, hw] at h2
  exact h2

/-- `∏ η(dτ)^r` as a function on `ℍ`. -/
noncomputable def Et_F (l : List (ℕ × ℕ)) (τ : ℍ) : ℂ :=
  (l.map fun p => ModularForm.eta ((p.1 : ℂ) * τ) ^ p.2).prod

theorem Et_F_smul (N : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1 ∧ p.1 ∣ N ∧ 2 ∣ p.2)
    (γ : SL(2, ℤ)) (t : ℤ) (ht : γ 1 0 = N * t) (τ : ℍ) :
    Et_F l (γ • τ) = DEta_ζ ^ Et_E N l (γ 0 0) (γ 0 1) t (γ 1 1) *
      DEta_den γ τ ^ (l.map fun p => p.2 / 2).sum * Et_F l τ := by
  induction l with
  | nil => simp [Et_F, Et_E]
  | cons p l ih =>
    obtain ⟨hp0, ⟨q, hq⟩, ⟨r, hr⟩⟩ := hl p List.mem_cons_self
    have ih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [Et_F, Et_E, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hNq : N / p.1 = q := by rw [hq, Nat.mul_div_cancel_left q hp0]
    have hf := Et_factor γ hp0 ((N / p.1 : ℕ) * t) (by rw [ht, hNq, hq]; push_cast; ring) τ
    rw [hr, Nat.mul_div_cancel_left r two_pos, pow_mul, pow_mul, hf]
    rw [pow_add, pow_add, mul_pow, mul_pow, ← pow_mul]
    ring

theorem Et_F_slash (N : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1 ∧ p.1 ∣ N ∧ 2 ∣ p.2)
    (h4 : Et_chk 4 DEta_tab4 N l = true) (h3 : Et_chk 3 DEta_tab3 N l = true)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    Et_F l ∣[(((l.map fun p => p.2 / 2).sum : ℕ) : ℤ)] γ = Et_F l := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  obtain ⟨t, ht⟩ := hγ
  funext z
  rw [ModularForm.slash_action_eq'_iff, Et_F_smul N l hl γ t ht z, DEta_ζ_pow_mod,
    Et_E_mod h4 h3, pow_zero, one_mul, zpow_natCast]
  rfl

/-- `f` is bounded at every cusp in weight `k`. -/
def Et_Good (k : ℤ) (f : ℍ → ℂ) : Prop := ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] γ)

theorem Et_Good.cast {k k' : ℤ} {f : ℍ → ℂ} (h : Et_Good k f) (e : k = k') : Et_Good k' f := e ▸ h

theorem Et_Good.mul {k1 k2 : ℤ} {f g : ℍ → ℂ} (hf : Et_Good k1 f) (hg : Et_Good k2 g) :
    Et_Good (k1 + k2) (f * g) := by
  intro γ
  rw [ModularForm.mul_slash_SL2]
  exact Filter.BoundedAtFilter.mul (hf γ) (hg γ)

theorem Et_Good_const (c : ℂ) : Et_Good 0 (fun _ => c) := by
  intro γ
  have : ((fun _ => c : ℍ → ℂ) ∣[(0 : ℤ)] γ) = fun _ => c := by
    funext τ; rw [ModularForm.SL_slash_apply]; simp
  rw [this]
  exact Filter.const_boundedAtFilter _ c

theorem Et_Good.pow {k : ℤ} {f : ℍ → ℂ} (hf : Et_Good k f) (n : ℕ) : Et_Good (n * k) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact Et_Good_const 1
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul hf).cast (by push_cast; ring)

theorem Et_pow_slash (f : ℍ → ℂ) (k : ℤ) (n : ℕ) (γ : SL(2, ℤ)) :
    (f ^ n) ∣[(n : ℤ) * k] γ = (f ∣[k] γ) ^ n := by
  induction n with
  | zero =>
    funext τ; rw [ModularForm.SL_slash_apply]; simp
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) * k = n * k + k by push_cast; ring, pow_succ, ModularForm.mul_slash_SL2,
      ih, pow_succ]

theorem Et_root {h : ℍ → ℂ} {n : ℕ} (hn : n ≠ 0) (hb : IsBoundedAtImInfty (h ^ n)) :
    IsBoundedAtImInfty h := by
  rw [isBoundedAtImInfty_iff] at hb ⊢
  obtain ⟨M, A, hM⟩ := hb
  refine ⟨max 1 M, A, fun z hz => ?_⟩
  have h1 := hM z hz
  rw [Pi.pow_apply, norm_pow] at h1
  rcases le_or_gt ‖h z‖ 1 with h2 | h2
  · exact le_max_of_le_left h2
  · exact le_max_of_le_right ((le_self_pow₀ h2.le hn).trans h1)

theorem Et_Good.root {k : ℤ} {f : ℍ → ℂ} {n : ℕ} (hn : n ≠ 0) (h : Et_Good (n * k) (f ^ n)) :
    Et_Good k f := by
  intro γ
  have := h γ
  rw [Et_pow_slash] at this
  exact Et_root hn this

/-- The matrix `diag(d, 1)`. -/
noncomputable def Et_g (d : ℕ) (hd : 0 < d) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : ℝ), 0; 0, 1]
    (by simp [Matrix.det_fin_two]; exact hd.ne')

theorem Et_g_det (d : ℕ) (hd : 0 < d) : ((Et_g d hd).det : ℝ) = d := by
  simp [Et_g, Matrix.det_fin_two]

theorem Et_g_denom (d : ℕ) (hd : 0 < d) (τ : ℍ) : denom (Et_g d hd) (τ : ℂ) = 1 := by
  simp [Et_g, denom]

theorem Et_g_smul (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    ((Et_g d hd • τ : ℍ) : ℂ) = (d : ℂ) * τ := by
  rw [coe_smul_of_det_pos (by rw [Et_g_det]; exact_mod_cast hd), Et_g_denom]
  simp [Et_g, num]

theorem Et_slash_g (f : ℍ → ℂ) (k : ℤ) (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    (f ∣[k] Et_g d hd) τ = (d : ℂ) ^ (k - 1) * f (Et_g d hd • τ) := by
  rw [ModularForm.slash_apply, Et_g_denom, Et_g_det]
  have h : (0:ℝ) < (Et_g d hd : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Et_g_det]; exact_mod_cast hd
  simp [σ, h]
  ring

theorem Et_le_conj (d : ℕ) (hd : 0 < d) : Gam d ≤ ConjAct.toConjAct (Et_g d hd)⁻¹ • 𝒮ℒ := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  rw [SetLike.mem_coe, CongruenceSubgroup.Gamma0_mem] at hγ
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hγ
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, d * γ 0 1; t, γ 1 1], by
    rw [Matrix.det_fin_two]; simp; rw [ht] at hdet; linear_combination hdet⟩
  refine ⟨γ', ?_⟩
  rw [_root_.eq_mul_inv_iff_mul_eq]
  have key : ∀ (g : SL(2, ℤ)) i j,
      (Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) i j = ((g i j : ℤ) : ℝ) :=
    fun _ _ _ => rfl
  ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, key]
  fin_cases i <;> fin_cases j <;>
    simp [γ', Et_g, ht] <;> ring

/-- `Δ(dτ)` as a modular form of weight 12 on `Γ₀(d)`. -/
noncomputable def Et_lift (d : ℕ) (hd : 0 < d) : ModularForm (Gam d) 12 :=
  DBasic_restrict (ModularForm.translate DBasic_DeltaMF (Et_g d hd)) (Et_le_conj d hd)

theorem Et_lift_apply (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    Et_lift d hd τ = (d : ℂ) ^ 11 * ModularForm.eta ((d : ℂ) * τ) ^ 24 := by
  rw [Et_lift, DBasic_coe_restrict, ModularForm.coe_translate, Et_slash_g]
  have : DBasic_DeltaMF (Et_g d hd • τ) = ModularForm.discriminant (Et_g d hd • τ) := rfl
  rw [this, ModularForm.discriminant, Et_g_smul]
  norm_num

theorem Et_Good_eta24 (d : ℕ) (hd : 0 < d) :
    Et_Good 12 (fun τ : ℍ => ModularForm.eta ((d : ℂ) * τ) ^ 24) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hL : Et_Good 12 (Et_lift d hd) := fun γ => ModularFormClass.bdd_at_infty_slash (Et_lift d hd) γ
  have e : (fun τ : ℍ => ModularForm.eta ((d : ℂ) * τ) ^ 24) =
      (fun _ : ℍ => ((d : ℂ) ^ 11)⁻¹) * ⇑(Et_lift d hd) := by
    funext τ
    rw [Pi.mul_apply, Et_lift_apply, ← mul_assoc, inv_mul_cancel₀ (by norm_cast; positivity), one_mul]
  rw [e]
  exact ((Et_Good_const _).mul hL).cast (by norm_num)

theorem Et_Good_eta2 (d : ℕ) (hd : 0 < d) :
    Et_Good 1 (fun τ : ℍ => ModularForm.eta ((d : ℂ) * τ) ^ 2) := by
  refine Et_Good.root (n := 12) (by norm_num) ?_
  have e : (fun τ : ℍ => ModularForm.eta ((d : ℂ) * τ) ^ 2) ^ 12 =
      (fun τ : ℍ => ModularForm.eta ((d : ℂ) * τ) ^ 24) := by
    funext τ; rw [Pi.pow_apply, ← pow_mul]
  rw [e]
  exact (Et_Good_eta24 d hd).cast (by norm_num)

theorem Et_Good_F (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1 ∧ 2 ∣ p.2) :
    Et_Good (((l.map fun p => p.2 / 2).sum : ℕ) : ℤ) (Et_F l) := by
  induction l with
  | nil =>
    have : Et_F [] = fun _ => 1 := by funext τ; simp [Et_F]
    rw [this]; exact (Et_Good_const 1).cast (by simp)
  | cons p l ih =>
    obtain ⟨hp0, ⟨r, hr⟩⟩ := hl p List.mem_cons_self
    have ih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have e : Et_F (p :: l) = (fun τ : ℍ => ModularForm.eta ((p.1 : ℂ) * τ) ^ 2) ^ r * Et_F l := by
      funext τ
      simp only [Et_F, List.map_cons, List.prod_cons, Pi.mul_apply, Pi.pow_apply]
      rw [hr, pow_mul]
    rw [e]
    refine (((Et_Good_eta2 p.1 hp0).pow r).mul ih).cast ?_
    simp only [List.map_cons, List.sum_cons, hr, Nat.mul_div_cancel_left r two_pos]
    push_cast; ring

theorem Et_G_diff (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1) {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (fun w : ℂ => (l.map fun p => ModularForm.eta ((p.1 : ℂ) * w) ^ p.2).prod) z := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have ih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hp0 := hl p List.mem_cons_self
    simp only [List.map_cons, List.prod_cons]
    have hpz : ((p.1 : ℂ) * z) ∈ upperHalfPlaneSet := by
      show 0 < ((p.1 : ℂ) * z).im
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      positivity
    have h2 := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hpz
    have hc : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta ((p.1 : ℂ) * w)) z :=
      h2.comp z (differentiableAt_id.const_mul _)
    exact (hc.pow p.2).mul ih

theorem Et_F_mdiff (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.1) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Et_F l) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hG : DifferentiableOn ℂ
      (fun w : ℂ => (l.map fun p => ModularForm.eta ((p.1 : ℂ) * w) ^ p.2).prod) upperHalfPlaneSet :=
    fun z hz => (Et_G_diff l hl hz).differentiableWithinAt
  refine hG.congr ?_
  intro z hz
  simp [Et_F, ofComplex_apply_of_im_pos hz]

/-- A modular form on `Γ₀(N)` from a function with the transformation law, holomorphy and
boundedness at the cusps. -/
noncomputable def Et_mk (N : ℕ) [NeZero N] {k : ℤ} (F : ℍ → ℂ)
    (hslash : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, F ∣[k] γ = F)
    (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hb : Et_Good k F) : ModularForm (Gam N) k where
  toFun := F
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    exact hslash g hg
  holo' := hol
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ => hb γ

/-- An eta product that passes `Et_ok` is the `q`-expansion of a modular form. -/
theorem IsQN_etaP (N : ℕ) [NeZero N] (l : List (ℕ × ℕ)) (k : ℤ) (h : Et_ok N l k = true) :
    IsQN N k (etaP l) := by
  simp only [Et_ok, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hl, h24⟩, hk⟩, h4⟩, h3⟩ := h
  have hl' : ∀ p ∈ l, 0 < p.1 ∧ p.1 ∣ N ∧ 2 ∣ p.2 := fun p hp =>
    ⟨Nat.pos_of_ne_zero (hl p hp).1.1, Nat.dvd_of_mod_eq_zero (hl p hp).1.2, Nat.dvd_of_mod_eq_zero (hl p hp).2⟩
  have hl0 : ∀ p ∈ l, 0 < p.1 := fun p hp => (hl' p hp).1
  subst hk
  let f := Et_mk N (Et_F l) (Et_F_slash N l hl' h4 h3) (Et_F_mdiff l hl0)
    (Et_Good_F l fun p hp => ⟨(hl' p hp).1, (hl' p hp).2.2⟩)
  refine ⟨f, ?_⟩
  ext n
  rw [coeff_map]
  refine (ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_Gam N) (f := f)
    (c := fun n => ((coeff n (etaP l) : ℤ) : ℂ)) (fun τ => ?_) n).symm
  have := etaP_hasSum l hl0 (Nat.dvd_of_mod_eq_zero h24) τ
  have hq : Function.Periodic.qParam 1 (τ : ℂ) = cexp (2 * Real.pi * Complex.I * τ) := by
    simp [Function.Periodic.qParam]
  rw [hq]
  exact this

end

end EtaCurves
