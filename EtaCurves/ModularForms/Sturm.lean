import EtaCurves.ModularForms.QExpansion

/-!
# Sturm bound

A modular form on `Γ₀(N)` is zero if enough of its first coefficients vanish. A computation checks
the index of `Γ₀(N)`.
-/

open PowerSeries
open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

namespace EtaCurves

section
open Filter Asymptotics Topology

theorem St_relIndex (N : ℕ) [NeZero N] :
    (Gam N).relIndex 𝒮ℒ = (CongruenceSubgroup.Gamma0 N).index := by
  rw [← Subgroup.index_comap, Subgroup.comap_map_eq_self_of_injective
    Matrix.SpecialLinearGroup.mapGL_injective]

theorem St_norm_bigO {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gam N) k) (E : ℍ → ℝ)
    (hf : (⇑f) =O[atImInfty] E) :
    (⇑(ModularForm.norm 𝒮ℒ f)) =O[atImInfty] E := by
  let := Fintype.ofFinite (𝒮ℒ ⧸ (Gam N).subgroupOf 𝒮ℒ)
  classical
  let q0 : 𝒮ℒ ⧸ (Gam N).subgroupOf 𝒮ℒ := QuotientGroup.mk 1
  have hfac : ∀ q ∈ (Finset.univ : Finset (𝒮ℒ ⧸ (Gam N).subgroupOf 𝒮ℒ)),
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

/-- Sturm bound: if `[SL₂(ℤ) : Γ₀(N)] ≤ I` and `a_n = 0` for `12 n ≤ k I`, then `s = 0`. -/
theorem IsQN.eq_zero {N : ℕ} [NeZero N] {k : ℤ} {s : ℤ⟦X⟧} (I : ℕ)
    (hI : (CongruenceSubgroup.Gamma0 N).index ≤ I) (hs : IsQN N k s)
    (hc : ∀ n : ℕ, (n : ℤ) * 12 ≤ k * I → coeff n s = 0) : s = 0 := by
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
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    set K := k * I / 12 with hK
    have hcf : ∀ n ≤ K, coeff n (qExpansion 1 f) = 0 := by
      intro n hn; rw [hf, coeff_map, hc n (by
        have : n * 12 ≤ k * I := by
          have := Nat.div_mul_le_self (k * I) 12
          nlinarith
        exact_mod_cast this)]; simp
    have hN := St_norm_bigO f _ (DQ_bigO_of_coeff f (one_mem_Gam N) K hcf)
    have hNc := DQ_coeff_of_bigO (ModularForm.norm 𝒮ℒ f) one_mem_strictPeriods_SL K hN
    have h0 : ModularForm.norm 𝒮ℒ f = 0 := by
      apply ModularForm.sturm_bound_levelOne
      have hcard : Nat.card (𝒮ℒ ⧸ (Gam N).subgroupOf 𝒮ℒ) ≤ I := by
        have := St_relIndex N
        rw [Subgroup.relIndex, Subgroup.index] at this
        omega
      have hle : ((k : ℤ) * (Nat.card (𝒮ℒ ⧸ (Gam N).subgroupOf 𝒮ℒ) : ℤ)).toNat / 12 ≤ K := by
        rw [show ((k : ℤ) * (Nat.card (𝒮ℒ ⧸ (Gam N).subgroupOf 𝒮ℒ) : ℤ)) =
          ((k * Nat.card (𝒮ℒ ⧸ (Gam N).subgroupOf 𝒮ℒ) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hcard)
      refine lt_of_lt_of_le (b := ((K + 1 : ℕ) : ℕ∞)) (by exact_mod_cast (by omega)) ?_
      exact PowerSeries.nat_le_order _ _ (fun i hi => hNc i (by omega))
    have := (ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp h0
    ext τ; exact congrFun this τ

end

/-- The key of `(u a, u c)` modulo `N`. -/
def St_g (N a c u : ℕ) : ℕ := (u * a % N) * N + (u * c % N)

/-- The smallest key of `(u a, u c)` over units `u` modulo `N`. -/
def St_canon (N a c : ℕ) : ℕ :=
  (List.range N).foldr (fun u m => if Nat.gcd u N = 1 then min m (St_g N a c u) else m) (N * N)

/-- `L` contains the key of every primitive pair `(a, c)` modulo `N`. -/
def St_chk (N : ℕ) (L : List ℕ) : Bool :=
  (List.range N).all fun a => (List.range N).all fun c =>
    !(Nat.gcd (Nat.gcd a c) N == 1) || L.contains (St_canon N a c)

theorem St_foldr_spec (N : ℕ) (g : ℕ → ℕ) (l : List ℕ) :
    l.foldr (fun u m => if Nat.gcd u N = 1 then min m (g u) else m) (N * N) = N * N ∨
    ∃ u ∈ l, Nat.gcd u N = 1 ∧
      l.foldr (fun u m => if Nat.gcd u N = 1 then min m (g u) else m) (N * N) = g u := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    split_ifs with hx
    · rcases le_total (l.foldr (fun u m => if Nat.gcd u N = 1 then min m (g u) else m) (N * N)) (g x)
        with h | h
      · rw [min_eq_left h]
        rcases ih with ih | ⟨u, hu, hu1, hu2⟩
        · left; exact ih
        · right; exact ⟨u, List.mem_cons_of_mem _ hu, hu1, hu2⟩
      · rw [min_eq_right h]; right; exact ⟨x, List.mem_cons_self, hx, rfl⟩
    · rcases ih with ih | ⟨u, hu, hu1, hu2⟩
      · left; exact ih
      · right; exact ⟨u, List.mem_cons_of_mem _ hu, hu1, hu2⟩

theorem St_foldr_le (N : ℕ) (g : ℕ → ℕ) (l : List ℕ) (v : ℕ) (hv : v ∈ l) (hv1 : Nat.gcd v N = 1) :
    l.foldr (fun u m => if Nat.gcd u N = 1 then min m (g u) else m) (N * N) ≤ g v := by
  induction l with
  | nil => simp at hv
  | cons x l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [if_pos hv1]; exact min_le_right _ _
    · split_ifs
      · exact (min_le_left _ _).trans (ih hv)
      · exact ih hv

theorem St_canon_spec {N : ℕ} (hN : 2 ≤ N) (a c : ℕ) :
    ∃ u, Nat.gcd u N = 1 ∧ St_canon N a c = St_g N a c u := by
  have hle := St_foldr_le N (St_g N a c) (List.range N) 1 (List.mem_range.mpr (by omega))
    (Nat.gcd_one_left N)
  have hlt : St_g N a c 1 < N * N := by
    unfold St_g
    have h1 := Nat.mod_lt (1 * a) (by omega : N > 0)
    have h2 := Nat.mod_lt (1 * c) (by omega : N > 0)
    nlinarith
  rcases St_foldr_spec N (St_g N a c) (List.range N) with h | ⟨u, -, hu1, hu2⟩
  · exfalso; omega
  · exact ⟨u, hu1, hu2⟩

theorem St_g_inj {N a c u a' c' u' : ℕ} (hN : 0 < N) (h : St_g N a c u = St_g N a' c' u') :
    u * a % N = u' * a' % N ∧ u * c % N = u' * c' % N := by
  unfold St_g at h
  have h1 := Nat.mod_lt (u * c) hN
  have h2 := Nat.mod_lt (u' * c') hN
  have e1 : ((u * a % N) * N + (u * c % N)) % N = u * c % N := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  have e2 : ((u' * a' % N) * N + (u' * c' % N)) % N = u' * c' % N := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  have e3 : ((u * a % N) * N + (u * c % N)) / N = u * a % N := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt h1, zero_add]
  have e4 : ((u' * a' % N) * N + (u' * c' % N)) / N = u' * a' % N := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt h2, zero_add]
  refine ⟨?_, ?_⟩
  · rw [← e3, ← e4, h]
  · rw [← e1, ← e2, h]

/-- The key of the first column of `γ` modulo `N`. -/
def St_key (N : ℕ) (γ : SL(2, ℤ)) : ℕ :=
  St_canon N ((γ 0 0 : ℤ) : ZMod N).val ((γ 1 0 : ℤ) : ZMod N).val

theorem St_key_inj {N : ℕ} (hN : 2 ≤ N) {γ δ : SL(2, ℤ)} (h : St_key N γ = St_key N δ) :
    γ⁻¹ * δ ∈ CongruenceSubgroup.Gamma0 N := by
  have : NeZero N := ⟨by omega⟩
  rw [CongruenceSubgroup.Gamma0_mem]
  have e : ((γ⁻¹ * δ) 1 0 : ℤ) = -γ 1 0 * δ 0 0 + γ 0 0 * δ 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
  rw [e]; push_cast
  unfold St_key at h
  generalize ((γ 0 0 : ℤ) : ZMod N) = A, ((γ 1 0 : ℤ) : ZMod N) = C,
    ((δ 0 0 : ℤ) : ZMod N) = A', ((δ 1 0 : ℤ) : ZMod N) = C' at h ⊢
  obtain ⟨u, hu, hu'⟩ := St_canon_spec hN A.val C.val
  obtain ⟨v, hv, hv'⟩ := St_canon_spec hN A'.val C'.val
  rw [hu', hv'] at h
  obtain ⟨h1, h2⟩ := St_g_inj (by omega) h
  have k1 := congrArg (fun x : ℕ => (x : ZMod N)) h1
  have k2 := congrArg (fun x : ℕ => (x : ZMod N)) h2
  simp only [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val] at k1 k2
  have uu : IsUnit ((u : ZMod N) * (v : ZMod N)) :=
    ((ZMod.isUnit_iff_coprime u N).mpr hu).mul ((ZMod.isUnit_iff_coprime v N).mpr hv)
  have : ((u : ZMod N) * (v : ZMod N)) * (-C * A' + A * C') = 0 := by
    linear_combination (↑v * C' : ZMod N) * k1 - (↑v * A' : ZMod N) * k2
  exact (uu.mul_right_eq_zero).mp this

theorem St_prim {N : ℕ} (hN : 2 ≤ N) (γ : SL(2, ℤ)) :
    Nat.gcd (Nat.gcd ((γ 0 0 : ℤ) : ZMod N).val ((γ 1 0 : ℤ) : ZMod N).val) N = 1 := by
  have : NeZero N := ⟨by omega⟩
  set g := Nat.gcd (Nat.gcd ((γ 0 0 : ℤ) : ZMod N).val ((γ 1 0 : ℤ) : ZMod N).val) N
  have hgN : g ∣ N := Nat.gcd_dvd_right _ _
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  have h1 := congrArg (fun x : ℤ => (x : ZMod N)) hdet
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one] at h1
  have h2 := congrArg (ZMod.castHom hgN (ZMod g)) h1
  simp only [map_sub, map_mul, map_one] at h2
  have hA : ZMod.castHom hgN (ZMod g) ((γ 0 0 : ℤ) : ZMod N) = 0 := by
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]
    exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hC : ZMod.castHom hgN (ZMod g) ((γ 1 0 : ℤ) : ZMod N) = 0 := by
    rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]
    exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  rw [hA, hC] at h2
  simp at h2
  exact ZMod.subsingleton_iff.mp (subsingleton_of_zero_eq_one h2)

theorem St_index_le (N : ℕ) (hN : 2 ≤ N) (L : List ℕ) (hL : St_chk N L = true) (I : ℕ)
    (hI : L.length = I) : (CongruenceSubgroup.Gamma0 N).index ≤ I := by
  subst hI
  classical
  have : NeZero N := ⟨by omega⟩
  have hmem : ∀ γ : SL(2, ℤ), St_key N γ ∈ L.toFinset := by
    intro γ
    unfold St_chk at hL
    rw [List.all_eq_true] at hL
    have ha := hL _ (List.mem_range.mpr (ZMod.val_lt ((γ 0 0 : ℤ) : ZMod N)))
    rw [List.all_eq_true] at ha
    have hc := ha _ (List.mem_range.mpr (ZMod.val_lt ((γ 1 0 : ℤ) : ZMod N)))
    rw [St_prim hN γ] at hc
    simpa [St_key] using hc
  rw [Subgroup.index]
  refine (Nat.card_le_card_of_injective (β := L.toFinset)
    (fun q => ⟨St_key N (Quotient.out q), hmem _⟩) ?_).trans ?_
  · intro q1 q2 h
    have := St_key_inj hN (Subtype.ext_iff.mp h)
    rw [← Quotient.out_eq q1, ← Quotient.out_eq q2]
    exact (QuotientGroup.eq).mpr this
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact List.toFinset_card_le L

end EtaCurves
