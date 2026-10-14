import EtaCurves.Basic

/-!
# Twists

Point counts and eta quotients of quadratic and quartic twists.
-/

open PowerSeries

namespace EtaCurves

/-- `f` and `g` agree up to degree `n`. -/
def Tw_eq (n : ℕ) (f g : ℤ⟦X⟧) : Prop := ∀ k ≤ n, coeff k f = coeff k g

theorem Tw_eq_mul {n : ℕ} {f g f' g' : ℤ⟦X⟧} (h : Tw_eq n f g) (h' : Tw_eq n f' g') :
    Tw_eq n (f * f') (g * g') := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have := hx
  rw [h x.1 (by omega), h' x.2 (by omega)]

theorem Tw_eq_expand {n d : ℕ} (hd : d ≠ 0) {f g : ℤ⟦X⟧} (h : Tw_eq n f g) :
    Tw_eq n (expand d hd f) (expand d hd g) := by
  intro k hk
  rw [coeff_expand, coeff_expand]
  split_ifs
  · exact h _ (le_trans (Nat.div_le_self _ _) hk)
  · rfl

theorem Tw_eq_rescale {n : ℕ} (a : ℤ) {f g : ℤ⟦X⟧} (h : Tw_eq n f g) :
    Tw_eq n (rescale a f) (rescale a g) := by
  intro k hk; rw [coeff_rescale, coeff_rescale, h k hk]

theorem Tw_eq_one_prod {n : ℕ} (t : Finset ℕ) (ht : ∀ i ∈ t, n < i + 1) :
    Tw_eq n 1 (∏ i ∈ t, (1 - X ^ (i + 1) : ℤ⟦X⟧)) := by
  induction t using Finset.induction_on with
  | empty => intro k _; simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h2 := ih fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have h1 : Tw_eq n 1 (1 - X ^ (a + 1)) := by
      intro k hk
      have := ht a (Finset.mem_insert_self a t)
      simp [coeff_X_pow, show k ≠ a + 1 by omega]
    have := Tw_eq_mul h1 h2
    rwa [one_mul] at this

/-- The truncated Euler product `∏_{i < N} (1 - X^{i+1})`. -/
noncomputable def Tw_A (N : ℕ) : ℤ⟦X⟧ := ∏ i ∈ Finset.range N, (1 - X ^ (i + 1))

theorem Tw_A_eq {n N : ℕ} (hN : n ≤ N) : Tw_eq n (Tw_A N) (pentagonalSeries ℤ) := by
  intro k hk
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℤ k)
  have hsub : s ⊆ s ∪ Finset.range N := Finset.subset_union_left
  rw [← hs _ hsub, ← Finset.union_sdiff_of_subset (Finset.subset_union_right (s₁ := s)),
    Finset.prod_union Finset.disjoint_sdiff]
  have := Tw_eq_mul (fun j _ => rfl : Tw_eq n (Tw_A N) (Tw_A N))
    (Tw_eq_one_prod ((s ∪ Finset.range N) \ Finset.range N) (fun i hi => by
      simp at hi; omega))
  rw [mul_one] at this
  exact this k hk

theorem Tw_fin (N : ℕ) :
    (∏ i ∈ Finset.range (2 * N), (1 - (-X) ^ (i + 1) : ℤ⟦X⟧)) * Tw_A (2 * N) *
      (∏ i ∈ Finset.range N, (1 - X ^ (4 * (i + 1)) : ℤ⟦X⟧)) =
    (∏ i ∈ Finset.range N, (1 - X ^ (2 * (i + 1)) : ℤ⟦X⟧)) ^ 2 *
      (∏ i ∈ Finset.range (2 * N), (1 - X ^ (2 * (i + 1)) : ℤ⟦X⟧)) := by
  induction N with
  | zero => simp [Tw_A]
  | succ N ih =>
    rw [Tw_A] at ih ⊢
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    simp only [Finset.prod_range_succ]
    have e1 : (-X : ℤ⟦X⟧) ^ (2 * N + 1 + 1) = X ^ (2 * N + 1 + 1) :=
      Even.neg_pow ⟨N + 1, by ring⟩ _
    have e2 : (-X : ℤ⟦X⟧) ^ (2 * N + 1) = - X ^ (2 * N + 1) := Odd.neg_pow ⟨N, rfl⟩ _
    rw [e1, e2]
    linear_combination (1 - X ^ (2 * N + 1) * X) ^ 2 * (1 - X ^ (2 * N + 1) * X ^ (2 * N + 1)) *
      (1 - X ^ (2 * N + 1) * X ^ (2 * N + 1) * X ^ 2) * ih

theorem Tw_expand_A (d : ℕ) (hd : d ≠ 0) (N : ℕ) :
    expand d hd (Tw_A N) = ∏ i ∈ Finset.range N, (1 - X ^ (d * (i + 1)) : ℤ⟦X⟧) := by
  simp [Tw_A, map_prod, pow_mul]

theorem Tw_rescale_A (N : ℕ) :
    rescale (-1 : ℤ) (Tw_A N) = ∏ i ∈ Finset.range N, (1 - (-X) ^ (i + 1) : ℤ⟦X⟧) := by
  simp [Tw_A, map_prod]

/-- `E(-q) E(q) E(q⁴) = E(q²)³`. -/
theorem Tw_key : rescale (-1 : ℤ) (pentagonalSeries ℤ) * ef 1 * ef 4 = ef 2 ^ 3 := by
  ext n
  rw [ef_of_ne one_ne_zero, expand_one_apply, ef_of_ne (by norm_num : (4:ℕ) ≠ 0),
    ef_of_ne (by norm_num : (2:ℕ) ≠ 0), pow_succ]
  have h1 := Tw_eq_rescale (-1) (Tw_A_eq (n := n) (N := 2 * n) (by omega))
  have h2 := Tw_A_eq (n := n) (N := 2 * n) (by omega)
  have h3 := Tw_eq_expand (by norm_num : (4:ℕ) ≠ 0) (Tw_A_eq (n := n) (N := n) le_rfl)
  have h4 := Tw_eq_expand (by norm_num : (2:ℕ) ≠ 0) (Tw_A_eq (n := n) (N := n) le_rfl)
  have h5 := Tw_eq_expand (by norm_num : (2:ℕ) ≠ 0) (Tw_A_eq (n := n) (N := 2 * n) (by omega))
  have L := Tw_eq_mul (Tw_eq_mul h1 h2) h3 n le_rfl
  have R := Tw_eq_mul (Tw_eq_mul h4 h4) h5 n le_rfl
  rw [← L, sq, ← R, Tw_rescale_A, Tw_expand_A, Tw_expand_A, Tw_expand_A, Tw_fin, sq]

theorem Tw_ef_expand (k d : ℕ) (hk : k ≠ 0) (hd : d ≠ 0) : expand k hk (ef d) = ef (k * d) := by
  rw [ef_of_ne hd, ef_of_ne (mul_ne_zero hk hd), expand_mul]

theorem Tw_rescale_expand (a : ℤ) (d : ℕ) (hd : d ≠ 0) (f : ℤ⟦X⟧) :
    rescale a (expand d hd f) = expand d hd (rescale (a ^ d) f) := by
  ext n
  simp only [coeff_rescale, coeff_expand]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd), pow_mul]
  · simp

theorem Tw_R_even (d : ℕ) (h : Even d) : rescale (-1 : ℤ) (ef d) = ef d := by
  by_cases hd : d = 0
  · subst hd; simp [ef]
  rw [ef_of_ne hd, Tw_rescale_expand _ _ hd, h.neg_one_pow, rescale_one, RingHom.id_apply]

theorem Tw_R_odd (d : ℕ) (h : Odd d) :
    rescale (-1 : ℤ) (ef d) = expand d h.pos.ne' (rescale (-1 : ℤ) (pentagonalSeries ℤ)) := by
  rw [ef_of_ne h.pos.ne', Tw_rescale_expand _ _ h.pos.ne', h.neg_one_pow]

theorem Tw_key_odd (d : ℕ) (h : Odd d) :
    rescale (-1 : ℤ) (ef d) * ef d * ef (4 * d) = ef (2 * d) ^ 3 := by
  have hd := h.pos.ne'
  have := congrArg (expand d hd) Tw_key
  simp only [map_mul, map_pow, Tw_ef_expand _ _ hd one_ne_zero,
    Tw_ef_expand _ _ hd (by norm_num : (4:ℕ) ≠ 0), Tw_ef_expand _ _ hd (by norm_num : (2:ℕ) ≠ 0)] at this
  rw [mul_one, mul_comm d 4, mul_comm d 2] at this
  rw [Tw_R_odd d h, this]

theorem Tw_cc (d : ℕ) : constantCoeff (ef d) = 1 := constantCoeff_ef d

theorem Tw_coeff2 (h : ℤ⟦X⟧) (n : ℕ) :
    coeff n (X * expand 2 (by norm_num) h) = if n % 2 = 1 then coeff (n / 2) h else 0 := by
  rcases n with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_expand]
    split_ifs with h1 h2 h2
    · rw [show (m + 1) / 2 = m / 2 by omega]
    · exact absurd h2 (by omega)
    · exact absurd h1 (by omega)
    · rfl

/-- If `D h = M` and `D` has constant term 1, then `M D⁻¹ = h`. -/
theorem Tw_div {D M h : ℤ⟦X⟧} (hc : constantCoeff D = 1) (e : D * h = M) :
    X * M * D.invOfUnit 1 = X * h := by
  rw [← e, mul_comm D h, ← mul_assoc, mul_assoc _ D, mul_invOfUnit D 1 (by simpa using hc), mul_one]

theorem Tw_ef_expand' (k d : ℕ) (hk : k ≠ 0) : expand k hk (ef d) = ef (k * d) := by
  by_cases hd : d = 0
  · subst hd; simp [ef]
  exact Tw_ef_expand k d hk hd

theorem Tw_k1 : rescale (-1 : ℤ) (ef 1) * ef 1 * ef 4 = ef 2 ^ 3 := Tw_key_odd 1 odd_one

theorem Tw_k3 : rescale (-1 : ℤ) (ef 3) * ef 3 * ef 12 = ef 6 ^ 3 := Tw_key_odd 3 ⟨1, rfl⟩

end EtaCurves
