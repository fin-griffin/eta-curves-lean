import EtaCurves.ModularForms.Eisenstein

/-!
# Assembly

If `p` and `t` divide `#E(𝔽_p) - (p + 1 - a_p)` and `|a_p| < (t - 1) p`, then the difference is
zero. This file also proves the Eisenstein congruences `a_n ≡ σ(n) (mod ℓ)`.
-/

namespace EtaCurves

section
open PowerSeries

theorem As_castq (q : ℕ) : ((q : ℕ) : (ZMod q)⟦X⟧) = 0 := by
  rw [← map_natCast (C (R := ZMod q)), ZMod.natCast_self, map_zero]

/-- If `p` and `t` divide `n - (p + 1 - c)`, `|c| < B p` with `B < t` and `1 ≤ n ≤ 2p + 1`, then `n
= p + 1 - c`. -/
theorem As_main (p : ℕ) [hpf : Fact p.Prime] (n : ℕ) (c : ℤ) (t B : ℕ) (hBt : B + 1 ≤ t)
    (hcop : Nat.Coprime p t)
    (hp : ((n : ℕ) : ZMod p) = 1 - ((c : ℤ) : ZMod p))
    (ht : (t : ℤ) ∣ (n : ℤ) - (p + 1 - c))
    (hb : |c| < B * p) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * p + 1) :
    (n : ℤ) = p + 1 - c := by
  set D : ℤ := (n : ℤ) - (p + 1 - c) with hD
  have h1 : (p : ℤ) ∣ D := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hD]
    push_cast; rw [hp]; simp
  have hc : IsCoprime (p : ℤ) t := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast hcop
  obtain ⟨k, hk⟩ := hc.mul_dvd h1 ht
  have hlt : |D| < (B + 1) * p := by
    rw [abs_lt] at hb ⊢
    constructor <;> push_cast [hD] <;> nlinarith
  have hD0 : D = 0 := by
    rw [hk] at hlt ⊢
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hpf.out.pos
    have ht0 : (0 : ℤ) < t := by omega
    have : |k| < 1 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < p * t)] at hlt
      have : ((B : ℤ) + 1) ≤ t := by exact_mod_cast hBt
      by_contra hk1
      rw [not_lt] at hk1
      have h3 : (p : ℤ) * t ≤ p * t * |k| := le_mul_of_one_le_right (by positivity) hk1
      nlinarith
    have : k = 0 := by rw [abs_lt] at this; omega
    simp [this]
  linarith

theorem As_dvd_of_map {q : ℕ} {f G : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod q)) f = PowerSeries.map (Int.castRingHom (ZMod q)) G)
    (n : ℕ) : (q : ℤ) ∣ coeff n f - coeff n G := by
  have := congrArg (coeff n) h
  simp only [coeff_map, eq_intCast] at this
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp this.symm

theorem As_cong_prime (q : ℕ) [hq : Fact q.Prime] (f G S : ℤ⟦X⟧)
    (h : f ^ 2 - G ^ 2 = (q : ℤ⟦X⟧) * S) (hf : coeff 1 f = 1) (hG : coeff 1 G = 1) (n : ℕ) :
    (q : ℤ) ∣ coeff n f - coeff n G := by
  apply As_dvd_of_map
  set φ := PowerSeries.map (Int.castRingHom (ZMod q))
  have h' := congrArg φ h
  rw [map_mul, map_sub, map_pow, map_pow, map_natCast, As_castq, zero_mul] at h'
  have : (φ f - φ G) * (φ f + φ G) = 0 := by rw [← h']; ring
  rcases mul_eq_zero.mp this with h0 | h0
  · exact sub_eq_zero.mp h0
  · by_cases h2 : q = 2
    · subst h2
      have : φ f + φ G = φ f - φ G := by
        rw [sub_eq_add_neg]; congr 1
        ext m; simp only [map_neg, coeff_map]
        exact (ZMod.neg_eq_self_mod_two _).symm
      rw [this] at h0; exact sub_eq_zero.mp h0
    · exfalso
      have := congrArg (coeff 1) h0
      simp only [φ, map_add, coeff_map, hf, hG, map_zero, eq_intCast, Int.cast_one] at this
      have h2' : ((2 : ℕ) : ZMod q) = 0 := by rw [← this]; norm_num
      rw [ZMod.natCast_eq_zero_iff] at h2'
      exact h2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp h2')

theorem As_cong_four (f G S : ℤ⟦X⟧)
    (h : f ^ 2 - G ^ 2 = 8 * S) (hf : coeff 1 f = 1) (hG : coeff 1 G = 1) (n : ℕ) :
    (4 : ℤ) ∣ coeff n f - coeff n G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : ∀ m, (2 : ℤ) ∣ coeff m f - coeff m G := fun m =>
    As_cong_prime 2 f G (4 * S) (by rw [h]; push_cast; ring) hf hG m
  set e : ℤ⟦X⟧ := PowerSeries.mk fun m => (coeff m f - coeff m G) / 2
  have he : f - G = 2 * e := by
    ext m
    rw [show (2 : ℤ⟦X⟧) = C (2 : ℤ) by rfl, coeff_C_mul, coeff_mk, map_sub]
    exact (Int.mul_ediv_cancel' (h2 m)).symm
  have hfe : f = G + 2 * e := by rw [← he]; ring
  have h' : (2 : ℤ⟦X⟧) * (2 * (e * (G + e) - 2 * S)) = 0 := by
    rw [← sub_eq_zero.mpr h, hfe]; ring
  have h2ne : (2 : ℤ⟦X⟧) ≠ 0 := by
    intro h0; have := congrArg (coeff 0) h0
    rw [show (2 : ℤ⟦X⟧) = C (2 : ℤ) by rfl, coeff_zero_C] at this; simp at this
  have h'' : e * (G + e) = 2 * S := by
    have := (mul_eq_zero.mp h').resolve_left h2ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
  set φ := PowerSeries.map (Int.castRingHom (ZMod 2))
  have hm := congrArg φ h''
  rw [map_mul, map_mul, map_add, show (2 : ℤ⟦X⟧) = ((2 : ℕ) : ℤ⟦X⟧) by norm_num, map_natCast,
    As_castq, zero_mul] at hm
  have he1 : coeff 1 e = 0 := by simp [e, hf, hG]
  have hφe : φ e = 0 := by
    rcases mul_eq_zero.mp hm with h0 | h0
    · exact h0
    · exfalso
      have := congrArg (coeff 1) h0
      simp only [φ, coeff_map, map_add, hG, he1, eq_intCast, Int.cast_one, Int.cast_zero,
        add_zero, map_zero] at this
      exact one_ne_zero this
  have hem : (2 : ℤ) ∣ coeff n e := by
    have := congrArg (coeff n) hφe
    simp only [φ, coeff_map, eq_intCast, map_zero] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
  have : coeff n f - coeff n G = 2 * coeff n e := by
    rw [← map_sub, he, show (2 : ℤ⟦X⟧) = C (2 : ℤ) by rfl, coeff_C_mul]
  rw [this, show (4 : ℤ) = 2 * 2 by norm_num]
  exact mul_dvd_mul_left 2 hem

theorem As_coeffG_nil (p : ℕ) (l : List (ℕ × ℤ)) (hl : ∀ x ∈ l, ¬ x.1 ∣ p) :
    coeff p ((l.map fun x => (x.2 : ℤ⟦X⟧) * sigk 1 x.1).sum) = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
      add_zero, ← map_intCast (C (R := ℤ)), coeff_C_mul, sigk, coeff_mk,
      if_neg (fun h => hl a (List.mem_cons_self) h.2), mul_zero]

theorem As_coeffG (p : ℕ) (hp : p.Prime) (l : List (ℕ × ℤ)) (hl : ∀ x ∈ l, ¬ x.1 ∣ p) :
    coeff p (((1, 1) :: l).map fun x => (x.2 : ℤ⟦X⟧) * sigk 1 x.1).sum = p + 1 := by
  rw [List.map_cons, List.sum_cons, map_add, As_coeffG_nil p l hl, add_zero, Int.cast_one, one_mul,
    sigk, coeff_mk, if_pos ⟨hp.ne_zero, one_dvd _⟩, Nat.div_one]
  have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp only [pow_one] at this
  rw [this, Finset.sum_range_succ, Finset.sum_range_one]
  push_cast; ring

theorem As_H (U V F F2 DU DV K : ℤ⟦X⟧) (u b2 b4 b6 : ℤ) (hF : F ^ 2 = F2)
    (hDU : DU = 12 * (X * derivative ℤ U) - K * U) (hDV : DV = 12 * (X * derivative ℤ V) - K * V)
    (h0 : (DU * V - U * DV) ^ 2 - 144 * (u : ℤ⟦X⟧) ^ 2 * F2 *
      (4 * U ^ 3 * V + (b2 : ℤ⟦X⟧) * U ^ 2 * V ^ 2 + 2 * (b4 : ℤ⟦X⟧) * U * V ^ 3 + (b6 : ℤ⟦X⟧) * V ^ 4) = 0) :
    (X * derivative ℤ U * V - U * (X * derivative ℤ V)) ^ 2 = (u : ℤ⟦X⟧) ^ 2 * F ^ 2 *
      (4 * U ^ 3 * V + (b2 : ℤ⟦X⟧) * U ^ 2 * V ^ 2 + 2 * (b4 : ℤ⟦X⟧) * U * V ^ 3 + (b6 : ℤ⟦X⟧) * V ^ 4) := by
  have h144 : (144 : ℤ⟦X⟧) * ((X * derivative ℤ U * V - U * (X * derivative ℤ V)) ^ 2 - (u : ℤ⟦X⟧) ^ 2 * F ^ 2 *
      (4 * U ^ 3 * V + (b2 : ℤ⟦X⟧) * U ^ 2 * V ^ 2 + 2 * (b4 : ℤ⟦X⟧) * U * V ^ 3 + (b6 : ℤ⟦X⟧) * V ^ 4)) = 0 := by
    rw [hF, ← h0, hDU, hDV]; ring
  have hne : (144 : ℤ⟦X⟧) ≠ 0 := by
    intro h; have := congrArg (coeff 0) h
    rw [show (144 : ℤ⟦X⟧) = C (144 : ℤ) by rfl, coeff_zero_C] at this; simp at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h144).resolve_left hne)

theorem As_ndvd (p : ℕ) (hp : p.Prime) (h7 : 7 < p) (d : ℕ) (hd : 1 < d) (hd' : d ≤ 7 ∨ ¬ d.Prime) :
    ¬ d ∣ p := by
  intro h
  rcases hp.eq_one_or_self_of_dvd d h with h1 | h1
  · omega
  · subst h1; rcases hd' with h | h
    · omega
    · exact h hp

theorem As_small (p : ℕ) [hp : Fact p.Prime] (h7 : ¬ 7 < p) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have := hp.out
  interval_cases p <;> first | omega | (norm_num at this)

end

theorem As_ne_list (p : ℕ) [hp : Fact p.Prime] (l : List ℕ) (hl : ∀ q ∈ l, 0 < q ∧ q < p) (z : ℤ)
    (hz : z = (l.prod : ℤ) ∨ z = -(l.prod : ℤ)) : ((z : ℤ) : ZMod p) ≠ 0 := by
  have h : ((l.prod : ℕ) : ZMod p) ≠ 0 := by
    clear hz
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons, Nat.cast_mul]
      refine mul_ne_zero ?_ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := hl a List.mem_cons_self
      have := Nat.le_of_dvd this.1 hd
      omega
  rcases hz with rfl | rfl
  · rw [Int.cast_natCast]; exact h
  · rw [Int.cast_neg, Int.cast_natCast]; exact neg_ne_zero.mpr h

theorem As_small13 (p : ℕ) [hp : Fact p.Prime] (h : ¬ 13 < p) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  have := hp.out
  interval_cases p <;> first | omega | (norm_num at this)

end EtaCurves
