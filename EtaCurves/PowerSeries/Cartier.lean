import EtaCurves.PointCount

/-!
# Cartier operator

The derivation `θ = q d/dq` and the Cartier operator on Laurent series over `𝔽_p`. On a modular
parametrisation of `E`, they show that `a_p` is congruent to the Hasse invariant modulo `p`.
-/

namespace EtaCurves

/-- The derivation `θ = q d/dq` on Laurent series. -/
noncomputable def theta {R : Type*} [CommRing R] (f : LaurentSeries R) : LaurentSeries R where
  coeff n := (n : R) * f.coeff n
  isPWO_support' := f.isPWO_support.mono (fun n hn => by
    simp only [Function.mem_support] at hn ⊢
    exact right_ne_zero_of_mul hn)

section
variable {R : Type*} [CommRing R]

@[simp] theorem theta_coeff (f : LaurentSeries R) (n : ℤ) :
    (theta f).coeff n = (n : R) * f.coeff n := rfl

theorem C_theta_support (f : LaurentSeries R) : (theta f).support ⊆ f.support := by
  intro n hn
  exact right_ne_zero_of_mul hn

theorem theta_add (f g : LaurentSeries R) : theta (f + g) = theta f + theta g := by
  ext n; simp [mul_add]

theorem theta_zero : theta (0 : LaurentSeries R) = 0 := by
  ext n; simp

theorem theta_sub (f g : LaurentSeries R) : theta (f - g) = theta f - theta g := by
  ext n; simp [mul_sub]

theorem theta_smul (a : R) (f : LaurentSeries R) : theta (a • f) = a • theta f := by
  ext n; simp [HahnSeries.coeff_smul]; ring

theorem theta_C_mul (a : R) (f : LaurentSeries R) :
    theta (HahnSeries.C a * f) = HahnSeries.C a * theta f := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, theta_smul]

theorem theta_single (i : ℤ) (c : R) :
    theta (HahnSeries.single i c) = HahnSeries.single i ((i : R) * c) := by
  ext n; simp only [theta_coeff, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; rfl
  · simp

theorem theta_C (a : R) : theta (HahnSeries.C a : LaurentSeries R) = 0 := by
  rw [HahnSeries.C_apply, theta_single]; simp

theorem theta_one : theta (1 : LaurentSeries R) = 0 := by
  rw [← map_one (HahnSeries.C (Γ := ℤ) (R := R)), theta_C]

theorem theta_mul (f g : LaurentSeries R) : theta (f * g) = theta f * g + f * theta g := by
  ext n
  rw [HahnSeries.coeff_add, theta_coeff, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_left' f.isPWO_support (C_theta_support f),
    HahnSeries.coeff_mul_right' g.isPWO_support (C_theta_support g), ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ij hij => ?_)
  rw [Finset.mem_antidiagonal] at hij
  obtain ⟨_, _, h⟩ := hij
  simp only [theta_coeff]
  rw [← h]; push_cast; ring

theorem theta_pow (f : LaurentSeries R) (n : ℕ) :
    theta (f ^ n) = (n : LaurentSeries R) * f ^ (n - 1) * theta f := by
  induction n with
  | zero => simp [theta_one]
  | succ k ih =>
    rw [pow_succ, theta_mul, ih]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

theorem theta_natCast_mul (k : ℕ) (f : LaurentSeries R) :
    theta ((k : LaurentSeries R) * f) = (k : LaurentSeries R) * theta f := by
  rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := R)), theta_C_mul]

theorem theta_ofPowerSeries (f : PowerSeries R) :
    theta (HahnSeries.ofPowerSeries ℤ R f) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.X * PowerSeries.derivative R f) := by
  ext n
  rw [theta_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with h
  · simp
  · rcases n with k | k
    · simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
      rcases k with _ | k
      · simp
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
    · exact absurd (Int.negSucc_lt_zero k) h

end

section
variable {K : Type*} [Field K]

theorem theta_inv (f : LaurentSeries K) : theta f⁻¹ = - theta f * (f⁻¹) ^ 2 := by
  by_cases hf : f = 0
  · subst hf; simp [theta_zero]
  have h := theta_mul f f⁻¹
  rw [mul_inv_cancel₀ hf, theta_one] at h
  have h2 : theta f⁻¹ = f⁻¹ * (f * theta f⁻¹) := by field_simp
  rw [h2, show f * theta f⁻¹ = - (theta f * f⁻¹) by linear_combination -h]
  ring

theorem theta_div (f g : LaurentSeries K) :
    theta (f / g) = (theta f * g - f * theta g) / g ^ 2 := by
  by_cases hg : g = 0
  · subst hg; simp [theta_zero]
  rw [div_eq_mul_inv, theta_mul, theta_inv]
  field_simp
  ring

end

section
variable {R : Type*} [CommRing R]

theorem C_exists_VB (f : LaurentSeries R) : ∃ L : ℤ, L ≤ 0 ∧ ∀ i < L, f.coeff i = 0 :=
  ⟨min f.order 0, min_le_right _ _, fun _ hi =>
    HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hi (min_le_left _ _))⟩

theorem C_VB_mul {f g : LaurentSeries R} {a b : ℤ} (hf : ∀ i < a, f.coeff i = 0)
    (hg : ∀ j < b, g.coeff j = 0) : ∀ n < a + b, (f * g).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero (fun ij hij => ?_)
  rw [Finset.mem_antidiagonal] at hij
  obtain ⟨h1, h2, h3⟩ := hij
  by_cases ha : ij.1 < a
  · exact absurd (hf _ ha) h1
  · exact absurd (hg ij.2 (by omega)) h2

theorem C_VB_pow {f : LaurentSeries R} {a : ℤ} (hf : ∀ i < a, f.coeff i = 0) (k : ℕ) :
    ∀ n < (k : ℤ) * a, (f ^ k).coeff n = 0 := by
  induction k with
  | zero =>
    intro n hn
    simp only [pow_zero, HahnSeries.coeff_one]
    simp at hn; rw [if_neg (by omega)]
  | succ k ih =>
    intro n hn
    rw [pow_succ]
    exact C_VB_mul ih hf n (by push_cast at hn; linarith)

theorem C_VB_theta {f : LaurentSeries R} {a : ℤ} (hf : ∀ i < a, f.coeff i = 0) :
    ∀ n < a, (theta f).coeff n = 0 := by
  intro n hn; simp [hf n hn]

end

theorem C_cartier_pwo {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0) (f : LaurentSeries R) :
    (Function.support fun n : ℤ => f.coeff (n * p)).IsPWO := by
  obtain ⟨L, hL0, hL⟩ := C_exists_VB f
  refine Set.IsWF.isPWO (BddBelow.isWF ⟨L, fun n hn => ?_⟩)
  by_contra hlt
  rw [not_le] at hlt
  apply hn
  apply hL
  have : (1 : ℤ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  nlinarith

/-- The Cartier operator: `(C f)ₙ = f_{np}`. -/
noncomputable def cartier (p : ℕ) {R : Type*} [CommRing R] (f : LaurentSeries R) :
    LaurentSeries R :=
  if hp : p = 0 then 0 else
    { coeff := fun n => f.coeff (n * p)
      isPWO_support' := C_cartier_pwo p hp f }

section
variable {R : Type*} [CommRing R]

theorem cartier_coeff_of_ne_zero {p : ℕ} (hp : p ≠ 0) (f : LaurentSeries R) (n : ℤ) :
    (cartier p f).coeff n = f.coeff (n * p) := by
  simp [cartier, hp]

theorem cartier_coeff (p : ℕ) [Fact p.Prime] (f : LaurentSeries R) (n : ℤ) :
    (cartier p f).coeff n = f.coeff (n * p) :=
  cartier_coeff_of_ne_zero (Fact.out : p.Prime).ne_zero f n

theorem cartier_add (p : ℕ) (f g : LaurentSeries R) :
    cartier p (f + g) = cartier p f + cartier p g := by
  by_cases hp : p = 0
  · simp [cartier, hp]
  ext n; simp [cartier_coeff_of_ne_zero hp]

theorem cartier_smul (p : ℕ) (a : R) (f : LaurentSeries R) :
    cartier p (a • f) = a • cartier p f := by
  by_cases hp : p = 0
  · simp [cartier, hp]
  ext n; simp [cartier_coeff_of_ne_zero hp, HahnSeries.coeff_smul]

theorem cartier_C_mul (p : ℕ) (a : R) (f : LaurentSeries R) :
    cartier p (HahnSeries.C a * f) = HahnSeries.C a * cartier p f := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, cartier_smul]

/-- `cartier` as an `R`-linear map. -/
noncomputable def C_cartierLin (p : ℕ) : LaurentSeries R →ₗ[R] LaurentSeries R where
  toFun := cartier p
  map_add' := cartier_add p
  map_smul' := cartier_smul p

theorem cartier_sum (p : ℕ) {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries R) :
    cartier p (∑ i ∈ s, f i) = ∑ i ∈ s, cartier p (f i) :=
  map_sum (C_cartierLin (R := R) p) f s

theorem cartier_single_mul (p : ℕ) (hp : p ≠ 0) (i : ℤ) (c : R) :
    cartier p (HahnSeries.single (i * p) c) = HahnSeries.single i c := by
  ext n
  rw [cartier_coeff_of_ne_zero hp, HahnSeries.coeff_single, HahnSeries.coeff_single]
  have : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  by_cases h : n = i
  · simp [h]
  · rw [if_neg h, if_neg]
    intro h'
    exact h (mul_right_cancel₀ this.ne' h')

theorem C_VB_cartier {p : ℕ} (hp : p ≠ 0) {f : LaurentSeries R} {a : ℤ}
    (hf : ∀ i < a * p, f.coeff i = 0) : ∀ n < a, (cartier p f).coeff n = 0 := by
  intro n hn
  rw [cartier_coeff_of_ne_zero hp]
  apply hf
  have : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  nlinarith

/-- An additive, local operator that sends every monomial to zero is zero. -/
theorem C_principle (D : LaurentSeries R → LaurentSeries R)
    (hadd : ∀ a b, D (a + b) = D a + D b)
    (hmon : ∀ (i : ℤ) (c : R), D (HahnSeries.single i c) = 0)
    (hloc : ∀ n : ℤ, ∃ M : ℤ, ∀ T : LaurentSeries R, (∀ i ≤ M, T.coeff i = 0) →
      (D T).coeff n = 0) :
    ∀ x, D x = 0 := by
  intro x
  have h0 : D 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  ext n
  obtain ⟨M, hM⟩ := hloc n
  obtain ⟨L, -, hL⟩ := C_exists_VB x
  set P : LaurentSeries R := ∑ i ∈ Finset.Ico L (M + 1), HahnSeries.single i (x.coeff i) with hP
  have hDP : D P = 0 := by
    rw [hP]
    refine Finset.sum_induction _ (fun y => D y = 0) (fun a b ha hb => ?_) h0
      (fun i _ => hmon i _)
    rw [hadd, ha, hb, add_zero]
  have hx : x = P + (x - P) := by ring
  rw [hx, hadd, hDP, zero_add, HahnSeries.coeff_zero]
  apply hM
  intro i hi
  rw [HahnSeries.coeff_sub, hP, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  by_cases hiL : i < L
  · rw [hL i hiL, Finset.sum_eq_zero, sub_zero]
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [if_neg (by omega)]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun j _ hj => by simp [Ne.symm hj])]
    simp

/-- `theta` as an additive map. -/
noncomputable def C_thetaHom : LaurentSeries R →+ LaurentSeries R where
  toFun := theta
  map_zero' := theta_zero
  map_add' := theta_add

theorem theta_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries R) :
    theta (∑ i ∈ s, f i) = ∑ i ∈ s, theta (f i) :=
  map_sum (C_thetaHom (R := R)) f s

theorem C_binom_aux (m : ℕ) (c : ℕ → ℕ) (hc1 : ∀ i < m, c i * (i + 1) = m.choose i)
    (hc2 : ∀ i < m, c i * (m - i) = m.choose (i + 1)) (a b : LaurentSeries R) :
    (a + b) ^ m * theta (a + b) = a ^ m * theta a + b ^ m * theta b +
      theta (∑ i ∈ Finset.range m, (c i : LaurentSeries R) * (a ^ (i + 1) * b ^ (m - i))) := by
  have e1 : ∑ i ∈ Finset.range m, a ^ i * b ^ (m - i) * (m.choose i : LaurentSeries R) =
      (a + b) ^ m - a ^ m := by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self]; simp
  have e2 : ∑ i ∈ Finset.range m, a ^ (i + 1) * b ^ (m - (i + 1)) *
      (m.choose (i + 1) : LaurentSeries R) = (a + b) ^ m - b ^ m := by
    rw [add_pow, Finset.sum_range_succ']; simp
  have key : ∀ i ∈ Finset.range m, theta ((c i : LaurentSeries R) * (a ^ (i + 1) * b ^ (m - i))) =
      a ^ i * b ^ (m - i) * (m.choose i : LaurentSeries R) * theta a +
      a ^ (i + 1) * b ^ (m - (i + 1)) * (m.choose (i + 1) : LaurentSeries R) * theta b := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : ((c i : LaurentSeries R) * ((i + 1 : ℕ) : LaurentSeries R)) = (m.choose i : ℕ) := by
      rw [← Nat.cast_mul, hc1 i hi]
    have h2 : ((c i : LaurentSeries R) * ((m - i : ℕ) : LaurentSeries R)) =
        (m.choose (i + 1) : ℕ) := by
      rw [← Nat.cast_mul, hc2 i hi]
    rw [theta_natCast_mul, theta_mul, theta_pow, theta_pow, Nat.add_sub_cancel, ← h1, ← h2,
      show m - i - 1 = m - (i + 1) by omega]
    ring
  rw [theta_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, e1, e2, theta_add]
  ring

theorem C_binom (p : ℕ) (hp : p.Prime) (a b : LaurentSeries R) :
    (a + b) ^ (p - 1) * theta (a + b) = a ^ (p - 1) * theta a + b ^ (p - 1) * theta b +
      theta (∑ i ∈ Finset.range (p - 1),
        ((p.choose (i + 1) / p : ℕ) : LaurentSeries R) * (a ^ (i + 1) * b ^ (p - 1 - i))) := by
  apply C_binom_aux
  · intro i hi
    have hd := Nat.div_mul_cancel (hp.dvd_choose_self (k := i + 1) (by omega) (by omega))
    have h3 := Nat.add_one_mul_choose_eq (p - 1) i
    rw [Nat.sub_add_cancel hp.one_lt.le] at h3
    generalize p.choose (i + 1) / p = q at hd ⊢
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [h3, ← hd]; ring
  · intro i hi
    have hd := Nat.div_mul_cancel (hp.dvd_choose_self (k := i + 1) (by omega) (by omega))
    have h3 := Nat.add_one_mul_choose_eq (p - 1) i
    rw [Nat.sub_add_cancel hp.one_lt.le] at h3
    have h4 := Nat.choose_succ_right_eq (p - 1) i
    generalize p.choose (i + 1) / p = q at hd ⊢
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i)
    calc (i + 1) * (p * (q * (p - 1 - i)))
        = (p - 1 - i) * ((q * p) * (i + 1)) := by ring
      _ = (p - 1 - i) * (p * (p - 1).choose i) := by rw [hd, h3]
      _ = p * ((p - 1).choose i * (p - 1 - i)) := by ring
      _ = (i + 1) * (p * (p - 1).choose (i + 1)) := by rw [← h4]; ring

end

section
variable (p : ℕ) [hpF : Fact p.Prime]

theorem C_charP : CharP (LaurentSeries (ZMod p)) p :=
  charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := ZMod p)) p

theorem C_frob_add (a b : LaurentSeries (ZMod p)) : (a + b) ^ p = a ^ p + b ^ p := by
  have := C_charP p
  exact add_pow_char a b p

theorem C_single_pow_p (i : ℤ) (c : ZMod p) :
    (HahnSeries.single i c : LaurentSeries (ZMod p)) ^ p = HahnSeries.single (i * p) c := by
  rw [HahnSeries.single_pow, ZMod.pow_card, nsmul_eq_mul, mul_comm]

theorem C_p_ne_zero : p ≠ 0 := hpF.out.ne_zero

theorem cartier_theta (f : LaurentSeries (ZMod p)) : cartier p (theta f) = 0 := by
  ext n
  rw [cartier_coeff, theta_coeff, HahnSeries.coeff_zero]
  push_cast
  rw [ZMod.natCast_self, mul_zero, zero_mul]

theorem cartier_mul_pow (f g : LaurentSeries (ZMod p)) :
    cartier p (f * g ^ p) = cartier p f * g := by
  have hp0 := C_p_ne_zero p
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hpF.out.one_lt.le
  have key : ∀ x : LaurentSeries (ZMod p),
      (fun y => cartier p (f * y ^ p) - cartier p f * y) x = 0 := by
    apply C_principle
    · intro a b
      simp only [C_frob_add, mul_add, cartier_add]; ring
    · intro i c
      rw [C_single_pow_p, sub_eq_zero]
      ext n
      rw [cartier_coeff_of_ne_zero hp0, HahnSeries.coeff_mul_single, HahnSeries.coeff_mul_single,
        cartier_coeff_of_ne_zero hp0, sub_mul]
    · intro n
      obtain ⟨L, hL0, hL⟩ := C_exists_VB f
      obtain ⟨L', hL0', hL'⟩ := C_exists_VB (cartier p f)
      refine ⟨n - L - L', fun T hT => ?_⟩
      have hTv : ∀ j < n - L - L' + 1, T.coeff j = 0 := fun j hj => hT j (by omega)
      simp only [HahnSeries.coeff_sub]
      rw [C_VB_mul hL' hTv n (by omega), sub_zero]
      refine C_VB_cartier hp0 (a := n + 1) ?_ n (by omega)
      intro i hi
      refine C_VB_mul hL (C_VB_pow hTv p) i ?_
      nlinarith
  have := key g
  simp only at this
  exact sub_eq_zero.mp this

theorem C_D_single (i : ℤ) (c : ZMod p) :
    cartier p ((HahnSeries.single i c : LaurentSeries (ZMod p)) ^ (p - 1) *
      theta (HahnSeries.single i c)) = theta (HahnSeries.single i c) := by
  have hp0 := C_p_ne_zero p
  rw [theta_single, HahnSeries.single_pow, HahnSeries.single_mul_single, nsmul_eq_mul]
  have e1 : ((p - 1 : ℕ) : ℤ) * i + i = i * p := by
    have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub hpF.out.one_lt.le]; simp
    rw [this]; ring
  have e2 : c ^ (p - 1) * ((i : ZMod p) * c) = (i : ZMod p) * c := by
    calc c ^ (p - 1) * ((i : ZMod p) * c) = (i : ZMod p) * (c ^ (p - 1) * c) := by ring
      _ = (i : ZMod p) * c := by rw [← pow_succ, Nat.sub_add_cancel hpF.out.one_lt.le,
            ZMod.pow_card]
  rw [e1, e2, cartier_single_mul p hp0]

theorem cartier_pow_theta (x : LaurentSeries (ZMod p)) :
    cartier p (x ^ (p - 1) * theta x) = theta x := by
  have hp0 := C_p_ne_zero p
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hpF.out.one_lt.le
  have key : ∀ x : LaurentSeries (ZMod p),
      (fun y => cartier p (y ^ (p - 1) * theta y) - theta y) x = 0 := by
    apply C_principle
    · intro a b
      rw [C_binom p hpF.out, cartier_add, cartier_add, cartier_theta, theta_add]; ring
    · intro i c
      rw [C_D_single, sub_self]
    · intro n
      refine ⟨n, fun T hT => ?_⟩
      have hTv : ∀ j < n + 1, T.coeff j = 0 := fun j hj => hT j (by omega)
      simp only [HahnSeries.coeff_sub]
      rw [C_VB_theta hTv n (by omega), sub_zero]
      refine C_VB_cartier hp0 (a := n + 1) ?_ n (by omega)
      intro i hi
      refine C_VB_mul (C_VB_pow hTv (p - 1)) (C_VB_theta hTv) i ?_
      have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
        rw [Nat.cast_sub hpF.out.one_lt.le]; simp
      rw [this]; nlinarith
  have := key x
  simp only at this
  exact sub_eq_zero.mp this

end

theorem C_not_dvd (p m k : ℕ) (hpm : p = 2 * m + 1) (hk : k ≤ 3 * m) (hk' : k ≠ p - 1) :
    ¬ p ∣ k + 1 := by
  rintro ⟨d, hd⟩
  rcases d with _ | _ | d
  · omega
  · omega
  · nlinarith

theorem C_cartier_term (p : ℕ) [hpF : Fact p.Prime] (x : LaurentSeries (ZMod p)) (k : ℕ)
    (hk : ¬ p ∣ k + 1) : cartier p (x ^ k * theta x) = 0 := by
  have hu : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have e : x ^ k * theta x =
      HahnSeries.C (((k + 1 : ℕ) : ZMod p)⁻¹) * theta (x ^ (k + 1)) := by
    rw [theta_pow, Nat.add_sub_cancel, ← map_natCast (HahnSeries.C (Γ := ℤ) (R := ZMod p)),
      ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
  rw [e, cartier_C_mul, cartier_theta, mul_zero]

theorem C_algebraMap_eq (p : ℕ) (r : ZMod p) :
    algebraMap (ZMod p) (LaurentSeries (ZMod p)) r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C]
  rfl

theorem C_aeval_eq (p : ℕ) (x : LaurentSeries (ZMod p)) (h : Polynomial (ZMod p)) :
    Polynomial.aeval x h =
      ∑ k ∈ Finset.range (h.natDegree + 1), HahnSeries.C (h.coeff k) * x ^ k := by
  rw [Polynomial.aeval_eq_sum_range]
  simp only [Algebra.smul_def, C_algebraMap_eq]

section
open PowerSeries

/-- The reduction map `ℤ⟦X⟧ → LaurentSeries (ZMod p)`. -/
noncomputable def E1_ι (p : ℕ) : ℤ⟦X⟧ →+* LaurentSeries (ZMod p) :=
  (HahnSeries.ofPowerSeries ℤ (ZMod p)).comp (PowerSeries.map (Int.castRingHom (ZMod p)))

theorem E1_ι_coeff (p : ℕ) (s : ℤ⟦X⟧) (n : ℕ) :
    (E1_ι p s).coeff (n : ℤ) = ((coeff n s : ℤ) : ZMod p) := by
  simp [E1_ι, HahnSeries.ofPowerSeries_apply_coeff]

theorem E1_derivative_map (p : ℕ) (s : ℤ⟦X⟧) :
    derivative (ZMod p) (PowerSeries.map (Int.castRingHom (ZMod p)) s) =
      PowerSeries.map (Int.castRingHom (ZMod p)) (derivative ℤ s) := by
  ext n
  simp [coeff_derivative]

theorem E1_ι_theta (p : ℕ) (s : ℤ⟦X⟧) :
    theta (E1_ι p s) = E1_ι p (X * derivative ℤ s) := by
  simp only [E1_ι, RingHom.comp_apply]
  rw [theta_ofPowerSeries, E1_derivative_map, ← PowerSeries.map_X (Int.castRingHom (ZMod p)), ← map_mul]

theorem E1_ι_ne_zero (p : ℕ) (s : ℤ⟦X⟧) (n : ℕ) (h : ((coeff n s : ℤ) : ZMod p) ≠ 0) :
    E1_ι p s ≠ 0 := by
  intro h0
  apply h
  rw [← E1_ι_coeff, h0]
  rfl

end

theorem cartier_gen (p : ℕ) [hpF : Fact p.Prime] (hp : p ≠ 2) (c : Polynomial (ZMod p))
    (hc3 : c.natDegree ≤ 3) (x w F : LaurentSeries (ZMod p))
    (a : ZMod p) (ha : a ≠ 0) (hw : w ≠ 0)
    (hcurve : w ^ 2 = Polynomial.aeval x c)
    (hdiff : theta x = HahnSeries.C a * F * w) :
    F.coeff p = (c ^ ((p - 1) / 2)).coeff (p - 1) * F.coeff 1 := by
  set m := (p - 1) / 2 with hm
  have hodd : p % 2 = 1 := (hpF.out.eq_two_or_odd).resolve_left hp
  have hpm : p - 1 = 2 * m := by omega
  have hp1 : 1 ≤ p := hpF.out.one_lt.le
  set h := c ^ m with hh
  have hN : h.natDegree ≤ 3 * m := by
    rw [hh]
    calc (c ^ m).natDegree ≤ m * c.natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * 3 := Nat.mul_le_mul_left m hc3
      _ = 3 * m := by ring
  have hwp : w ^ (p - 1) = Polynomial.aeval x h := by
    rw [hpm, pow_mul, hcurve, hh, map_pow]
  have E : HahnSeries.C a * F * w ^ p =
      ∑ k ∈ Finset.range (h.natDegree + 1), HahnSeries.C (h.coeff k) * (x ^ k * theta x) := by
    have : w ^ p = w * w ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp1]
    rw [this, ← mul_assoc, ← hdiff, hwp, C_aeval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have E2 := congrArg (cartier p) E
  rw [cartier_mul_pow, cartier_C_mul, cartier_sum] at E2
  have hterm : ∀ k ∈ Finset.range (h.natDegree + 1),
      cartier p (HahnSeries.C (h.coeff k) * (x ^ k * theta x)) =
        if k = p - 1 then HahnSeries.C (h.coeff (p - 1)) * theta x else 0 := by
    intro k hk
    rw [cartier_C_mul]
    by_cases hkp : k = p - 1
    · rw [if_pos hkp, hkp, cartier_pow_theta]
    · rw [if_neg hkp, C_cartier_term p x k
        (C_not_dvd p m k (by omega) (by rw [Finset.mem_range] at hk; omega) hkp), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at E2
  have E3 : HahnSeries.C a * cartier p F * w = HahnSeries.C (h.coeff (p - 1)) * theta x := by
    rw [E2]
    split_ifs with hmem
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hmem; omega),
        map_zero, zero_mul]
  rw [hdiff] at E3
  have E4 : (HahnSeries.C a * w) * (cartier p F - HahnSeries.C (h.coeff (p - 1)) * F) = 0 := by
    linear_combination E3
  have hCa : (HahnSeries.C a : LaurentSeries (ZMod p)) ≠ 0 := by
    intro h0
    exact ha (HahnSeries.C_injective (h0.trans (map_zero _).symm))
  have E5 := sub_eq_zero.mp ((mul_eq_zero.mp E4).resolve_left (mul_ne_zero hCa hw))
  have E6 := congrArg (fun y => y.coeff 1) E5
  simp only [cartier_coeff, one_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul] at E6
  exact E6

section
open PowerSeries

/-- If `x = U / V` satisfies `(θx)² = u² F² (4x³ + b₂x² + 2b₄x + b₆)`, then `a_p(F)` is the Hasse
invariant modulo `p`. -/
theorem cart_app (p : ℕ) [hpF : Fact p.Prime] (hp : p ≠ 2) (U V F : ℤ⟦X⟧) (u b2 b4 b6 : ℤ)
    (H : (X * derivative ℤ U * V - U * (X * derivative ℤ V)) ^ 2 = (u : ℤ⟦X⟧) ^ 2 * F ^ 2 *
      (4 * U ^ 3 * V + (b2 : ℤ⟦X⟧) * U ^ 2 * V ^ 2 + 2 * (b4 : ℤ⟦X⟧) * U * V ^ 3 + (b6 : ℤ⟦X⟧) * V ^ 4))
    (hu : (u : ZMod p) ≠ 0) (hV : E1_ι p V ≠ 0)
    (hW : E1_ι p (X * derivative ℤ U * V - U * (X * derivative ℤ V)) ≠ 0)
    (hF1 : coeff 1 F = 1) :
    ((coeff p F : ℤ) : ZMod p) = hasseC b2 b4 b6 p := by
  have hf : E1_ι p F ≠ 0 := E1_ι_ne_zero p F 1 (by rw [hF1]; simp)
  have hCu : (HahnSeries.C (u : ZMod p) : LaurentSeries (ZMod p)) ≠ 0 := by
    intro h; apply hu; exact HahnSeries.C_injective (h.trans (map_zero _).symm)
  have hCu' : (HahnSeries.C (u : ZMod p) : LaurentSeries (ZMod p)) = (u : LaurentSeries (ZMod p)) :=
    map_intCast _ _
  set ι := E1_ι p
  set W := X * derivative ℤ U * V - U * (X * derivative ℤ V) with hWdef
  set x := ι U / ι V
  set w := ι W / (HahnSeries.C (u : ZMod p) * ι F * ι V ^ 2)
  have hthW : ι W = theta (ι U) * ι V - ι U * theta (ι V) := by
    rw [E1_ι_theta, E1_ι_theta, hWdef]; simp only [map_sub, map_mul]; rfl
  have hdiff : theta x = HahnSeries.C (u : ZMod p) * ι F * w := by
    simp only [x, w]
    rw [theta_div, ← hthW]
    field_simp
  have hw : w ≠ 0 := div_ne_zero hW (mul_ne_zero (mul_ne_zero hCu hf) (pow_ne_zero _ hV))
  have hH := congrArg ι H
  simp only [map_pow, map_mul, map_add, map_intCast, map_ofNat] at hH
  have hcurve : w ^ 2 = Polynomial.aeval x (4 * Polynomial.X ^ 3 + Polynomial.C (b2 : ZMod p) * Polynomial.X ^ 2 +
      Polynomial.C (2 * b4 : ZMod p) * Polynomial.X + Polynomial.C (b6 : ZMod p)) := by
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat]
    have e2 : ∀ z : ℤ, algebraMap (ZMod p) (LaurentSeries (ZMod p)) (z : ZMod p) = (z : LaurentSeries (ZMod p)) :=
      fun z => map_intCast _ z
    push_cast [e2]
    have hu' : (u : LaurentSeries (ZMod p)) ≠ 0 := hCu' ▸ hCu
    simp only [w, x]
    rw [hCu']
    field_simp
    linear_combination hH
  have hc3 : (4 * Polynomial.X ^ 3 + Polynomial.C (b2 : ZMod p) * Polynomial.X ^ 2 +
      Polynomial.C (2 * b4 : ZMod p) * Polynomial.X + Polynomial.C (b6 : ZMod p)).natDegree ≤ 3 := by
    compute_degree
  have main := cartier_gen p hp _ hc3 x w (ι F) (u : ZMod p) hu hw hcurve hdiff
  have e1 : (ι F).coeff 1 = 1 := by
    have := E1_ι_coeff p F 1
    rw [hF1] at this
    simpa using this
  rw [e1, mul_one] at main
  have e2 := E1_ι_coeff p F p
  rw [← e2, main, hasseC]

end

end EtaCurves
