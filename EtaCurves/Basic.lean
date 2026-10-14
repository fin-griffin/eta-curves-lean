import EtaCurves.Statement

/-!
# Basic q-series

Eta products, the Eisenstein series `E₂` and `E₄`, and the predicate `IsQN` for `q`-expansions of
modular forms on `Γ₀(N)`.
-/

open PowerSeries

namespace EtaCurves

/-- The Euler product `∏ (1 - X^n)`, which is Mathlib's `pentagonalSeries`. -/
noncomputable abbrev Eu (R : Type*) [CommRing R] : R⟦X⟧ := pentagonalSeries R

/-- The Eisenstein series `E₄ = 1 + 240 ∑ σ₃(n) qⁿ`. -/
noncomputable def E4z : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

/-- The Eisenstein series `E₂ = 1 - 24 ∑ σ₁(n) qⁿ`. -/
noncomputable def E2z : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℤ)

/-- The derivation `θ = X d/dX`. -/
noncomputable def T_th (f : ℤ⟦X⟧) : ℤ⟦X⟧ := X * derivative ℤ f

theorem T_coeff_th (f : ℤ⟦X⟧) (n : ℕ) : coeff n (T_th f) = (n : ℤ) * coeff n f := by
  unfold T_th
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

section
open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

/-- `∏ (1 - X^{dn})`, with `ef 0 = 1`. -/
noncomputable def ef (d : ℕ) : ℤ⟦X⟧ :=
  if h : d = 0 then 1 else expand d h (pentagonalSeries ℤ)

theorem ef_of_ne {d : ℕ} (h : d ≠ 0) : ef d = expand d h (pentagonalSeries ℤ) := dif_neg h

/-- The eta product `∏ η(dτ)^r` as a `q`-series. -/
noncomputable def etaP (l : List (ℕ × ℕ)) : ℤ⟦X⟧ :=
  X ^ ((l.map fun p => p.1 * p.2).sum / 24) * (l.map fun p => ef p.1 ^ p.2).prod

/-- `Γ₀(N)` as a subgroup of `GL(2, ℝ)`. -/
abbrev Gam (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  ((CongruenceSubgroup.Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

/-- `s` is the `q`-expansion of a weight-`k` modular form on `Γ₀(N)`. -/
def IsQN (N : ℕ) (k : ℤ) (s : ℤ⟦X⟧) : Prop :=
  ∃ f : ModularForm (Gam N) k, qExpansion 1 f = PowerSeries.map (Int.castRingHom ℂ) s

theorem one_mem_Gam (N : ℕ) : (1 : ℝ) ∈ (Gam N).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]; exact AddSubgroup.mem_zmultiples 1

end

section
open UpperHalfPlane Complex
open scoped MatrixGroups Manifold
variable {N : ℕ}

theorem IsQN.cast {a b : ℤ} {s : ℤ⟦X⟧} (h : IsQN N a s) (hab : a = b) : IsQN N b s := hab ▸ h

theorem IsQN.congr {k : ℤ} {s t : ℤ⟦X⟧} (h : IsQN N k s) (hst : s = t) : IsQN N k t := hst ▸ h

theorem IsQN.zero (k : ℤ) : IsQN N k 0 := ⟨0, by simp [qExpansion_zero]⟩

theorem IsQN.add {k : ℤ} {s t : ℤ⟦X⟧} (hs : IsQN N k s) (ht : IsQN N k t) : IsQN N k (s + t) := by
  obtain ⟨f, hf⟩ := hs; obtain ⟨g, hg⟩ := ht
  exact ⟨f + g, by rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos (one_mem_Gam N) f g, hf, hg, map_add]⟩

theorem IsQN.neg {k : ℤ} {s : ℤ⟦X⟧} (hs : IsQN N k s) : IsQN N k (-s) := by
  obtain ⟨f, hf⟩ := hs
  exact ⟨-f, by rw [FunLike.coe_neg, ModularForm.qExpansion_neg one_pos (one_mem_Gam N) f, hf, map_neg]⟩

theorem IsQN.sub {k : ℤ} {s t : ℤ⟦X⟧} (hs : IsQN N k s) (ht : IsQN N k t) : IsQN N k (s - t) := by
  rw [sub_eq_add_neg]; exact hs.add ht.neg

theorem IsQN.mul {a b : ℤ} {s t : ℤ⟦X⟧} (hs : IsQN N a s) (ht : IsQN N b t) : IsQN N (a + b) (s * t) := by
  obtain ⟨f, hf⟩ := hs; obtain ⟨g, hg⟩ := ht
  exact ⟨f.mul g, by rw [ModularForm.qExpansion_mul one_pos (one_mem_Gam N) f g, hf, hg, map_mul]⟩

theorem IsQN.intCast_mul {k : ℤ} {s : ℤ⟦X⟧} (c : ℤ) (hs : IsQN N k s) : IsQN N k ((c : ℤ⟦X⟧) * s) := by
  obtain ⟨f, hf⟩ := hs
  refine ⟨(c : ℂ) • f, ?_⟩
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_Gam N) _ f, hf, map_mul, map_intCast]
  rw [smul_eq_C_mul]; congr 1; simp

theorem IsQN.of_intCast_mul {k : ℤ} {s : ℤ⟦X⟧} (c : ℤ) (hc : c ≠ 0) (hs : IsQN N k ((c : ℤ⟦X⟧) * s)) :
    IsQN N k s := by
  obtain ⟨f, hf⟩ := hs
  refine ⟨((c : ℂ)⁻¹) • f, ?_⟩
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (one_mem_Gam N) _ f, hf, map_mul, map_intCast]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [smul_eq_C_mul, ← mul_assoc]
  have : C (c : ℂ)⁻¹ * (c : ℂ⟦X⟧) = 1 := by
    rw [← map_intCast (C (R := ℂ)), ← map_mul]; simp [hc']
  rw [this, one_mul]

end

theorem constantCoeff_ef (d : ℕ) : constantCoeff (ef d) = 1 := by
  by_cases hd : d = 0
  · subst hd; simp [ef]
  rw [ef_of_ne hd, constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply]
  simpa [pentagonal] using coeff_pentagonalSeries_pentagonal ℤ 0

theorem etaFactor_eq_ef (d : ℕ+) : etaFactor d = ef d := (ef_of_ne d.ne_zero).symm

/-- The factors of an eta quotient with positive exponent. -/
noncomputable def etaNum (r : List (ℕ+ × ℤ)) : ℤ⟦X⟧ := (r.map fun x => ef x.1 ^ x.2.toNat).prod

/-- The factors of an eta quotient with negative exponent. -/
noncomputable def etaDen (r : List (ℕ+ × ℤ)) : ℤ⟦X⟧ := (r.map fun x => ef x.1 ^ (-x.2).toNat).prod

theorem constantCoeff_etaDen (r : List (ℕ+ × ℤ)) : constantCoeff (etaDen r) = 1 := by
  simp [etaDen, map_list_prod, Function.comp_def, constantCoeff_ef]

theorem etaUnits_mul_etaDen (r : List (ℕ+ × ℤ)) :
    (↑(r.map fun x => etaFactorUnit x.1 ^ x.2).prod : ℤ⟦X⟧) * etaDen r = etaNum r := by
  induction r with
  | nil => simp [etaDen, etaNum]
  | cons a r ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul, etaDen, etaNum] at ih ⊢
    obtain ⟨d, k⟩ := a
    have hu : ((etaFactorUnit d : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = ef d := etaFactor_eq_ef d
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simp only [zpow_natCast, Units.val_pow_eq_pow_val, hu, Int.toNat_natCast,
        show (-(n : ℤ)).toNat = 0 by omega, pow_zero]
      linear_combination (ef d ^ n) * ih
    · have h1 : (↑(etaFactorUnit d ^ (-(n : ℤ))) : ℤ⟦X⟧) * ef d ^ n = 1 := by
        rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
          inv_mul_cancel, Units.val_one]
      simp only [neg_neg, Int.toNat_natCast, show (-(n : ℤ)).toNat = 0 by omega, pow_zero]
      linear_combination (↑(r.map fun x => etaFactorUnit x.1 ^ x.2).prod *
        (r.map fun x => ef x.1 ^ (-x.2).toNat).prod) * h1 + ih

theorem eq_of_mul_right_of_constantCoeff {a b c : ℤ⟦X⟧} (hc : constantCoeff c = 1)
    (h : a * c = b * c) : a = b := by
  have := congrArg (· * c.invOfUnit 1) h
  simpa only [mul_assoc, mul_invOfUnit c 1 (by simp [hc]), mul_one] using this

theorem invOfUnit_one_one : (1 : ℤ⟦X⟧).invOfUnit 1 = 1 := by
  simpa using mul_invOfUnit (1 : ℤ⟦X⟧) 1 (by simp)

/-- An eta quotient is `q^s N / D`, where `N` and `D` collect the factors with positive and negative
exponents. -/
theorem etaQuotient_eq {r : List (ℕ+ × ℤ)} {s : ℕ} {N D : ℤ⟦X⟧}
    (hs : ((r.map fun x => (x.1 : ℤ) * x.2).sum / 24).toNat = s)
    (hN : etaNum r = N) (hD : etaDen r = D) :
    etaQuotient r = X ^ s * N * D.invOfUnit 1 := by
  have hc : constantCoeff D = 1 := hD ▸ constantCoeff_etaDen r
  refine eq_of_mul_right_of_constantCoeff hc ?_
  rw [mul_assoc _ (D.invOfUnit 1), mul_comm (D.invOfUnit 1), mul_invOfUnit _ _ (by simp [hc]),
    etaQuotient, hs, mul_assoc, ← hD, etaUnits_mul_etaDen, hN, mul_one]

end EtaCurves
