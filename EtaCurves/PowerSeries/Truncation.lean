import EtaCurves.ModularForms.Eta

/-!
# Truncations

Computable truncations of `q`-series. A truncation is a list of blocks of 32 coefficients, which
keeps the kernel recursion shallow. The certificates evaluate truncations with `rfl`.
-/

open PowerSeries

namespace EtaCurves

/-- The term for `j` in the pentagonal number series at `n`. -/
def pcf (n j : ℕ) : ℤ :=
  (if j * (3 * j - 1) / 2 = n then (-1) ^ j else 0) +
    (if 0 < j ∧ j * (3 * j + 1) / 2 = n then (-1) ^ j else 0)

theorem Tr_sum_range (n : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

/-- Coefficient `n` of a truncation. -/
def getC (a : List (List ℤ)) (n : ℕ) : ℤ := (a.getD (n / 32) []).getD (n % 32) 0

/-- `∑_{i ≤ n} f i`, summed in blocks of 32. -/
def sumC (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((List.range (n / 32 + 1)).map (fun j => ((List.range 32).map
    (fun i => if 32 * j + i ≤ n then f (32 * j + i) else 0)).sum)).sum

/-- The first `32 L` values of `f`, as a truncation. -/
def genC (L : ℕ) (f : ℕ → ℤ) : List (List ℤ) :=
  (List.range L).map fun j => (List.range 32).map fun i => f (32 * j + i)

/-- The truncated product of two truncations. -/
def mulC (a b : List (List ℤ)) : List (List ℤ) :=
  genC a.length fun n => sumC (fun t => getC a t * getC b (n - t)) n

/-- The sum of two truncations. -/
def addC (a b : List (List ℤ)) : List (List ℤ) := List.zipWith (List.zipWith (· + ·)) a b

/-- The difference of two truncations. -/
def subC (a b : List (List ℤ)) : List (List ℤ) := List.zipWith (List.zipWith (· - ·)) a b

/-- The negation of a truncation. -/
def negC (a : List (List ℤ)) : List (List ℤ) := a.map (List.map fun x => -x)

/-- The truncated `m`-th power of a truncation. -/
def powC (L : ℕ) (a : List (List ℤ)) : ℕ → List (List ℤ)
  | 0 => genC L fun n => if n = 0 then 1 else 0
  | m + 1 => mulC (powC L a m) a

/-- The first `32 L` coefficients of `s`, as a truncation. -/
noncomputable def trC (L : ℕ) (s : ℤ⟦X⟧) : List (List ℤ) := genC L fun n => coeff n s

theorem genC_length (L : ℕ) (f : ℕ → ℤ) : (genC L f).length = L := by simp [genC]

theorem getC_genC (L : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    getC (genC L f) n = if n < 32 * L then f n else 0 := by
  unfold getC genC
  have h32 : n % 32 < 32 := Nat.mod_lt _ (by norm_num)
  split_ifs with h
  · have h1 : n / 32 < L := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1,
      List.getElem?_range h32, Option.map_some, Option.getD_some]
    congr 1; omega
  · have h1 : ¬ n / 32 < L := by omega
    simp [List.getD_eq_getElem?_getD, h1]

theorem genC_ext {L : ℕ} {f g : ℕ → ℤ} (h : ∀ n < 32 * L, f n = g n) : genC L f = genC L g := by
  unfold genC
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact h _ (by omega)

theorem Tr_chunk_sum (J : ℕ) (g : ℕ → ℤ) :
    ((List.range J).map fun j => ((List.range 32).map fun i => g (32 * j + i)).sum).sum =
      ∑ x ∈ Finset.range (32 * J), g x := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [List.range_succ (n := J), List.map_append, List.sum_append, ih, show 32 * (J + 1) = 32 * J + 32 by ring,
      Finset.sum_range_add, Tr_sum_range 32]
    simp

theorem sumC_eq (f : ℕ → ℤ) (n : ℕ) : sumC f n = ∑ t ∈ Finset.range (n + 1), f t := by
  unfold sumC
  rw [Tr_chunk_sum (n / 32 + 1) (fun x => if x ≤ n then f x else 0), ← Finset.sum_filter]
  congr 1
  ext x; simp; omega

/-- Coefficient `n` of the Euler product. -/
def pc (n : ℕ) : ℤ := sumC (pcf n) n

theorem Tr_pent_pos (j : ℕ) : pentagonal (j : ℤ) = j * (3 * j - 1) / 2 := by
  have h := two_mul_natCast_pentagonal (j : ℤ)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [pentagonal]
  have : ((j * (3 * j - 1) : ℕ) : ℤ) = (j : ℤ) * (3 * j - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  omega

theorem Tr_pent_neg (j : ℕ) : pentagonal (-(j : ℤ)) = j * (3 * j + 1) / 2 := by
  have h := two_mul_natCast_pentagonal_neg (j : ℤ)
  have : ((j * (3 * j + 1) : ℕ) : ℤ) = (j : ℤ) * (3 * j + 1) := by push_cast; ring
  omega

theorem Tr_pent_ge (j : ℕ) : j ≤ pentagonal (j : ℤ) := by
  have h := two_mul_natCast_pentagonal (j : ℤ)
  have : (j : ℤ) ≤ pentagonal (j : ℤ) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have : (1 : ℤ) ≤ j := by exact_mod_cast hj
      nlinarith
  exact_mod_cast this

theorem coeff_pent (n : ℕ) : coeff n (pentagonalSeries ℤ) = pc n := by
  rw [pc, sumC_eq]
  by_cases h : ∃ k, pentagonal k = n
  · obtain ⟨k, rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
    · have hj := Tr_pent_ge j
      rw [Finset.sum_eq_single j]
      · rw [pcf, ← Tr_pent_pos, if_pos rfl, if_neg]
        · simp [Int.coe_negOnePow_natCast]
        · rintro ⟨hj0, he⟩
          rw [← Tr_pent_neg, pentagonal_inj] at he
          omega
      · intro i _ hi
        rw [pcf, ← Tr_pent_pos, ← Tr_pent_neg, if_neg, if_neg]
        · simp
        · rintro ⟨hi0, he⟩; rw [pentagonal_inj] at he; omega
        · intro he; rw [pentagonal_inj] at he; omega
      · intro hn; exfalso; rw [Finset.mem_range] at hn; omega
    · have hj : j ≤ pentagonal (-(j : ℤ)) := (DEta_pent_ge j).1
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [Finset.sum_eq_single 0]
        · simp [pcf, pentagonal]
        · intro i _ hi
          rw [pcf, ← Tr_pent_pos, ← Tr_pent_neg, if_neg, if_neg]
          · simp
          · rintro ⟨hi0, he⟩; rw [pentagonal_inj] at he; omega
          · intro he; rw [pentagonal_inj] at he; omega
        · intro hn; exfalso; simp at hn
      rw [Finset.sum_eq_single j]
      · rw [pcf, ← Tr_pent_neg, ← Tr_pent_pos, if_neg,
          if_pos (show 0 < j ∧ pentagonal (-(j:ℤ)) = pentagonal (-(j:ℤ)) from ⟨hj0, rfl⟩)]
        · simp [Int.negOnePow_neg, Int.coe_negOnePow_natCast]
        · intro he
          rw [pentagonal_inj] at he
          omega
      · intro i _ hi
        rw [pcf, ← Tr_pent_pos, ← Tr_pent_neg, if_neg, if_neg]
        · simp
        · rintro ⟨hi0, he⟩; rw [pentagonal_inj] at he; omega
        · intro he; rw [pentagonal_inj] at he; omega
      · intro hn; exfalso; rw [Finset.mem_range] at hn; omega
  · rw [coeff_pentagonalSeries_eq_zero ℤ (by simpa using h)]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [pcf, if_neg, if_neg]
    · simp
    · rintro ⟨_, he⟩; exact h ⟨-(i : ℤ), by rw [Tr_pent_neg, he]⟩
    · intro he; exact h ⟨(i : ℤ), by rw [Tr_pent_pos, he]⟩

/-- `σ_k(m)`, as a sum over `i ≤ m`. -/
def sigL (k m : ℕ) : ℤ := sumC (fun i => if 0 < i ∧ m % i = 0 then (i : ℤ) ^ k else 0) m

theorem Tr_sigma (k m : ℕ) : ((ArithmeticFunction.sigma k m : ℕ) : ℤ) = sigL k m := by
  rw [sigL, sumC_eq, ArithmeticFunction.sigma_apply, Nat.divisors, Finset.sum_filter,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
  push_cast
  simp only [false_and, if_false, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_Ico] at hi
  have hi0 : 0 < i := by omega
  simp [Nat.dvd_iff_mod_eq_zero, hi0]

theorem trC_mul (L : ℕ) (s t : ℤ⟦X⟧) : trC L (s * t) = mulC (trC L s) (trC L t) := by
  unfold trC mulC
  rw [genC_length]
  apply genC_ext
  intro n hn
  rw [sumC_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [getC_genC, getC_genC, if_pos (by omega), if_pos (by omega)]

theorem trC_add (L : ℕ) (s t : ℤ⟦X⟧) : trC L (s + t) = addC (trC L s) (trC L t) := by
  simp [trC, genC, addC, List.zipWith_map, List.zipWith_self]

theorem trC_sub (L : ℕ) (s t : ℤ⟦X⟧) : trC L (s - t) = subC (trC L s) (trC L t) := by
  simp [trC, genC, subC, List.zipWith_map, List.zipWith_self]

theorem trC_neg (L : ℕ) (s : ℤ⟦X⟧) : trC L (-s) = negC (trC L s) := by
  simp [trC, genC, negC]

theorem trC_mk (L : ℕ) (f : ℕ → ℤ) : trC L (mk f) = genC L f := by
  simp [trC]

theorem trC_one (L : ℕ) : trC L 1 = genC L fun n => if n = 0 then 1 else 0 := by
  unfold trC; apply genC_ext; intro n _; simp [coeff_one]

theorem trC_pow (L : ℕ) (s : ℤ⟦X⟧) (m : ℕ) : trC L (s ^ m) = powC L (trC L s) m := by
  induction m with
  | zero => rw [pow_zero, trC_one, powC]
  | succ m ih => rw [pow_succ, trC_mul, ih, powC]

theorem coeff_of_trC {L : ℕ} {s : ℤ⟦X⟧} {a : List (List ℤ)} (h : trC L s = a) {n : ℕ}
    (hn : n < 32 * L) : coeff n s = getC a n := by
  rw [← h, trC, getC_genC, if_pos hn]

/-- Terms for the `q`-series that the certificates use. -/
inductive QE where
  | X : QE
  | ef (d : ℕ) : QE
  | sig (k d : ℕ) : QE
  | E2 : QE
  | c (z : ℤ) : QE
  | add (a b : QE) : QE
  | sub (a b : QE) : QE
  | mul (a b : QE) : QE
  | neg (a : QE) : QE
  | pow (a : QE) (m : ℕ) : QE
  | th (a : QE) : QE

/-- The `q`-series that a term denotes. -/
noncomputable def QE.den : QE → ℤ⟦X⟧
  | .X => PowerSeries.X
  | .ef d => EtaCurves.ef d
  | .sig k d => mk fun n => if n ≠ 0 ∧ d ∣ n then ((ArithmeticFunction.sigma k (n / d) : ℕ) : ℤ) else 0
  | .E2 => E2z
  | .c z => (z : ℤ⟦X⟧)
  | .add a b => a.den + b.den
  | .sub a b => a.den - b.den
  | .mul a b => a.den * b.den
  | .neg a => -a.den
  | .pow a m => a.den ^ m
  | .th a => PowerSeries.X * derivative ℤ a.den

/-- Coefficient `n` of `ef d`. -/
def efF (d n : ℕ) : ℤ :=
  if d = 0 then (if n = 0 then 1 else 0) else if n % d = 0 then pc (n / d) else 0

/-- The truncation of the `q`-series that a term denotes. -/
def QE.ev (L : ℕ) : QE → List (List ℤ)
  | .X => genC L fun n => if n = 1 then 1 else 0
  | .ef d => genC L (efF d)
  | .sig k d => genC L fun n => if n ≠ 0 ∧ n % d = 0 then sigL k (n / d) else 0
  | .E2 => genC L fun n => if n = 0 then 1 else -24 * sigL 1 n
  | .c z => genC L fun n => if n = 0 then z else 0
  | .add a b => addC (a.ev L) (b.ev L)
  | .sub a b => subC (a.ev L) (b.ev L)
  | .mul a b => mulC (a.ev L) (b.ev L)
  | .neg a => negC (a.ev L)
  | .pow a m => powC L (a.ev L) m
  | .th a => genC L fun n => (n : ℤ) * getC (a.ev L) n

theorem coeff_ef (d n : ℕ) : coeff n (ef d) = efF d n := by
  unfold ef efF
  split_ifs with h1 h2 h3
  · subst h2; simp
  · simp [coeff_one, h2]
  · rw [coeff_expand, if_pos (Nat.dvd_of_mod_eq_zero h3), coeff_pent]
  · rw [coeff_expand, if_neg]; intro h; exact ‹¬ n % d = 0› (Nat.mod_eq_zero_of_dvd h)

theorem QE.trC_den (L : ℕ) : ∀ e : QE, trC L e.den = e.ev L
  | .X => by unfold trC; apply genC_ext; intro n _; simp [QE.den, coeff_X]
  | .ef d => by unfold trC; apply genC_ext; intro n _; simp [QE.den, coeff_ef]
  | .sig k d => by
      rw [QE.den, trC_mk, QE.ev]; apply genC_ext; intro n _
      simp only [Nat.dvd_iff_mod_eq_zero, Tr_sigma]
  | .E2 => by
      rw [QE.den, E2z, trC_mk, QE.ev]; apply genC_ext; intro n _
      simp only [Tr_sigma]
  | .c z => by
      unfold trC; apply genC_ext; intro n _
      rw [QE.den, ← map_intCast (C (R := ℤ)), coeff_C]; simp
  | .add a b => by rw [QE.den, trC_add, QE.trC_den L a, QE.trC_den L b, QE.ev]
  | .sub a b => by rw [QE.den, trC_sub, QE.trC_den L a, QE.trC_den L b, QE.ev]
  | .mul a b => by rw [QE.den, trC_mul, QE.trC_den L a, QE.trC_den L b, QE.ev]
  | .neg a => by rw [QE.den, trC_neg, QE.trC_den L a, QE.ev]
  | .pow a m => by rw [QE.den, trC_pow, QE.trC_den L a, QE.ev]
  | .th a => by
      rw [QE.ev, ← QE.trC_den L a]
      unfold trC; apply genC_ext; intro n hn
      rw [QE.den, ← T_th, T_coeff_th, getC_genC, if_pos hn]

/-- `θ` on a truncation. -/
def thC (a : List (List ℤ)) : List (List ℤ) := genC a.length fun n => (n : ℤ) * getC a n

/-- A truncation times `z`. -/
def smulC (z : ℤ) (a : List (List ℤ)) : List (List ℤ) := a.map (List.map fun x => z * x)

theorem trC_th (L : ℕ) (s : ℤ⟦X⟧) : trC L (PowerSeries.X * derivative ℤ s) = thC (trC L s) := by
  unfold thC; rw [show (trC L s).length = L from genC_length _ _]; unfold trC
  apply genC_ext; intro n hn
  rw [← T_th, T_coeff_th, getC_genC, if_pos hn]

theorem trC_smul (L : ℕ) (z : ℤ) (s : ℤ⟦X⟧) : trC L ((z : ℤ⟦X⟧) * s) = smulC z (trC L s) := by
  unfold trC genC smulC
  simp only [List.map_map]
  congr 1; funext J; simp only [Function.comp, List.map_map]
  congr 1; funext i
  simp only [Function.comp]
  rw [← map_intCast (C (R := ℤ)), coeff_C_mul]; rfl

theorem trC_ef (L d : ℕ) : trC L (ef d) = genC L (efF d) := QE.trC_den L (.ef d)

theorem trC_X (L : ℕ) : trC L (PowerSeries.X : ℤ⟦X⟧) = genC L fun n => if n = 1 then 1 else 0 :=
  QE.trC_den L .X

theorem trC_E2 (L : ℕ) : trC L E2z = genC L fun n => if n = 0 then 1 else -24 * sigL 1 n :=
  QE.trC_den L .E2

theorem trC_sig (L k d : ℕ) :
    trC L (mk fun n => if n ≠ 0 ∧ d ∣ n then ((ArithmeticFunction.sigma k (n / d) : ℕ) : ℤ) else 0) =
      genC L fun n => if n ≠ 0 ∧ n % d = 0 then sigL k (n / d) else 0 :=
  QE.trC_den L (.sig k d)

theorem trC_int (L : ℕ) (z : ℤ) : trC L (z : ℤ⟦X⟧) = genC L fun n => if n = 0 then z else 0 :=
  QE.trC_den L (.c z)

theorem coeff_zero_of_trC {L : ℕ} {s : ℤ⟦X⟧} (h : trC L s = genC L fun _ => 0) {n : ℕ}
    (hn : n < 32 * L) : coeff n s = 0 := by
  rw [coeff_of_trC h hn, getC_genC]; simp

end EtaCurves
