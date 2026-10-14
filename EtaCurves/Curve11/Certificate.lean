import EtaCurves.Curve11.ModularForms

/-!
# Conductor 11: certificates

Generated `q`-series of level 11. `rfl` checks each identity on a truncation up to the Sturm bound.
-/

set_option linter.style.longLine false

open PowerSeries

namespace EtaCurves.Curve11

noncomputable def Id_trunc (L : ℕ) (s : ℤ⟦X⟧) : List ℤ := (List.range L).map (fun n => coeff n s)

def Id_mulT (a b : List ℤ) : List ℤ :=
  (List.range a.length).map fun n => ((List.range (n + 1)).map fun i => a.getD i 0 * b.getD (n - i) 0).sum

def Id_addT (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b

def Id_subT (a b : List ℤ) : List ℤ := List.zipWith (· - ·) a b

def Id_negT (a : List ℤ) : List ℤ := a.map (fun x => -x)

def Id_constT (L : ℕ) (c : ℤ) : List ℤ := (List.range L).map fun i => if i = 0 then c else 0

def Id_XT (L : ℕ) : List ℤ := (List.range L).map fun i => if i = 1 then 1 else 0

def Id_expT (k : ℕ) (a : List ℤ) : List ℤ :=
  (List.range a.length).map fun n => if n % k = 0 then a.getD (n / k) 0 else 0

theorem Id_trunc_length (L : ℕ) (s : ℤ⟦X⟧) : (Id_trunc L s).length = L := by
  simp [Id_trunc]

theorem Id_trunc_getD (L : ℕ) (s : ℤ⟦X⟧) (i : ℕ) :
    (Id_trunc L s).getD i 0 = if i < L then coeff i s else 0 := by
  unfold Id_trunc
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default _ _ (by simpa using h)]

theorem Id_trunc_ext {L : ℕ} {s : ℤ⟦X⟧} {l : List ℤ} (hl : l.length = L)
    (h : ∀ n < L, coeff n s = l.getD n 0) : Id_trunc L s = l := by
  apply List.ext_getElem (by simp [Id_trunc, hl])
  intro n h1 h2
  have hn : n < L := by simpa [Id_trunc] using h1
  simp only [Id_trunc, List.getElem_map, List.getElem_range]
  rw [h n hn, List.getD_eq_getElem _ _ h2]

theorem Id_coeff_of_trunc {L : ℕ} {s : ℤ⟦X⟧} {l : List ℤ} (h : Id_trunc L s = l) {n : ℕ}
    (hn : n < L) : coeff n s = l.getD n 0 := by
  rw [← h, Id_trunc_getD, if_pos hn]

theorem Id_eq_zero_of_trunc {L : ℕ} {s : ℤ⟦X⟧} (h : Id_trunc L s = List.replicate L 0) {n : ℕ}
    (hn : n < L) : coeff n s = 0 := by
  rw [Id_coeff_of_trunc h hn, List.getD_eq_getElem _ _ (by simpa using hn)]; simp

theorem Id_sum_range (n : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

theorem Id_trunc_mul (L : ℕ) (s t : ℤ⟦X⟧) :
    Id_trunc L (s * t) = Id_mulT (Id_trunc L s) (Id_trunc L t) := by
  apply Id_trunc_ext (by simp [Id_mulT, Id_trunc_length])
  intro n hn
  rw [List.getD_eq_getElem _ _ (by simpa [Id_mulT, Id_trunc_length] using hn)]
  simp only [Id_mulT, Id_trunc_length, List.getElem_map, List.getElem_range, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Id_sum_range]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [Id_trunc_getD, Id_trunc_getD, if_pos (by omega), if_pos (by omega)]

theorem Id_trunc_add (L : ℕ) (s t : ℤ⟦X⟧) :
    Id_trunc L (s + t) = Id_addT (Id_trunc L s) (Id_trunc L t) := by
  simp [Id_trunc, Id_addT, List.zipWith_map, List.zipWith_self]

theorem Id_trunc_sub (L : ℕ) (s t : ℤ⟦X⟧) :
    Id_trunc L (s - t) = Id_subT (Id_trunc L s) (Id_trunc L t) := by
  simp [Id_trunc, Id_subT, List.zipWith_map, List.zipWith_self]

theorem Id_trunc_neg (L : ℕ) (s : ℤ⟦X⟧) : Id_trunc L (-s) = Id_negT (Id_trunc L s) := by
  simp [Id_trunc, Id_negT]

theorem Id_trunc_intCast (L : ℕ) (c : ℤ) : Id_trunc L (c : ℤ⟦X⟧) = Id_constT L c := by
  simp only [Id_trunc, Id_constT, ← map_intCast (C (R := ℤ)), coeff_C]
  simp

theorem Id_trunc_ofNat (L : ℕ) (n : ℕ) [n.AtLeastTwo] :
    Id_trunc L (OfNat.ofNat n : ℤ⟦X⟧) = Id_constT L (OfNat.ofNat n) := by
  rw [← Id_trunc_intCast]; congr 1

theorem Id_trunc_X (L : ℕ) : Id_trunc L (X : ℤ⟦X⟧) = Id_XT L := by
  simp [Id_trunc, Id_XT, coeff_X]

theorem Id_trunc_mk (L : ℕ) (f : ℕ → ℤ) : Id_trunc L (mk f) = (List.range L).map f := by
  simp [Id_trunc]

theorem Id_trunc_expand (L k : ℕ) (hk : k ≠ 0) (s : ℤ⟦X⟧) :
    Id_trunc L (expand k hk s) = Id_expT k (Id_trunc L s) := by
  apply Id_trunc_ext (by simp [Id_expT, Id_trunc_length])
  intro n hn
  rw [List.getD_eq_getElem _ _ (by simpa [Id_expT, Id_trunc_length] using hn)]
  simp only [Id_expT, Id_trunc_length, List.getElem_map, List.getElem_range, coeff_expand]
  rw [Id_trunc_getD, if_pos (lt_of_le_of_lt (Nat.div_le_self n k) hn)]
  simp [Nat.dvd_iff_mod_eq_zero]

theorem Id_pent_bound (k : ℤ) (h : pentagonal k < 29) : -4 ≤ k ∧ k ≤ 4 := by
  have h2 := two_mul_natCast_pentagonal k
  have h3 : (pentagonal k : ℤ) < 29 := by exact_mod_cast h
  constructor <;> nlinarith

def Id_EuL : List ℤ :=
  [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]

theorem Id_trunc_Eu : Id_trunc 29 (Eu ℤ) = Id_EuL := by
  apply Id_trunc_ext (L := 29) rfl
  intro n hn
  by_cases h : ∃ k, pentagonal k = n
  · obtain ⟨k, rfl⟩ := h
    obtain ⟨h1, h2⟩ := Id_pent_bound k hn
    rw [coeff_pentagonalSeries_pentagonal]
    interval_cases k <;> rfl
  · rw [coeff_pentagonalSeries_eq_zero ℤ (by simpa using h)]
    interval_cases n
    all_goals first
      | rfl
      | exact absurd ⟨(0 : ℤ), rfl⟩ h
      | exact absurd ⟨(1 : ℤ), rfl⟩ h
      | exact absurd ⟨(-1 : ℤ), rfl⟩ h
      | exact absurd ⟨(2 : ℤ), rfl⟩ h
      | exact absurd ⟨(-2 : ℤ), rfl⟩ h
      | exact absurd ⟨(3 : ℤ), rfl⟩ h
      | exact absurd ⟨(-3 : ℤ), rfl⟩ h
      | exact absurd ⟨(4 : ℤ), rfl⟩ h
      | exact absurd ⟨(-4 : ℤ), rfl⟩ h

def Id_E4L : List ℤ :=
  [1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400, 181680, 272160, 319680, 490560, 527520, 743040, 846720, 1123440, 1179360, 1635120, 1646400, 2207520, 2311680, 2877120, 2920320, 3931200, 3780240, 4747680, 4905600, 6026880]

theorem Id_trunc_E4z : Id_trunc 29 E4z = Id_E4L := by
  rw [E4z, Id_trunc_mk]; rfl

def Id_E2L : List ℤ :=
  [1, -24, -72, -96, -168, -144, -288, -192, -360, -312, -432, -288, -672, -336, -576, -576, -744, -432, -936, -480, -1008, -768, -864, -576, -1440, -744, -1008, -960, -1344]

theorem Id_trunc_E2z : Id_trunc 29 E2z = Id_E2L := by
  rw [E2z, Id_trunc_mk]; rfl

theorem Id_trunc_sq (L : ℕ) (s : ℤ⟦X⟧) :
    Id_trunc L (s ^ 2) = Id_mulT (Id_trunc L s) (Id_trunc L s) := by
  rw [sq, Id_trunc_mul]

theorem Id_trunc_pow_succ (L : ℕ) (s : ℤ⟦X⟧) (n : ℕ) :
    Id_trunc L (s ^ (n + 1)) = Id_mulT (Id_trunc L (s ^ n)) (Id_trunc L s) := by
  rw [pow_succ, Id_trunc_mul]

theorem Id_isQ_cmul {k : ℤ} {s : ℤ⟦X⟧} (a : ℤ⟦X⟧) (c : ℤ) (e : a = (c : ℤ⟦X⟧)) (h : IsQ k s) :
    IsQ k (a * s) := e ▸ IsQ.intCast_mul c h

theorem Id_n1 : Id_trunc 29 ((Eu ℤ) ^ 2) =
    [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2, 0, 0, -2, -2, 0, 0, -2, -1, 0, 2, 2, -2] := by
  rw [Id_trunc_sq, Id_trunc_Eu]; rfl

theorem Id_n2 : Id_trunc 29 (X * ((Eu ℤ) ^ 2)) =
    [0, 1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, 0, 0, 2, 3, -2, 2, 0, 0, -2, -2, 0, 0, -2, -1, 0, 2, 2] := by
  rw [Id_trunc_mul, Id_trunc_X, Id_n1]; rfl

theorem Id_n3 : Id_trunc 29 (expand 11 (by norm_num) (Eu ℤ)) =
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_expand, Id_trunc_Eu]; rfl

theorem Id_n4 : Id_trunc 29 ((expand 11 (by norm_num) (Eu ℤ)) ^ 2) =
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_sq, Id_n3]; rfl

def Id_FzL : List ℤ :=
  [0, 1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4, 4, -1, -4, -2, 4, 0, 2, 2, -2, -1, 0, -4, -8, 5, -4]

theorem Id_Fz_root : Id_trunc 29 ((X * ((Eu ℤ) ^ 2)) * ((expand 11 (by norm_num) (Eu ℤ)) ^ 2)) =
    Id_FzL := by
  rw [Id_trunc_mul, Id_n2, Id_n4]; rfl

theorem Id_trunc_Fz : Id_trunc 29 Fz = Id_FzL := by
  rw [Fz]; exact Id_Fz_root

theorem Id_n6 : Id_trunc 29 ((Eu ℤ) ^ 3) =
    [1, -3, 0, 5, 0, 0, -7, 0, 0, 0, 9, 0, 0, 0, 0, -11, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, -15] := by
  rw [Id_trunc_pow_succ (n := 2), Id_n1, Id_trunc_Eu]; rfl

theorem Id_n7 : Id_trunc 29 ((Eu ℤ) ^ 4) =
    [1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -16, -10, -4, 0, -8, 14, 20, 2, 0, -11, 20, -32, -16, 0, -4, 14, 8, -9] := by
  rw [Id_trunc_pow_succ (n := 3), Id_n6, Id_trunc_Eu]; rfl

theorem Id_n8 : Id_trunc 29 ((Eu ℤ) ^ 5) =
    [1, -5, 5, 10, -15, -6, -5, 25, 15, -20, 9, -45, -5, 25, 20, 10, 15, 20, -50, -35, -30, 55, -50, 15, 80, 1, 50, -35, -45] := by
  rw [Id_trunc_pow_succ (n := 4), Id_n7, Id_trunc_Eu]; rfl

theorem Id_n9 : Id_trunc 29 ((Eu ℤ) ^ 6) =
    [1, -6, 9, 10, -30, 0, 11, 42, 0, -70, 18, -54, 49, 90, 0, -22, -60, 0, -110, 0, 81, 180, -78, 0, 130, -198, 0, -182, -30] := by
  rw [Id_trunc_pow_succ (n := 5), Id_n8, Id_trunc_Eu]; rfl

theorem Id_n10 : Id_trunc 29 ((Eu ℤ) ^ 7) =
    [1, -7, 14, 7, -49, 21, 35, 41, -49, -133, 98, -21, 126, 112, -176, -105, -126, 140, -35, 147, 259, 98, -420, -224, 238, -455, 273, -14, 322] := by
  rw [Id_trunc_pow_succ (n := 6), Id_n9, Id_trunc_Eu]; rfl

theorem Id_n11 : Id_trunc 29 ((Eu ℤ) ^ 8) =
    [1, -8, 20, 0, -70, 64, 56, 0, -125, -160, 308, 0, 110, 0, -520, 0, 57, 560, 0, 0, 182, -512, -880, 0, 1190, -448, 884, 0, 0] := by
  rw [Id_trunc_pow_succ (n := 7), Id_n10, Id_trunc_Eu]; rfl

theorem Id_n12 : Id_trunc 29 ((Eu ℤ) ^ 9) =
    [1, -9, 27, -12, -90, 135, 54, -99, -189, -85, 657, -162, -135, -171, -810, 702, 495, 837, -673, -900, 243, -1053, -297, 1566, 2700, -1764, 81, -1188, -1377] := by
  rw [Id_trunc_pow_succ (n := 8), Id_n11, Id_trunc_Eu]; rfl

theorem Id_n13 : Id_trunc 29 ((Eu ℤ) ^ 10) =
    [1, -10, 35, -30, -105, 238, 0, -260, -165, 140, 1054, -770, -595, 0, -715, 2162, 455, 0, -2380, -1820, 2401, -680, 1495, 3080, 1615, -6958, -1925, 0, 0] := by
  rw [Id_trunc_pow_succ (n := 9), Id_n12, Id_trunc_Eu]; rfl

theorem Id_n14 : Id_trunc 29 ((Eu ℤ) ^ 11) =
    [1, -11, 44, -55, -110, 374, -143, -462, 55, 495, 1287, -2069, -902, 1210, -275, 3795, -1507, -2431, -3575, -385, 8690, -1661, 1143, 1265, -4290, -12716, 2299, 11440, 3905] := by
  rw [Id_trunc_pow_succ (n := 10), Id_n13, Id_trunc_Eu]; rfl

theorem Id_n15 : Id_trunc 29 ((Eu ℤ) ^ 12) =
    [1, -12, 54, -88, -99, 540, -418, -648, 594, 836, 1056, -4104, -209, 4104, -594, 4256, -6480, -4752, -298, 5016, 17226, -12100, -5346, -1296, -9063, -7128, 19494, 29160, -10032] := by
  rw [Id_trunc_pow_succ (n := 11), Id_n14, Id_trunc_Eu]; rfl

theorem Id_n16 : Id_trunc 29 ((Eu ℤ) ^ 13) =
    [1, -13, 65, -130, -65, 728, -871, -715, 1560, 845, 78, -6513, 2730, 8605, -4355, 2483, -13299, -2275, 11440, 10010, 19734, -41834, -11375, 12870, -2730, 14911, 33201, 25155, -70070] := by
  rw [Id_trunc_pow_succ (n := 12), Id_n15, Id_trunc_Eu]; rfl

theorem Id_n17 : Id_trunc 29 ((Eu ℤ) ^ 14) =
    [1, -14, 77, -182, 0, 924, -1547, -506, 3003, 0, -1729, -8372, 9177, 13090, -15625, 0, -17017, 10556, 30107, 0, 7084, -89206, 11571, 69160, 0, 27132, 0, -19096, -153502] := by
  rw [Id_trunc_pow_succ (n := 13), Id_n16, Id_trunc_Eu]; rfl

theorem Id_n18 : Id_trunc 29 ((Eu ℤ) ^ 15) =
    [1, -15, 90, -245, 105, 1107, -2485, 195, 4860, -2420, -3990, -8190, 19695, 13755, -38475, 3990, -9750, 34020, 43015, -46605, -13860, -127385, 106485, 165240, -79275, -16380, -92340, -35840, -151995] := by
  rw [Id_trunc_pow_succ (n := 14), Id_n17, Id_trunc_Eu]; rfl

theorem Id_n19 : Id_trunc 29 ((Eu ℤ) ^ 16) =
    [1, -16, 104, -320, 260, 1248, -3712, 1664, 6890, -7280, -5568, -4160, 33176, 4640, -74240, 29824, 14035, 54288, 27040, -142720, 1508, -110240, 289536, 222720, -380770, -83200, -123904, 142912, 7640] := by
  rw [Id_trunc_pow_succ (n := 15), Id_n18, Id_trunc_Eu]; rfl

theorem Id_n20 : Id_trunc 29 ((Eu ℤ) ^ 17) =
    [1, -17, 119, -408, 476, 1309, -5236, 4233, 8602, -15470, -4250, 5236, 45815, -21182, -117776, 101065, 46767, 36685, -36771, -267036, 143514, -18241, 486285, 81753, -1007250, 104006, 165767, 579292, 78829] := by
  rw [Id_trunc_pow_succ (n := 16), Id_n19, Id_trunc_Eu]; rfl

theorem Id_n21 : Id_trunc 29 ((Eu ℤ) ^ 18) =
    [1, -18, 135, -510, 765, 1242, -7038, 8280, 9180, -27710, 3519, 20196, 50370, -68850, -153765, 244782, 52785, -71010, -130525, -343620, 517293, 54978, 498780, -390150, -1835865, 1161270, 896751, 793730, -633420] := by
  rw [Id_trunc_pow_succ (n := 17), Id_n20, Id_trunc_Eu]; rfl

theorem Id_n22 : Id_trunc 29 ((Eu ℤ) ^ 19) =
    [1, -19, 152, -627, 1140, 988, -9063, 14212, 7410, -44270, 22781, 38114, 36176, -137256, -154850, 480605, -46493, -316065, -153406, -254525, 1156948, -184927, 88483, -1051042, -2381650, 3838874, 1417039, -542146, -2649911] := by
  rw [Id_trunc_pow_succ (n := 18), Id_n21, Id_trunc_Eu]; rfl

theorem Id_n23 : Id_trunc 29 ((Eu ℤ) ^ 20) =
    [1, -20, 170, -760, 1615, 476, -11210, 22440, 1615, -64600, 60002, 51680, -9520, -213180, -83980, 803528, -379525, -692360, 119700, 80920, 1899830, -1235360, -755990, -1200040, -1981435, 8388956, -361760, -5068440, -4585935] := by
  rw [Id_trunc_pow_succ (n := 19), Id_n22, Id_trunc_Eu]; rfl

theorem Id_n24 : Id_trunc 29 ((Eu ℤ) ^ 21) =
    [1, -21, 189, -910, 2205, -378, -13321, 33345, -10395, -86870, 122703, 46683, -98287, -264915, 96390, 1163064, -1113588, -1066527, 1042055, 536025, 2287467, -3603805, -1391733, 478170, -562555, 13742379, -7889805, -12745348, -1009470] := by
  rw [Id_trunc_pow_succ (n := 20), Id_n23, Id_trunc_Eu]; rfl

theorem Id_n25 : Id_trunc 29 ((Eu ℤ) ^ 22) =
    [1, -22, 209, -1078, 2926, -1672, -15169, 47234, -31350, -107426, 218680, -266, -234707, -237006, 405878, 1444806, -2415413, -1091398, 3018169, 523050, 1618309, -7344304, -134905, 5365866, 5852, 17297588, -24278276, -18767364, 17865419] := by
  rw [Id_trunc_pow_succ (n := 21), Id_n24, Id_trunc_Eu]; rfl

theorem Id_n26 : Id_trunc 29 ((Eu ℤ) ^ 23) =
    [1, -23, 230, -1265, 3795, -3519, -16445, 64285, -64515, -120175, 354706, -123763, -407560, -48530, 817190, 1464341, -4376693, -135355, 6303955, -1282710, -682088, -11372603, 5678585, 13479425, -5451115, 16579596, -48805655, -11515065, 61570080] := by
  rw [Id_trunc_pow_succ (n := 22), Id_n25, Id_trunc_Eu]; rfl

theorem Id_n27 : Id_trunc 29 ((Eu ℤ) ^ 24) =
    [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272, 21288960, -25499225, 13865712, -73279080, 24647168, 128406630] := by
  rw [Id_trunc_pow_succ (n := 23), Id_n26, Id_trunc_Eu]; rfl

def Id_DzL : List ℤ :=
  [0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272, 21288960, -25499225, 13865712, -73279080, 24647168]

theorem Id_Dz_root : Id_trunc 29 (X * ((Eu ℤ) ^ 24)) =
    Id_DzL := by
  rw [Id_trunc_mul, Id_trunc_X, Id_n27]; rfl

theorem Id_trunc_Dz : Id_trunc 29 Dz = Id_DzL := by
  rw [Dz]; exact Id_Dz_root

def Id_E411zL : List ℤ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2160, 0, 0, 0, 0, 0, 0]

theorem Id_E411z_root : Id_trunc 29 (expand 11 (by norm_num) E4z) =
    Id_E411zL := by
  rw [Id_trunc_expand, Id_trunc_E4z]; rfl

theorem Id_trunc_E411z : Id_trunc 29 E411z = Id_E411zL := by
  rw [E411z]; exact Id_E411z_root

theorem Id_n30 : Id_trunc 29 11 =
    [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n31 : Id_trunc 29 (expand 11 (by norm_num) E2z) =
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -72, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_expand, Id_trunc_E2z]; rfl

theorem Id_n32 : Id_trunc 29 (11 * (expand 11 (by norm_num) E2z)) =
    [11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -264, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -792, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n30, Id_n31]; rfl

def Id_E2szL : List ℤ :=
  [-10, -24, -72, -96, -168, -144, -288, -192, -360, -312, -432, -24, -672, -336, -576, -576, -744, -432, -936, -480, -1008, -768, -72, -576, -1440, -744, -1008, -960, -1344]

theorem Id_E2sz_root : Id_trunc 29 (E2z - (11 * (expand 11 (by norm_num) E2z))) =
    Id_E2szL := by
  rw [Id_trunc_sub, Id_trunc_E2z, Id_n32]; rfl

theorem Id_trunc_E2sz : Id_trunc 29 E2sz = Id_E2szL := by
  rw [E2sz]; exact Id_E2sz_root

def Id_HzL : List ℤ :=
  [0, -10, -4, -14, 52, 38, 100, -124, 0, -172, -196, 110, 284, -520, 56, 898, -152, 692, -280, 0, -620, -596, 44, 274, -1056, -584, 320, 982, 856]

theorem Id_Hz_root : Id_trunc 29 (Fz * E2sz) =
    Id_HzL := by
  rw [Id_trunc_mul, Id_trunc_Fz, Id_trunc_E2sz]; rfl

theorem Id_trunc_Hz : Id_trunc 29 Hz = Id_HzL := by
  rw [Hz]; exact Id_Hz_root

theorem Id_n35 : Id_trunc 29 262 =
    [262, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n36 : Id_trunc 29 (262 * E4z) =
    [262, 62880, 565920, 1760640, 4590240, 7922880, 15845760, 21630720, 36784800, 47600160, 71305920, 83756160, 128526720, 138210240, 194676480, 221840640, 294341280, 308992320, 428401440, 431356800, 578370240, 605660160, 753805440, 765123840, 1029974400, 990422880, 1243892160, 1285267200, 1579042560] := by
  rw [Id_trunc_mul, Id_n35, Id_trunc_E4z]; rfl

theorem Id_n37 : Id_trunc 29 (Fz ^ 2) =
    [0, 0, 1, -4, 2, 8, -5, -4, -10, 8, 9, 0, 14, -20, 6, -12, -32, 12, 30, 60, -30, -36, -11, -36, 34, 16, 20, 12, 36] := by
  rw [Id_trunc_sq, Id_trunc_Fz]; rfl

theorem Id_n38 : Id_trunc 29 ((262 * E4z) * (Fz ^ 2)) =
    [0, 0, 262, 61832, 314924, -375184, -818750, -2704888, 4336100, -878224, 10188918, 0, -10120012, -9311480, -627228, -27607464, 1500736, 77597064, -24389580, 19571400, 33507180, -40755672, -42195362, -29500152, -51301172, 67788832, 106020920, -107836056, -270311688] := by
  rw [Id_trunc_mul, Id_n36, Id_n37]; rfl

theorem Id_n39 : Id_trunc 29 72358 =
    [72358, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n40 : Id_trunc 29 (72358 * E411z) =
    [72358, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17365920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 156293280, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n39, Id_trunc_E411z]; rfl

theorem Id_n41 : Id_trunc 29 ((72358 * E411z) * (Fz ^ 2)) =
    [0, 0, 72358, -289432, 144716, 578864, -361790, -289432, -723580, 578864, 651222, 0, 1013012, 15918760, -69029532, 33863544, 136611904, -85961304, -67292940, -169317720, 136756620, 153688392, -795938, 240517992, -188564948, -519819872, 105642680, 695505096, -570470472] := by
  rw [Id_trunc_mul, Id_n40, Id_n37]; rfl

theorem Id_n42 : Id_trunc 29 (((262 * E4z) * (Fz ^ 2)) + ((72358 * E411z) * (Fz ^ 2))) =
    [0, 0, 72620, -227600, 459640, 203680, -1180540, -2994320, 3612520, -299360, 10840140, 0, -9107000, 6607280, -69656760, 6256080, 138112640, -8364240, -91682520, -149746320, 170263800, 112932720, -42991300, 211017840, -239866120, -452031040, 211663600, 587669040, -840782160] := by
  rw [Id_trunc_add, Id_n38, Id_n41]; rfl

theorem Id_n43 : Id_trunc 29 323 =
    [323, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n44 : Id_trunc 29 (Hz ^ 2) =
    [0, 0, 100, 80, 296, -928, -980, -3760, 3320, 2144, 18756, 0, 4760, -43760, -13032, -42768, 37504, 32400, -12360, -5040, 176040, 105552, -133100, 423120, -645848, -604736, 169040, 337680, -693360] := by
  rw [Id_trunc_sq, Id_trunc_Hz]; rfl

theorem Id_n45 : Id_trunc 29 (323 * (Hz ^ 2)) =
    [0, 0, 32300, 25840, 95608, -299744, -316540, -1214480, 1072360, 692512, 6058188, 0, 1537480, -14134480, -4209336, -13814064, 12113792, 10465200, -3992280, -1627920, 56860920, 34093296, -42991300, 136667760, -208608904, -195329728, 54599920, 109070640, -223955280] := by
  rw [Id_trunc_mul, Id_n43, Id_n44]; rfl

theorem Id_n46 : Id_trunc 29 ((((262 * E4z) * (Fz ^ 2)) + ((72358 * E411z) * (Fz ^ 2))) - (323 * (Hz ^ 2))) =
    [0, 0, 40320, -253440, 364032, 503424, -864000, -1779840, 2540160, -991872, 4781952, 0, -10644480, 20741760, -65447424, 20070144, 125998848, -18829440, -87690240, -148118400, 113402880, 78839424, 0, 74350080, -31257216, -256701312, 157063680, 478598400, -616826880] := by
  rw [Id_trunc_sub, Id_n42, Id_n45]; rfl

theorem Id_n47 : Id_trunc 29 1152 =
    [1152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n48 : Id_trunc 29 (1152 * (Fz ^ 2)) =
    [0, 0, 1152, -4608, 2304, 9216, -5760, -4608, -11520, 9216, 10368, 0, 16128, -23040, 6912, -13824, -36864, 13824, 34560, 69120, -34560, -41472, -12672, -41472, 39168, 18432, 23040, 13824, 41472] := by
  rw [Id_trunc_mul, Id_n47, Id_n37]; rfl

theorem Id_n49 : Id_trunc 29 ((1152 * (Fz ^ 2)) * Hz) =
    [0, 0, 0, -11520, 41472, -20736, 23040, -207360, 0, 177408, 870912, 0, -2096640, 622080, -1741824, 71424, 7216128, 2903040, -9146880, -3732480, 2280960, -308736, 0, -2177280, 17086464, -11757312, 7879680, 5725440, -29445120] := by
  rw [Id_trunc_mul, Id_n48, Id_trunc_Hz]; rfl

def Id_G4zL : List ℤ :=
  [0, 0, 40320, -241920, 322560, 524160, -887040, -1572480, 2540160, -1169280, 3911040, 0, -8547840, 20119680, -63705600, 19998720, 118782720, -21732480, -78543360, -144385920, 111121920, 79148160, 0, 76527360, -48343680, -244944000, 149184000, 472872960, -587381760]

theorem Id_G4z_root : Id_trunc 29 (((((262 * E4z) * (Fz ^ 2)) + ((72358 * E411z) * (Fz ^ 2))) - (323 * (Hz ^ 2))) - ((1152 * (Fz ^ 2)) * Hz)) =
    Id_G4zL := by
  rw [Id_trunc_sub, Id_n46, Id_n49]; rfl

theorem Id_trunc_G4z : Id_trunc 29 G4z = Id_G4zL := by
  rw [G4z]; exact Id_G4z_root

theorem Id_isQ_G4z : IsQ 8 G4z := by
  unfold G4z
  exact (IsQ.sub (IsQ.sub (IsQ.add (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (262) (by norm_num) IsQ_E4z) (IsQ.cast (IsQ.pow IsQ_Fz 2) (by norm_num) : IsQ 4 _)) (by norm_num) : IsQ 8 _) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (72358) (by norm_num) IsQ_E411z) (IsQ.cast (IsQ.pow IsQ_Fz 2) (by norm_num) : IsQ 4 _)) (by norm_num) : IsQ 8 _)) (Id_isQ_cmul _ (323) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Hz 2) (by norm_num) : IsQ 8 _))) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (1152) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Fz 2) (by norm_num) : IsQ 4 _)) IsQ_Hz) (by norm_num) : IsQ 8 _))

theorem Id_n51 : Id_trunc 29 121 =
    [121, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n52 : Id_trunc 29 (Hz ^ 3) =
    [0, 0, 0, -1000, -1200, -4680, 12176, 17328, 82944, -45848, -48624, -622080, -91568, -382608, 2412384, 1107896, 3734496, -4706976, -2895440, -11784864, 2646192, -1758256, 14929920, 1036344, 4897728, 25728648, 18511584, 26988008, -46190304] := by
  rw [Id_trunc_pow_succ (n := 2), Id_n44, Id_trunc_Hz]; rfl

theorem Id_n53 : Id_trunc 29 (121 * (Hz ^ 3)) =
    [0, 0, 0, -121000, -145200, -566280, 1473296, 2096688, 10036224, -5547608, -5883504, -75271680, -11079728, -46295568, 291898464, 134055416, 451874016, -569544096, -350348240, -1425968544, 320189232, -212748976, 1806520320, 125397624, 592625088, 3113166408, 2239901664, 3265548968, -5589026784] := by
  rw [Id_trunc_mul, Id_n51, Id_n52]; rfl

theorem Id_n54 : Id_trunc 29 9922 =
    [9922, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n55 : Id_trunc 29 (9922 * (Fz ^ 2)) =
    [0, 0, 9922, -39688, 19844, 79376, -49610, -39688, -99220, 79376, 89298, 0, 138908, -198440, 59532, -119064, -317504, 119064, 297660, 595320, -297660, -357192, -109142, -357192, 337348, 158752, 198440, 119064, 357192] := by
  rw [Id_trunc_mul, Id_n54, Id_n37]; rfl

theorem Id_n56 : Id_trunc 29 ((9922 * (Fz ^ 2)) * (Hz ^ 2)) =
    [0, 0, 0, 0, 992200, -3175040, 1746272, -11430144, 34369808, -1270016, 61278272, -228602880, -60206696, -90171136, 638024288, 831225472, 2143152, -1621810432, -3268703680, 180342272, 731568904, 11364103168, 5486469120, -13886989952, -12319869584, 11113910016, -18047086112, 7481664256, 54295327152] := by
  rw [Id_trunc_mul, Id_n55, Id_n44]; rfl

theorem Id_n57 : Id_trunc 29 ((121 * (Hz ^ 3)) + ((9922 * (Fz ^ 2)) * (Hz ^ 2))) =
    [0, 0, 0, -121000, 847000, -3741320, 3219568, -9333456, 44406032, -6817624, 55394768, -303874560, -71286424, -136466704, 929922752, 965280888, 454017168, -2191354528, -3619051920, -1245626272, 1051758136, 11151354192, 7292989440, -13761592328, -11727244496, 14227076424, -15807184448, 10747213224, 48706300368] := by
  rw [Id_trunc_add, Id_n53, Id_n56]; rfl

theorem Id_n58 : Id_trunc 29 23232 =
    [23232, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n59 : Id_trunc 29 (Fz ^ 3) =
    [0, 0, 0, 1, -6, 9, 10, -30, 0, 11, 42, 0, -70, 18, -60, 85, 36, -60, 158, -60, -66, -362, 0, 501, 72, 255, -348, -329, -108] := by
  rw [Id_trunc_pow_succ (n := 2), Id_n37, Id_trunc_Fz]; rfl

theorem Id_n60 : Id_trunc 29 (Fz ^ 4) =
    [0, 0, 0, 0, 1, -8, 20, 0, -70, 64, 56, 0, -125, -160, 308, -8, 174, -160, -520, 560, -455, 112, 0, 1000, 1462, -2976, -860, -1040, 1590] := by
  rw [Id_trunc_pow_succ (n := 3), Id_n59, Id_trunc_Fz]; rfl

theorem Id_n61 : Id_trunc 29 (23232 * (Fz ^ 4)) =
    [0, 0, 0, 0, 23232, -185856, 464640, 0, -1626240, 1486848, 1300992, 0, -2904000, -3717120, 7155456, -185856, 4042368, -3717120, -12080640, 13009920, -10570560, 2601984, 0, 23232000, 33965184, -69138432, -19979520, -24161280, 36938880] := by
  rw [Id_trunc_mul, Id_n58, Id_n60]; rfl

theorem Id_n62 : Id_trunc 29 ((23232 * (Fz ^ 4)) * Hz) =
    [0, 0, 0, 0, 0, -232320, 1765632, -4228224, 1951488, 975744, 11058432, 0, -41074176, -35266176, 37728768, 342811392, -284917248, -338861952, 256945920, -595529088, 652168704, 1649332608, 0, -3019602432, -2164571904, 2601008256, 2398099968, -353405184, 2674839552] := by
  rw [Id_trunc_mul, Id_n61, Id_trunc_Hz]; rfl

theorem Id_n63 : Id_trunc 29 (((121 * (Hz ^ 3)) + ((9922 * (Fz ^ 2)) * (Hz ^ 2))) - ((23232 * (Fz ^ 4)) * Hz)) =
    [0, 0, 0, -121000, 847000, -3509000, 1453936, -5105232, 42454544, -7793368, 44336336, -303874560, -30212248, -101200528, 892193984, 622469496, 738934416, -1852492576, -3875997840, -650097184, 399589432, 9502021584, 7292989440, -10741989896, -9562672592, 11626068168, -18205284416, 11100618408, 46031460816] := by
  rw [Id_trunc_sub, Id_n57, Id_n62]; rfl

theorem Id_n64 : Id_trunc 29 243936 =
    [243936, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n65 : Id_trunc 29 (Fz ^ 5) =
    [0, 0, 0, 0, 0, 1, -10, 35, -30, -105, 238, 0, -260, -165, 140, 1054, -780, -495, -350, -415, 3212, -1925, 0, 220, -170, 1001, -11220, 9230, 8680] := by
  rw [Id_trunc_pow_succ (n := 4), Id_n60, Id_trunc_Fz]; rfl

theorem Id_n66 : Id_trunc 29 (Fz ^ 6) =
    [0, 0, 0, 0, 0, 0, 1, -12, 54, -88, -99, 540, -418, -648, 594, 836, 1056, -4116, -65, 3456, 462, 5444, -12960, 264, 7478, -2112, 7194, -24772, 43956] := by
  rw [Id_trunc_pow_succ (n := 5), Id_n65, Id_trunc_Fz]; rfl

theorem Id_n67 : Id_trunc 29 (243936 * (Fz ^ 6)) =
    [0, 0, 0, 0, 0, 0, 243936, -2927232, 13172544, -21466368, -24149664, 131725440, -101965248, -158070528, 144897984, 203930496, 257596416, -1004040576, -15855840, 843042816, 112698432, 1327987584, -3161410560, 64399104, 1824153408, -515192832, 1754875584, -6042782592, 10722450816] := by
  rw [Id_trunc_mul, Id_n64, Id_n66]; rfl

theorem Id_n68 : Id_trunc 29 ((((121 * (Hz ^ 3)) + ((9922 * (Fz ^ 2)) * (Hz ^ 2))) - ((23232 * (Fz ^ 4)) * Hz)) - (243936 * (Fz ^ 6))) =
    [0, 0, 0, -121000, 847000, -3509000, 1210000, -2178000, 29282000, 13673000, 68486000, -435600000, 71753000, 56870000, 747296000, 418539000, 481338000, -848452000, -3860142000, -1493140000, 286891000, 8174034000, 10454400000, -10806389000, -11386826000, 12141261000, -19960160000, 17143401000, 35309010000] := by
  rw [Id_trunc_sub, Id_n63, Id_n67]; rfl

theorem Id_n69 : Id_trunc 29 100 =
    [100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n70 : Id_trunc 29 (100 * E4z) =
    [100, 24000, 216000, 672000, 1752000, 3024000, 6048000, 8256000, 14040000, 18168000, 27216000, 31968000, 49056000, 52752000, 74304000, 84672000, 112344000, 117936000, 163512000, 164640000, 220752000, 231168000, 287712000, 292032000, 393120000, 378024000, 474768000, 490560000, 602688000] := by
  rw [Id_trunc_mul, Id_n69, Id_trunc_E4z]; rfl

theorem Id_n71 : Id_trunc 29 ((100 * E4z) * (Fz ^ 2)) =
    [0, 0, 100, 23600, 120200, -143200, -312500, -1032400, 1655000, -335200, 3888900, 0, -3862600, -3554000, -239400, -10537200, 572800, 29617200, -9309000, 7470000, 12789000, -15555600, -16105100, -11259600, -19580600, 25873600, 40466000, -41158800, -103172400] := by
  rw [Id_trunc_mul, Id_n70, Id_n37]; rfl

theorem Id_n72 : Id_trunc 29 (((100 * E4z) * (Fz ^ 2)) * Hz) =
    [0, 0, 0, -1000, -236400, -1297800, 626000, 3246000, 20736000, -8576600, -1412400, -155520000, 18394000, -60138000, 537688800, 81414200, 630626400, -992484000, -1051370000, -922308000, -346266000, 406629200, 3732480000, 2693763000, -3938644800, 9980099400, -6896196000, -11636479000, 3888324000] := by
  rw [Id_trunc_mul, Id_n71, Id_trunc_Hz]; rfl

theorem Id_n73 : Id_trunc 29 (((((121 * (Hz ^ 3)) + ((9922 * (Fz ^ 2)) * (Hz ^ 2))) - ((23232 * (Fz ^ 4)) * Hz)) - (243936 * (Fz ^ 6))) - (((100 * E4z) * (Fz ^ 2)) * Hz)) =
    [0, 0, 0, -120000, 1083400, -2211200, 584000, -5424000, 8546000, 22249600, 69898400, -280080000, 53359000, 117008000, 209607200, 337124800, -149288400, 144032000, -2808772000, -570832000, 633157000, 7767404800, 6721920000, -13500152000, -7448181200, 2161161600, -13063964000, 28779880000, 31420686000] := by
  rw [Id_trunc_sub, Id_n68, Id_n72]; rfl

theorem Id_n74 : Id_trunc 29 3400 =
    [3400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n75 : Id_trunc 29 (3400 * E4z) =
    [3400, 816000, 7344000, 22848000, 59568000, 102816000, 205632000, 280704000, 477360000, 617712000, 925344000, 1086912000, 1667904000, 1793568000, 2526336000, 2878848000, 3819696000, 4009824000, 5559408000, 5597760000, 7505568000, 7859712000, 9782208000, 9929088000, 13366080000, 12852816000, 16142112000, 16679040000, 20491392000] := by
  rw [Id_trunc_mul, Id_n74, Id_trunc_E4z]; rfl

theorem Id_n76 : Id_trunc 29 ((3400 * E4z) * (Fz ^ 4)) =
    [0, 0, 0, 0, 3400, 788800, 884000, -19584000, 23426000, 26329600, 112798400, -391680000, 47719000, 205088000, 5127200, 1527524800, -1300928400, -2043808000, 182648000, 1849328000, -2780843000, 4532444800, 9400320000, -9292472000, -5002821200, -10226438400, 894676000, 5280880000, 9495486000] := by
  rw [Id_trunc_mul, Id_n75, Id_n60]; rfl

def Id_G6zL : List ℤ :=
  [0, 0, 0, -120000, 1080000, -3000000, -300000, 14160000, -14880000, -4080000, -42900000, 111600000, 5640000, -88080000, 204480000, -1190400000, 1151640000, 2187840000, -2991420000, -2420160000, 3414000000, 3234960000, -2678400000, -4207680000, -2445360000, 12387600000, -13958640000, 23499000000, 21925200000]

theorem Id_G6z_root : Id_trunc 29 ((((((121 * (Hz ^ 3)) + ((9922 * (Fz ^ 2)) * (Hz ^ 2))) - ((23232 * (Fz ^ 4)) * Hz)) - (243936 * (Fz ^ 6))) - (((100 * E4z) * (Fz ^ 2)) * Hz)) - ((3400 * E4z) * (Fz ^ 4))) =
    Id_G6zL := by
  rw [Id_trunc_sub, Id_n73, Id_n76]; rfl

theorem Id_trunc_G6z : Id_trunc 29 G6z = Id_G6zL := by
  rw [G6z]; exact Id_G6z_root

theorem Id_isQ_G6z : IsQ 12 G6z := by
  unfold G6z
  exact (IsQ.sub (IsQ.sub (IsQ.sub (IsQ.sub (IsQ.add (Id_isQ_cmul _ (121) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Hz 3) (by norm_num) : IsQ 12 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (9922) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Fz 2) (by norm_num) : IsQ 4 _)) (IsQ.cast (IsQ.pow IsQ_Hz 2) (by norm_num) : IsQ 8 _)) (by norm_num) : IsQ 12 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (23232) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Fz 4) (by norm_num) : IsQ 8 _)) IsQ_Hz) (by norm_num) : IsQ 12 _)) (Id_isQ_cmul _ (243936) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Fz 6) (by norm_num) : IsQ 12 _))) (IsQ.cast (IsQ.mul (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (100) (by norm_num) IsQ_E4z) (IsQ.cast (IsQ.pow IsQ_Fz 2) (by norm_num) : IsQ 4 _)) (by norm_num) : IsQ 8 _) IsQ_Hz) (by norm_num) : IsQ 12 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (3400) (by norm_num) IsQ_E4z) (IsQ.cast (IsQ.pow IsQ_Fz 4) (by norm_num) : IsQ 8 _)) (by norm_num) : IsQ 12 _))

theorem Id_n78 : Id_trunc 29 61 =
    [61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n79 : Id_trunc 29 (61 * (Hz ^ 2)) =
    [0, 0, 6100, 4880, 18056, -56608, -59780, -229360, 202520, 130784, 1144116, 0, 290360, -2669360, -794952, -2608848, 2287744, 1976400, -753960, -307440, 10738440, 6438672, -8119100, 25810320, -39396728, -36888896, 10311440, 20598480, -42294960] := by
  rw [Id_trunc_mul, Id_n78, Id_n44]; rfl

theorem Id_n80 : Id_trunc 29 1728 =
    [1728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n81 : Id_trunc 29 (1728 * (Fz ^ 2)) =
    [0, 0, 1728, -6912, 3456, 13824, -8640, -6912, -17280, 13824, 15552, 0, 24192, -34560, 10368, -20736, -55296, 20736, 51840, 103680, -51840, -62208, -19008, -62208, 58752, 27648, 34560, 20736, 62208] := by
  rw [Id_trunc_mul, Id_n80, Id_n37]; rfl

theorem Id_n82 : Id_trunc 29 ((1728 * (Fz ^ 2)) * Hz) =
    [0, 0, 0, -17280, 62208, -31104, 34560, -311040, 0, 266112, 1306368, 0, -3144960, 933120, -2612736, 107136, 10824192, 4354560, -13720320, -5598720, 3421440, -463104, 0, -3265920, 25629696, -17635968, 11819520, 8588160, -44167680] := by
  rw [Id_trunc_mul, Id_n81, Id_trunc_Hz]; rfl

theorem Id_n83 : Id_trunc 29 ((61 * (Hz ^ 2)) + ((1728 * (Fz ^ 2)) * Hz)) =
    [0, 0, 6100, -12400, 80264, -87712, -25220, -540400, 202520, 396896, 2450484, 0, -2854600, -1736240, -3407688, -2501712, 13111936, 6330960, -14474280, -5906160, 14159880, 5975568, -8119100, 22544400, -13767032, -54524864, 22130960, 29186640, -86462640] := by
  rw [Id_trunc_add, Id_n79, Id_n82]; rfl

theorem Id_n84 : Id_trunc 29 8064 =
    [8064, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n85 : Id_trunc 29 (8064 * (Fz ^ 4)) =
    [0, 0, 0, 0, 8064, -64512, 161280, 0, -564480, 516096, 451584, 0, -1008000, -1290240, 2483712, -64512, 1403136, -1290240, -4193280, 4515840, -3669120, 903168, 0, 8064000, 11789568, -23998464, -6935040, -8386560, 12821760] := by
  rw [Id_trunc_mul, Id_n84, Id_n60]; rfl

theorem Id_n86 : Id_trunc 29 (((61 * (Hz ^ 2)) + ((1728 * (Fz ^ 2)) * Hz)) - (8064 * (Fz ^ 4))) =
    [0, 0, 6100, -12400, 72200, -23200, -186500, -540400, 767000, -119200, 1998900, 0, -1846600, -446000, -5891400, -2437200, 11708800, 7621200, -10281000, -10422000, 17829000, 5072400, -8119100, 14480400, -25556600, -30526400, 29066000, 37573200, -99284400] := by
  rw [Id_trunc_sub, Id_n83, Id_n85]; rfl

theorem Id_n87 : Id_trunc 29 50 =
    [50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n88 : Id_trunc 29 (50 * E4z) =
    [50, 12000, 108000, 336000, 876000, 1512000, 3024000, 4128000, 7020000, 9084000, 13608000, 15984000, 24528000, 26376000, 37152000, 42336000, 56172000, 58968000, 81756000, 82320000, 110376000, 115584000, 143856000, 146016000, 196560000, 189012000, 237384000, 245280000, 301344000] := by
  rw [Id_trunc_mul, Id_n87, Id_trunc_E4z]; rfl

theorem Id_n89 : Id_trunc 29 ((50 * E4z) * (Fz ^ 2)) =
    [0, 0, 50, 11800, 60100, -71600, -156250, -516200, 827500, -167600, 1944450, 0, -1931300, -1777000, -119700, -5268600, 286400, 14808600, -4654500, 3735000, 6394500, -7777800, -8052550, -5629800, -9790300, 12936800, 20233000, -20579400, -51586200] := by
  rw [Id_trunc_mul, Id_n88, Id_n37]; rfl

theorem Id_n90 : Id_trunc 29 ((((61 * (Hz ^ 2)) + ((1728 * (Fz ^ 2)) * Hz)) - (8064 * (Fz ^ 4))) - ((50 * E4z) * (Fz ^ 2))) =
    [0, 0, 6050, -24200, 12100, 48400, -30250, -24200, -60500, 48400, 54450, 0, 84700, 1331000, -5771700, 2831400, 11422400, -7187400, -5626500, -14157000, 11434500, 12850200, -66550, 20110200, -15766300, -43463200, 8833000, 58152600, -47698200] := by
  rw [Id_trunc_sub, Id_n86, Id_n89]; rfl

theorem Id_n91 : Id_trunc 29 6050 =
    [6050, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n92 : Id_trunc 29 (6050 * E411z) =
    [6050, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1452000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13068000, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n91, Id_trunc_E411z]; rfl

theorem Id_n93 : Id_trunc 29 ((6050 * E411z) * (Fz ^ 2)) =
    [0, 0, 6050, -24200, 12100, 48400, -30250, -24200, -60500, 48400, 54450, 0, 84700, 1331000, -5771700, 2831400, 11422400, -7187400, -5626500, -14157000, 11434500, 12850200, -66550, 20110200, -15766300, -43463200, 8833000, 58152600, -47698200] := by
  rw [Id_trunc_mul, Id_n92, Id_n37]; rfl

def Id_R5eL : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem Id_R5e_root : Id_trunc 29 (((((61 * (Hz ^ 2)) + ((1728 * (Fz ^ 2)) * Hz)) - (8064 * (Fz ^ 4))) - ((50 * E4z) * (Fz ^ 2))) - ((6050 * E411z) * (Fz ^ 2))) =
    Id_R5eL := by
  rw [Id_trunc_sub, Id_n90, Id_n93]; rfl

theorem Id_trunc_R5e : Id_trunc 29 R5e = Id_R5eL := by
  rw [R5e]; exact Id_R5e_root

theorem Id_isQ_R5e : IsQ 8 R5e := by
  unfold R5e
  exact (IsQ.sub (IsQ.sub (IsQ.sub (IsQ.add (Id_isQ_cmul _ (61) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Hz 2) (by norm_num) : IsQ 8 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (1728) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Fz 2) (by norm_num) : IsQ 4 _)) IsQ_Hz) (by norm_num) : IsQ 8 _)) (Id_isQ_cmul _ (8064) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Fz 4) (by norm_num) : IsQ 8 _))) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (50) (by norm_num) IsQ_E4z) (IsQ.cast (IsQ.pow IsQ_Fz 2) (by norm_num) : IsQ 4 _)) (by norm_num) : IsQ 8 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (6050) (by norm_num) IsQ_E411z) (IsQ.cast (IsQ.pow IsQ_Fz 2) (by norm_num) : IsQ 4 _)) (by norm_num) : IsQ 8 _))

theorem Id_n95 : Id_trunc 29 40320 =
    [40320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n96 : Id_trunc 29 (40320 ^ 2) =
    [1625702400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_sq, Id_n95]; rfl

theorem Id_n97 : Id_trunc 29 (40320 ^ 3) =
    [65548320768000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_pow_succ (n := 2), Id_n96, Id_n95]; rfl

theorem Id_n98 : Id_trunc 29 (G6z ^ 2) =
    [0, 0, 0, 0, 0, 0, 14400000000, -259200000000, 1886400000000, -6408000000000, 4953600000000, 35956800000000, -116031600000000, 82267200000000, 114465600000000, 78148800000000, -504669600000000, -1433635200000000, 5706331200000000, -6833116800000000, 7249654800000000, -1961092800000000, -46806724800000000, 85777214400000000, 23142117600000000, -23843376000000000, -378044078400000000, 218626617600000000, 1037853208800000000] := by
  rw [Id_trunc_sq, Id_trunc_G6z]; rfl

theorem Id_n99 : Id_trunc 29 ((40320 ^ 3) * (G6z ^ 2)) =
    [0, 0, 0, 0, 0, 0, 943895819059200000000000, -16990124743065600000000000, 123650352296755200000000000, -420033639481344000000000000, 324700161756364800000000000, 2356907860190822400000000000, -7605676536024268800000000000, 5392476814285209600000000000, 7503027865701580800000000000, 5122522610034278400000000000, -33080244822658252800000000000, -93972379953895833600000000000, 374040427906046361600000000000, -447899331851609702400000000000, 475202698287670886400000000000, -128546339910215270400000000000, -3068102211289900646400000000000, 5622552364076708659200000000000, 1516926947695578316800000000000, -1562893258240032768000000000000, -24780154515406140211200000000000, 14330607658867674316800000000000, 68029535040520480358400000000000] := by
  rw [Id_trunc_mul, Id_n97, Id_n98]; rfl

theorem Id_n100 : Id_trunc 29 60000 =
    [60000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n101 : Id_trunc 29 (60000 ^ 2) =
    [3600000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_sq, Id_n100]; rfl

theorem Id_n102 : Id_trunc 29 4 =
    [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n103 : Id_trunc 29 (G4z ^ 2) =
    [0, 0, 0, 0, 1625702400, -19508428800, 84536524800, -113799168000, -221095526400, 640526745600, 668163686400, -3267661824000, 1658216448000, 2805962342400, -1425741004800, 3943954022400, -17195054284800, 18214369689600, 16297666560000, -131064127488000, 123389186457600, 423937666252800, -705814953984000, -149922275328000, 221160554496000, 101173963161600, 2373813253324800, -4062087312998400, 3050949191270400] := by
  rw [Id_trunc_sq, Id_trunc_G4z]; rfl

theorem Id_n104 : Id_trunc 29 (G4z ^ 3) =
    [0, 0, 0, 0, 0, 0, 65548320768000, -1179869773824000, 8652378341376000, -30479969157120000, 34216223440896000, 101665445511168000, -299162535985152000, -286118420152320000, 2027606206316544000, -1676529400283136000, -3625936459923456000, 5766023584677888000, 1895788533252096000, -2305072248127488000, -5712142865006592000, -24548567159144448000, 89442781234200576000, -30858117419630592000, -393986047774556160000, 845046722698149888000, 93972694585835520000, -1953432644211965952000, 1015009716646969344000] := by
  rw [Id_trunc_pow_succ (n := 2), Id_n103, Id_trunc_G4z]; rfl

theorem Id_n105 : Id_trunc 29 (4 * (G4z ^ 3)) =
    [0, 0, 0, 0, 0, 0, 262193283072000, -4719479095296000, 34609513365504000, -121919876628480000, 136864893763584000, 406661782044672000, -1196650143940608000, -1144473680609280000, 8110424825266176000, -6706117601132544000, -14503745839693824000, 23064094338711552000, 7583154133008384000, -9220288992509952000, -22848571460026368000, -98194268636577792000, 357771124936802304000, -123432469678522368000, -1575944191098224640000, 3380186890792599552000, 375890778343342080000, -7813730576847863808000, 4060038866587877376000] := by
  rw [Id_trunc_mul, Id_n102, Id_n104]; rfl

theorem Id_n106 : Id_trunc 29 (4 * 40320) =
    [161280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n102, Id_n95]; rfl

theorem Id_n107 : Id_trunc 29 ((4 * 40320) * (G4z ^ 2)) =
    [0, 0, 0, 0, 262193283072000, -3146319396864000, 13634050719744000, -18353529815040000, -35658286497792000, 103304153530368000, 107761439342592000, -527008498974720000, 267437148733440000, 452545606582272000, -229943509254144000, 636080904732672000, -2773218355052544000, 2937613543538688000, 2628487662796800000, -21138022481264640000, 19900207991881728000, 68372666813251584000, -113833835778539520000, -24179464564899840000, 35668774229114880000, 16317336778702848000, 382848601496223744000, -655133441840381952000, 492057085568090112000] := by
  rw [Id_trunc_mul, Id_n106, Id_n103]; rfl

theorem Id_n108 : Id_trunc 29 (((4 * 40320) * (G4z ^ 2)) * (Fz ^ 4)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 262193283072000, -5243865661440000, 44048471556096000, -190352323510272000, 365497436602368000, 258522577108992000, -2572902686785536000, 2658115503783936000, 8690920753987584000, -22417001316089856000, -2550354064441344000, 60240479945490432000, -47211309129793536000, -19788775846576128000, -54396716052381696000, 59831982810464256000, 534548653409304576000, -1081306599238139904000, -367245479220609024000, 3988373052139241472000, -4331712796582477824000] := by
  rw [Id_trunc_mul, Id_n107, Id_n60]; rfl

theorem Id_n109 : Id_trunc 29 ((4 * (G4z ^ 3)) - (((4 * 40320) * (G4z ^ 2)) * (Fz ^ 4))) =
    [0, 0, 0, 0, 0, 0, 262193283072000, -4719479095296000, 34347320082432000, -116676010967040000, 92816422207488000, 597014105554944000, -1562147580542976000, -1402996257718272000, 10683327512051712000, -9364233104916480000, -23194666593681408000, 45481095654801408000, 10133508197449728000, -69460768938000384000, 24362737669767168000, -78405492790001664000, 412167840989184000000, -183264452488986624000, -2110492844507529216000, 4461493490030739456000, 743136257563951104000, -11802103628987105280000, 8391751663170355200000] := by
  rw [Id_trunc_sub, Id_n105, Id_n108]; rfl

theorem Id_n110 : Id_trunc 29 40 =
    [40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n111 : Id_trunc 29 (40 * (40320 ^ 2)) =
    [65028096000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n110, Id_n96]; rfl

theorem Id_n112 : Id_trunc 29 ((40 * (40320 ^ 2)) * G4z) =
    [0, 0, 2621932830720000, -15731596984320000, 20975462645760000, 34085126799360000, -57682522275840000, -102255380398080000, 165181768335360000, -76036052090880000, 254327484579840000, 0, -555849760112640000, 1308344482529280000, -4142653872537600000, 1300478684037120000, 7724214119301120000, -1413221795758080000, -5107525154242560000, -9389141466808320000, 7226046881464320000, 5146854146703360000, 0, 4976428512706560000, -3143697464033280000, -15928241946624000000, 9701151473664000000, 30750028238684160000, -38196317477928960000] := by
  rw [Id_trunc_mul, Id_n111, Id_trunc_G4z]; rfl

theorem Id_n113 : Id_trunc 29 (Fz ^ 7) =
    [0, 0, 0, 0, 0, 0, 0, 1, -14, 77, -182, 0, 924, -1547, -506, 3003, 0, -1729, -8386, 9373, 12012, -13077, 0, -29953, 32214, 37191, -42042, 7084, -65000] := by
  rw [Id_trunc_pow_succ (n := 6), Id_n66, Id_trunc_Fz]; rfl

theorem Id_n114 : Id_trunc 29 (Fz ^ 8) =
    [0, 0, 0, 0, 0, 0, 0, 0, 1, -16, 104, -320, 260, 1248, -3712, 1664, 6890, -7280, -5568, -4176, 33432, 2976, -69120, 25664, -5933, 113680, 416, -252960, 117988] := by
  rw [Id_trunc_pow_succ (n := 7), Id_n113, Id_trunc_Fz]; rfl

theorem Id_n115 : Id_trunc 29 (((40 * (40320 ^ 2)) * G4z) * (Fz ^ 8)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2621932830720000, -57682522275840000, 545362028789760000, -2776626867732480000, 7294217135063040000, -3164672926679040000, -39016982453944320000, 102902997807267840000, -7060865113128960000, -382508536808079360000, 480841505691402240000, 557572369982423040000, -1503972134894960640000, 175905473613004800000, 456866551887298560000, 2846011076231823360000, 1140732182459842560000, -20294260898943467520000, 24504133263462236160000] := by
  rw [Id_trunc_mul, Id_n112, Id_n114]; rfl

theorem Id_n116 : Id_trunc 29 (((4 * (G4z ^ 3)) - (((4 * 40320) * (G4z ^ 2)) * (Fz ^ 4))) - (((40 * (40320 ^ 2)) * G4z) * (Fz ^ 8))) =
    [0, 0, 0, 0, 0, 0, 262193283072000, -4719479095296000, 34347320082432000, -116676010967040000, 90194489376768000, 654696627830784000, -2107509609332736000, 1373630610014208000, 3389110376988672000, -6199560178237440000, 15822315860262912000, -57421902152466432000, 17194373310578688000, 313047767870078976000, -456478768021635072000, -635977862772424704000, 1916139975884144640000, -359169926101991424000, -2567359396394827776000, 1615482413798916096000, -397595924895891456000, 8492157269956362240000, -16112381600291880960000] := by
  rw [Id_trunc_sub, Id_n109, Id_n115]; rfl

theorem Id_n117 : Id_trunc 29 79 =
    [79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n118 : Id_trunc 29 (79 * (40320 ^ 3)) =
    [5178317340672000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n117, Id_n97]; rfl

theorem Id_n119 : Id_trunc 29 (Fz ^ 9) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -18, 135, -510, 765, 1242, -7038, 8280, 9180, -27710, 3519, 20178, 50694, -71280, -144585, 231012, 30429, 55674, -279565, -508860] := by
  rw [Id_trunc_pow_succ (n := 8), Id_n114, Id_trunc_Fz]; rfl

theorem Id_n120 : Id_trunc 29 (Fz ^ 10) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -20, 170, -760, 1615, 476, -11210, 22440, 1615, -64600, 60002, 51660, -9120, -216580, -68780, 771228, -389045, -468160, -329100] := by
  rw [Id_trunc_pow_succ (n := 9), Id_n119, Id_trunc_Fz]; rfl

theorem Id_n121 : Id_trunc 29 (Fz ^ 11) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -22, 209, -1078, 2926, -1672, -15169, 47234, -31350, -107426, 218680, -288, -234223, -241604, 429594, 1380434, -2378629, -757680] := by
  rw [Id_trunc_pow_succ (n := 10), Id_n120, Id_trunc_Fz]; rfl

theorem Id_n122 : Id_trunc 29 (Fz ^ 12) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370968, -577162, 395808, 1252488, 871216, -6760782] := by
  rw [Id_trunc_pow_succ (n := 11), Id_n121, Id_trunc_Fz]; rfl

theorem Id_n123 : Id_trunc 29 ((79 * (40320 ^ 3)) * (Fz ^ 12)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5178317340672000, -124279616176128000, 1304935969849344000, -7622483125469184000, 25011272755445760000, -31318463276384256000, -86705745552211968000, 437464248939970560000, -588479517545988096000, -600270546130698240000, 2768390590131339264000, -1920990027234410496000, -2988727992976932864000, 2049619429976702976000, 6485780329383591936000, 4511432920270897152000, -35009474667103125504000] := by
  rw [Id_trunc_mul, Id_n118, Id_n122]; rfl

theorem Id_n124 : Id_trunc 29 ((((4 * (G4z ^ 3)) - (((4 * 40320) * (G4z ^ 2)) * (Fz ^ 4))) - (((40 * (40320 ^ 2)) * G4z) * (Fz ^ 8))) - ((79 * (40320 ^ 3)) * (Fz ^ 12))) =
    [0, 0, 0, 0, 0, 0, 262193283072000, -4719479095296000, 34347320082432000, -116676010967040000, 90194489376768000, 654696627830784000, -2112687926673408000, 1497910226190336000, 2084174407139328000, 1422922947231744000, -9188956895182848000, -26103438876082176000, 103900118862790656000, -124416481069891584000, 132000749524353024000, -35707316641726464000, -852250614247194624000, 1561820101132419072000, 421368596582105088000, -434137016177786880000, -6883376254279483392000, 3980724349685465088000, 18897093066811244544000] := by
  rw [Id_trunc_sub, Id_n116, Id_n123]; rfl

theorem Id_n125 : Id_trunc 29 ((60000 ^ 2) * ((((4 * (G4z ^ 3)) - (((4 * 40320) * (G4z ^ 2)) * (Fz ^ 4))) - (((40 * (40320 ^ 2)) * G4z) * (Fz ^ 8))) - ((79 * (40320 ^ 3)) * (Fz ^ 12)))) =
    [0, 0, 0, 0, 0, 0, 943895819059200000000000, -16990124743065600000000000, 123650352296755200000000000, -420033639481344000000000000, 324700161756364800000000000, 2356907860190822400000000000, -7605676536024268800000000000, 5392476814285209600000000000, 7503027865701580800000000000, 5122522610034278400000000000, -33080244822658252800000000000, -93972379953895833600000000000, 374040427906046361600000000000, -447899331851609702400000000000, 475202698287670886400000000000, -128546339910215270400000000000, -3068102211289900646400000000000, 5622552364076708659200000000000, 1516926947695578316800000000000, -1562893258240032768000000000000, -24780154515406140211200000000000, 14330607658867674316800000000000, 68029535040520480358400000000000] := by
  rw [Id_trunc_mul, Id_n101, Id_n124]; rfl

def Id_I1eL : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem Id_I1e_root : Id_trunc 29 (((40320 ^ 3) * (G6z ^ 2)) - ((60000 ^ 2) * ((((4 * (G4z ^ 3)) - (((4 * 40320) * (G4z ^ 2)) * (Fz ^ 4))) - (((40 * (40320 ^ 2)) * G4z) * (Fz ^ 8))) - ((79 * (40320 ^ 3)) * (Fz ^ 12))))) =
    Id_I1eL := by
  rw [Id_trunc_sub, Id_n99, Id_n125]; rfl

theorem Id_trunc_I1e : Id_trunc 29 I1e = Id_I1eL := by
  rw [I1e]; exact Id_I1e_root

theorem Id_isQ_I1e : IsQ 24 I1e := by
  unfold I1e
  exact (IsQ.sub (Id_isQ_cmul _ (65548320768000) (by norm_num) (IsQ.cast (IsQ.pow Id_isQ_G6z 2) (by norm_num) : IsQ 24 _)) (Id_isQ_cmul _ (3600000000) (by norm_num) (IsQ.sub (IsQ.sub (IsQ.sub (Id_isQ_cmul _ (4) (by norm_num) (IsQ.cast (IsQ.pow Id_isQ_G4z 3) (by norm_num) : IsQ 24 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (161280) (by norm_num) (IsQ.cast (IsQ.pow Id_isQ_G4z 2) (by norm_num) : IsQ 16 _)) (IsQ.cast (IsQ.pow IsQ_Fz 4) (by norm_num) : IsQ 8 _)) (by norm_num) : IsQ 24 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (65028096000) (by norm_num) Id_isQ_G4z) (IsQ.cast (IsQ.pow IsQ_Fz 8) (by norm_num) : IsQ 16 _)) (by norm_num) : IsQ 24 _)) (Id_isQ_cmul _ (5178317340672000) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Fz 12) (by norm_num) : IsQ 24 _)))))

theorem Id_n127 : Id_trunc 29 2 =
    [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n128 : Id_trunc 29 (2 * (40320 ^ 2)) =
    [3251404800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n127, Id_n96]; rfl

theorem Id_n129 : Id_trunc 29 ((2 * (40320 ^ 2)) * 60000) =
    [195084288000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n128, Id_n100]; rfl

theorem Id_n130 : Id_trunc 29 (((2 * (40320 ^ 2)) * 60000) * Dz) =
    [0, 195084288000000, -4682022912000000, 49161240576000000, -287164071936000000, 942257111040000000, -1179869773824000000, -3266491318272000000, 16480720650240000000, -22169963741184000000, -22614170664960000000, 104294401376256000000, -72365346127872000000, -112707606380544000000, 78395791638528000000, 237448791982080000000, 192574723719168000000, -1347239217364992000000, 532079129788416000000, 2079875529768960000000, -1387002467450880000000, -823155812204544000000, -2503065633030144000000, 3637009444110336000000, 4153141603860480000000, -4974498153676800000000, 2704982553133056000000, -14295597147095040000000, 4808275220496384000000] := by
  rw [Id_trunc_mul, Id_n129, Id_trunc_Dz]; rfl

theorem Id_n131 : Id_trunc 29 ((((2 * (40320 ^ 2)) * 60000) * Dz) * (Fz ^ 4)) =
    [0, 0, 0, 0, 0, 195084288000000, -6242697216000000, 90519109632000000, -774094454784000000, 4209138597888000000, -14120981102592000000, 21287597506560000000, 42000866869248000000, -300953409748992000000, 611728142893056000000, 42381671399424000000, -2761196480888832000000, 4919220435419136000000, 526821218058240000000, -11734497840070656000000, 8371244714950656000000, 10279089847369728000000, 9707144462991360000000, -64469248704774144000000, -11039167496060928000000, 223847602820481024000000, -161334443982716928000000, -212468984761614336000000, 110559191497703424000000] := by
  rw [Id_trunc_mul, Id_n130, Id_n60]; rfl

theorem Id_n132 : Id_trunc 29 1823 =
    [1823, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n133 : Id_trunc 29 (1823 * (40320 ^ 2)) =
    [2963655475200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n132, Id_n96]; rfl

theorem Id_n134 : Id_trunc 29 ((1823 * (40320 ^ 2)) * 60000) =
    [177819328512000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n133, Id_n100]; rfl

theorem Id_n135 : Id_trunc 29 (((1823 * (40320 ^ 2)) * 60000) * (Fz ^ 10)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 177819328512000000, -3556386570240000000, 30229285847040000000, -135142689669120000000, 287178215546880000000, 84642000371712000000, -1993354672619520000000, 3990265731809280000000, 287178215546880000000, -11487128621875200000000, 10669515349377024000000, 9186146510929920000000, -1621712276029440000000, -38512110169128960000000, -12230413415055360000000, 137139245089652736000000, -69179720660951040000000, -83247896836177920000000, -58520341013299200000000] := by
  rw [Id_trunc_mul, Id_n134, Id_n120]; rfl

theorem Id_n136 : Id_trunc 29 485 =
    [485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n137 : Id_trunc 29 (485 * 40320) =
    [19555200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n136, Id_n95]; rfl

theorem Id_n138 : Id_trunc 29 ((485 * 40320) * 60000) =
    [1173312000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n137, Id_n100]; rfl

theorem Id_n139 : Id_trunc 29 (((485 * 40320) * 60000) * G4z) =
    [0, 0, 47307939840000000, -283847639040000000, 378463518720000000, 615003217920000000, -1040774676480000000, -1845009653760000000, 2980400209920000000, -1371930255360000000, 4588870164480000000, 0, -10029283246080000000, 23606661980160000000, -74746544947200000000, 23464738160640000000, 139369190768640000000, -25498979573760000000, -92155866808320000000, -169409732567040000000, 130380682199040000000, 92865485905920000000, 0, 89790469816320000000, -56722219868160000000, -287395734528000000000, 175039377408000000000, 554827518443520000000, -689182067589120000000] := by
  rw [Id_trunc_mul, Id_n138, Id_trunc_G4z]; rfl

theorem Id_n140 : Id_trunc 29 ((((485 * 40320) * 60000) * G4z) * (Fz ^ 6)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 47307939840000000, -851542917120000000, 6339263938560000000, -23417430220800000000, 32311322910720000000, 64196874362880000000, -295721931939840000000, 186298667089920000000, 833329360281600000000, -1402160028917760000000, -858875647795200000000, 3118255546613760000000, -684167425966080000000, 1505527877468160000000, -10678348180684800000000, 826990096343040000000, 42544408761630720000000, -66080865759068160000000, 10457562025451520000000, 94429249857331200000000, -88814648941240320000000] := by
  rw [Id_trunc_mul, Id_n139, Id_n66]; rfl

theorem Id_n141 : Id_trunc 29 ((((1823 * (40320 ^ 2)) * 60000) * (Fz ^ 10)) - ((((485 * 40320) * 60000) * G4z) * (Fz ^ 6))) =
    [0, 0, 0, 0, 0, 0, 0, 0, -47307939840000000, 851542917120000000, -6161444610048000000, 19861043650560000000, -2082037063680000000, -199339564032000000000, 582900147486720000000, -101656666718208000000, -2826684032901120000000, 5392425760727040000000, 1146053863342080000000, -14605384168488960000000, 11353682775343104000000, 7680618633461760000000, 9056635904655360000000, -39339100265472000000000, -54774822176686080000000, 203220110848720896000000, -79637282686402560000000, -177677146693509120000000, 30294307927941120000000] := by
  rw [Id_trunc_sub, Id_n135, Id_n140]; rfl

theorem Id_n142 : Id_trunc 29 105 =
    [105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n143 : Id_trunc 29 (105 * (40320 ^ 2)) =
    [170698752000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n142, Id_n96]; rfl

theorem Id_n144 : Id_trunc 29 ((105 * (40320 ^ 2)) * G6z) =
    [0, 0, 0, -20483850240000000, 184354652160000000, -512096256000000000, -51209625600000000, 2417094328320000000, -2539997429760000000, -696450908160000000, -7322976460800000000, 19049980723200000000, 962740961280000000, -15035146076160000000, 34904480808960000000, -203199794380800000000, 196583510753280000000, 373461557575680000000, -510631660707840000000, -413118291640320000000, 582765539328000000000, 552203634769920000000, -457199537356800000000, -718245724815360000000, -417419900190720000000, 2114547860275200000000, -2382722427617280000000, 4011249973248000000000, 3742604277350400000000] := by
  rw [Id_trunc_mul, Id_n143, Id_trunc_G6z]; rfl

theorem Id_n145 : Id_trunc 29 (((105 * (40320 ^ 2)) * G6z) * (Fz ^ 4)) =
    [0, 0, 0, 0, 0, 0, 0, -20483850240000000, 348225454080000000, -2396610478080000000, 7732653465600000000, -5981284270080000000, -37116736634880000000, 114463755141120000000, -71416943861760000000, -134886153830400000000, 11962568540160000000, 408017812930560000000, 645517814538240000000, -3081016882298880000000, 3216435616235520000000, -1951947057070080000000, -2727465627156480000000, 26160928850165760000000, -37729162789355520000000, -30407804552724480000000, 77078669826170880000000, 48786877729013760000000, -79051827910164480000000] := by
  rw [Id_trunc_mul, Id_n144, Id_n60]; rfl

theorem Id_n146 : Id_trunc 29 (((((1823 * (40320 ^ 2)) * 60000) * (Fz ^ 10)) - ((((485 * 40320) * 60000) * G4z) * (Fz ^ 6))) - (((105 * (40320 ^ 2)) * G6z) * (Fz ^ 4))) =
    [0, 0, 0, 0, 0, 0, 0, 20483850240000000, -395533393920000000, 3248153395200000000, -13894098075648000000, 25842327920640000000, 35034699571200000000, -313803319173120000000, 654317091348480000000, 33229487112192000000, -2838646601441280000000, 4984407947796480000000, 500536048803840000000, -11524367286190080000000, 8137247159107584000000, 9632565690531840000000, 11784101531811840000000, -65500029115637760000000, -17045659387330560000000, 233627915401445376000000, -156715952512573440000000, -226464024422522880000000, 109346135838105600000000] := by
  rw [Id_trunc_sub, Id_n141, Id_n145]; rfl

theorem Id_n147 : Id_trunc 29 34 =
    [34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n148 : Id_trunc 29 (34 * 60000) =
    [2040000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n147, Id_n100]; rfl

theorem Id_n149 : Id_trunc 29 ((34 * 60000) * (G4z ^ 2)) =
    [0, 0, 0, 0, 3316432896000000, -39797194752000000, 172454510592000000, -232150302720000000, -451034873856000000, 1306674561024000000, 1363053920256000000, -6666030120960000000, 3382761553920000000, 5724163178496000000, -2908511649792000000, 8045666205696000000, -35077910740992000000, 37157314166784000000, 33247239782400000000, -267370820075520000000, 251713940373504000000, 864832839155712000000, -1439862506127360000000, -305841441669120000000, 451167531171840000000, 206394884849664000000, 4842579036782592000000, -8286658118516736000000, 6223936350191616000000] := by
  rw [Id_trunc_mul, Id_n148, Id_n103]; rfl

theorem Id_n150 : Id_trunc 29 (((34 * 60000) * (G4z ^ 2)) * (Fz ^ 2)) =
    [0, 0, 0, 0, 0, 0, 3316432896000000, -53062926336000000, 338276155392000000, -975031271424000000, 487515635712000000, 4211869777920000000, -7359164596224000000, -12217738788864000000, 44397087178752000000, -11620780867584000000, -80158183096320000000, 66680199806976000000, -21540231659520000000, 210487363043328000000, -204680289042432000000, -700271438856192000000, 1920612618731520000000, -607298559049728000000, -6273119050039296000000, 9734427000668160000000, 5059380888059904000000, -15378332503080960000000, 1070146566881280000000] := by
  rw [Id_trunc_mul, Id_n149, Id_n37]; rfl

theorem Id_n151 : Id_trunc 29 ((((((1823 * (40320 ^ 2)) * 60000) * (Fz ^ 10)) - ((((485 * 40320) * 60000) * G4z) * (Fz ^ 6))) - (((105 * (40320 ^ 2)) * G6z) * (Fz ^ 4))) - (((34 * 60000) * (G4z ^ 2)) * (Fz ^ 2))) =
    [0, 0, 0, 0, 0, 0, -3316432896000000, 73546776576000000, -733809549312000000, 4223184666624000000, -14381613711360000000, 21630458142720000000, 42393864167424000000, -301585580384256000000, 609920004169728000000, 44850267979776000000, -2758488418344960000000, 4917727747989504000000, 522076280463360000000, -11734854649233408000000, 8341927448150016000000, 10332837129388032000000, 9863488913080320000000, -64892730556588032000000, -10772540337291264000000, 223893488400777216000000, -161775333400633344000000, -211085691919441920000000, 108275989271224320000000] := by
  rw [Id_trunc_sub, Id_n146, Id_n150]; rfl

theorem Id_n152 : Id_trunc 29 (40320 * G4z) =
    [0, 0, 1625702400, -9754214400, 13005619200, 21134131200, -35765452800, -63402393600, 102419251200, -47145369600, 157693132800, 0, -344648908800, 811225497600, -2568609792000, 806348390400, 4789319270400, -876253593600, -3166868275200, -5821640294400, 4480435814400, 3191253811200, 0, 3085583155200, -1949217177600, -9876142080000, 6015098880000, 19066237747200, -23683232563200] := by
  rw [Id_trunc_mul, Id_n95, Id_trunc_G4z]; rfl

theorem Id_n153 : Id_trunc 29 ((40320 * G4z) * G6z) =
    [0, 0, 0, 0, 0, -195084288000000, 2926264320000000, -16972333056000000, 40284905472000000, 14046068736000000, -260632608768000000, 342860636160000000, 392997298176000000, -632170635264000000, -1808138723328000000, 2468596580352000000, 2708062543872000000, -1492687429632000000, -4744937594880000000, -356809162752000000, -29317266800640000000, 53747282018304000000, 156344450088960000000, -423481851813888000000, 266627158769664000000, 45885580296192000000, -440889417916416000000, 1383292842172416000000, -2283202226479104000000] := by
  rw [Id_trunc_mul, Id_n152, Id_trunc_G6z]; rfl

theorem Id_n154 : Id_trunc 29 (((((((1823 * (40320 ^ 2)) * 60000) * (Fz ^ 10)) - ((((485 * 40320) * 60000) * G4z) * (Fz ^ 6))) - (((105 * (40320 ^ 2)) * G6z) * (Fz ^ 4))) - (((34 * 60000) * (G4z ^ 2)) * (Fz ^ 2))) - ((40320 * G4z) * G6z)) =
    [0, 0, 0, 0, 0, 195084288000000, -6242697216000000, 90519109632000000, -774094454784000000, 4209138597888000000, -14120981102592000000, 21287597506560000000, 42000866869248000000, -300953409748992000000, 611728142893056000000, 42381671399424000000, -2761196480888832000000, 4919220435419136000000, 526821218058240000000, -11734497840070656000000, 8371244714950656000000, 10279089847369728000000, 9707144462991360000000, -64469248704774144000000, -11039167496060928000000, 223847602820481024000000, -161334443982716928000000, -212468984761614336000000, 110559191497703424000000] := by
  rw [Id_trunc_sub, Id_n151, Id_n153]; rfl

def Id_I2eL : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem Id_I2e_root : Id_trunc 29 (((((2 * (40320 ^ 2)) * 60000) * Dz) * (Fz ^ 4)) - (((((((1823 * (40320 ^ 2)) * 60000) * (Fz ^ 10)) - ((((485 * 40320) * 60000) * G4z) * (Fz ^ 6))) - (((105 * (40320 ^ 2)) * G6z) * (Fz ^ 4))) - (((34 * 60000) * (G4z ^ 2)) * (Fz ^ 2))) - ((40320 * G4z) * G6z))) =
    Id_I2eL := by
  rw [Id_trunc_sub, Id_n131, Id_n154]; rfl

theorem Id_trunc_I2e : Id_trunc 29 I2e = Id_I2eL := by
  rw [I2e]; exact Id_I2e_root

theorem Id_isQ_I2e : IsQ 20 I2e := by
  unfold I2e
  exact (IsQ.sub (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (195084288000000) (by norm_num) IsQ_Dz) (IsQ.cast (IsQ.pow IsQ_Fz 4) (by norm_num) : IsQ 8 _)) (by norm_num) : IsQ 20 _) (IsQ.sub (IsQ.sub (IsQ.sub (IsQ.sub (Id_isQ_cmul _ (177819328512000000) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Fz 10) (by norm_num) : IsQ 20 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (1173312000000) (by norm_num) Id_isQ_G4z) (IsQ.cast (IsQ.pow IsQ_Fz 6) (by norm_num) : IsQ 12 _)) (by norm_num) : IsQ 20 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (170698752000) (by norm_num) Id_isQ_G6z) (IsQ.cast (IsQ.pow IsQ_Fz 4) (by norm_num) : IsQ 8 _)) (by norm_num) : IsQ 20 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (2040000) (by norm_num) (IsQ.cast (IsQ.pow Id_isQ_G4z 2) (by norm_num) : IsQ 16 _)) (IsQ.cast (IsQ.pow IsQ_Fz 2) (by norm_num) : IsQ 4 _)) (by norm_num) : IsQ 20 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (40320) (by norm_num) Id_isQ_G4z) Id_isQ_G6z) (by norm_num) : IsQ 20 _)))

theorem Id_n156 : Id_trunc 29 (-485) =
    [-485, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_neg, Id_n136]; rfl

theorem Id_n157 : Id_trunc 29 ((-485) * (40320 ^ 3)) =
    [-31790935572480000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n156, Id_n97]; rfl

theorem Id_n158 : Id_trunc 29 (((-485) * (40320 ^ 3)) * 60000) =
    [-1907456134348800000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n157, Id_n100]; rfl

theorem Id_n159 : Id_trunc 29 ((((-485) * (40320 ^ 3)) * 60000) * G6z) =
    [0, 0, 0, 228894736121856000000000000, -2060052625096704000000000000, 5722368403046400000000000000, 572236840304640000000000000, -27009578862379008000000000000, 28382947279110144000000000000, 7782421028143104000000000000, 81829868163563520000000000000, -212872104593326080000000000000, -10758052597727232000000000000, 168008736313442304000000000000, -390036630351642624000000000000, 2270635782328811520000000000000, -2196702782561452032000000000000, -4173208828973678592000000000000, 5706002429413687296000000000000, 4616349038105591808000000000000, -6512055242666803200000000000000, -6170544296372994048000000000000, 5108930510239825920000000000000, 8025965027376758784000000000000, 4664416932691181568000000000000, -23628803609859194880000000000000, 26625493495166533632000000000000, -44823311701062451200000000000000, -41821357236824309760000000000000] := by
  rw [Id_trunc_mul, Id_n158, Id_trunc_G6z]; rfl

theorem Id_n160 : Id_trunc 29 (((((-485) * (40320 ^ 3)) * 60000) * G6z) * (Fz ^ 6)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 228894736121856000000000000, -4806789458558976000000000000, 42803315654787072000000000000, -199481762530197504000000000000, 433755524950917120000000000000, 207378630926401536000000000000, -3616307935989202944000000000000, 7644168607525502976000000000000, -1210395364612374528000000000000, -16097022317769523200000000000000, 8995105340116697088000000000000, 19491416807088586752000000000000, 59529340707419455488000000000000, -246169421856972472320000000000000, 182725065582924791808000000000000, 225413476080178692096000000000000, -769014898211766140928000000000000, 1944255006987393171456000000000000, -2105897951794550538240000000000000, -3410860947740933750784000000000000] := by
  rw [Id_trunc_mul, Id_n159, Id_n66]; rfl

theorem Id_n161 : Id_trunc 29 68 =
    [68, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n162 : Id_trunc 29 (68 * (40320 ^ 2)) =
    [110547763200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n161, Id_n96]; rfl

theorem Id_n163 : Id_trunc 29 ((68 * (40320 ^ 2)) * 60000) =
    [6632865792000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n162, Id_n100]; rfl

theorem Id_n164 : Id_trunc 29 (((68 * (40320 ^ 2)) * 60000) * G4z) =
    [0, 0, 267437148733440000000, -1604622892400640000000, 2139497189867520000000, 3476682933534720000000, -5883617272135680000000, -10430048800604160000000, 16848540370206720000000, -7755677313269760000000, 25941403427143680000000, 0, -56696675531489280000000, 133451137217986560000000, -422550694998835200000000, 132648825771786240000000, 787869840168714240000000, -144148623167324160000000, -520967565732741120000000, -957692429614448640000000, 737056781909360640000000, 524979122963742720000000, 0, 507595708296069120000000, -320657141331394560000000, -1624680678555648000000000, 989517450313728000000000, 3136502880345784320000000, -3896024382748753920000000] := by
  rw [Id_trunc_mul, Id_n163, Id_trunc_G4z]; rfl

theorem Id_n165 : Id_trunc 29 ((((68 * (40320 ^ 2)) * 60000) * G4z) * G6z) =
    [0, 0, 0, 0, 0, -32092457848012800000000000, 481386867720192000000000000, -2792043832777113600000000000, 6627092545614643200000000000, 2310656965056921600000000000, -42875523684945100800000000000, 56402494667882496000000000000, 64650256334821785600000000000, -103995609656485478400000000000, -297448945564306636800000000000, 406097961608753971200000000000, 445491453617189683200000000000, -245555441224069939200000000000, -780568806008291328000000000000, -58697105404015411200000000000, -4822854565399363584000000000000, 8841728876790310502400000000000, 25719537568554418176000000000000, -69665136121754733772800000000000, 43861660729698838118400000000000, 7548434917973242675200000000000, -72528778227990763929600000000000, 227559418977278597529600000000000, -375599552188280890982400000000000] := by
  rw [Id_trunc_mul, Id_n164, Id_trunc_G6z]; rfl

theorem Id_n166 : Id_trunc 29 (((((68 * (40320 ^ 2)) * 60000) * G4z) * G6z) * (Fz ^ 2)) =
    [0, 0, 0, 0, 0, 0, 0, -32092457848012800000000000, 609756699112243200000000000, -4781776219353907200000000000, 18501301949379379200000000000, -25770243651954278400000000000, -63478881623369318400000000000, 297898239974178816000000000000, -255263409723093811200000000000, -599374788998411059200000000000, 819914159329955020800000000000, 1798926678441433497600000000000, -2640358830758481100800000000000, -4268682003279878553600000000000, 5815378009264855449600000000000, 7238790838426691174400000000000, -9830112393593408716800000000000, 15516125705272924569600000000000, -19501752230333330227200000000000, -182296890370056152678400000000000, 477939287297182452940800000000000, -125808066990562502246400000000000, -700614908131608310579200000000000] := by
  rw [Id_trunc_mul, Id_n165, Id_n37]; rfl

theorem Id_n167 : Id_trunc 29 ((((((-485) * (40320 ^ 3)) * 60000) * G6z) * (Fz ^ 6)) - (((((68 * (40320 ^ 2)) * 60000) * G4z) * G6z) * (Fz ^ 2))) =
    [0, 0, 0, 0, 0, 0, 0, 32092457848012800000000000, -609756699112243200000000000, 5010670955475763200000000000, -23308091407938355200000000000, 68573559306741350400000000000, -136002880906828185600000000000, 135857284976738304000000000000, 462642040649495347200000000000, -3016933146990791884800000000000, 6824254448195547955200000000000, -3009322043053808025600000000000, -13456663487011042099200000000000, 13263787343396575641600000000000, 13676038797823731302400000000000, 52290549868992764313600000000000, -236339309463379063603200000000000, 167208939877651867238400000000000, 244915228310512022323200000000000, -586718007841709988249600000000000, 1466315719690210718515200000000000, -1980089884803988035993600000000000, -2710246039609325440204800000000000] := by
  rw [Id_trunc_sub, Id_n160, Id_n166]; rfl

theorem Id_n168 : Id_trunc 29 (((((((-485) * (40320 ^ 3)) * 60000) * G6z) * (Fz ^ 6)) - (((((68 * (40320 ^ 2)) * 60000) * G4z) * G6z) * (Fz ^ 2))) - ((40320 ^ 3) * (G6z ^ 2))) =
    [0, 0, 0, 0, 0, 0, -943895819059200000000000, 49082582591078400000000000, -733407051408998400000000000, 5430704594957107200000000000, -23632791569694720000000000000, 66216651446550528000000000000, -128397204370803916800000000000, 130464808162453094400000000000, 455139012783793766400000000000, -3022055669600826163200000000000, 6857334693018206208000000000000, -2915349663099912192000000000000, -13830703914917088460800000000000, 13711686675248185344000000000000, 13200836099536060416000000000000, 52419096208902979584000000000000, -233271207252089162956800000000000, 161586387513575158579200000000000, 243398301362816444006400000000000, -585155114583469955481600000000000, 1491095874205616858726400000000000, -1994420492462855710310400000000000, -2778275574649845920563200000000000] := by
  rw [Id_trunc_sub, Id_n167, Id_n99]; rfl

theorem Id_n169 : Id_trunc 29 6 =
    [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n170 : Id_trunc 29 (6 * (G4z ^ 2)) =
    [0, 0, 0, 0, 9754214400, -117050572800, 507219148800, -682795008000, -1326573158400, 3843160473600, 4008982118400, -19605970944000, 9949298688000, 16835774054400, -8554446028800, 23663724134400, -103170325708800, 109286218137600, 97785999360000, -786384764928000, 740335118745600, 2543625997516800, -4234889723904000, -899533651968000, 1326963326976000, 607043778969600, 14242879519948800, -24372523877990400, 18305695147622400] := by
  rw [Id_trunc_mul, Id_n169, Id_n103]; rfl

theorem Id_n171 : Id_trunc 29 ((4 * 40320) * G4z) =
    [0, 0, 6502809600, -39016857600, 52022476800, 84536524800, -143061811200, -253609574400, 409677004800, -188581478400, 630772531200, 0, -1378595635200, 3244901990400, -10274439168000, 3225393561600, 19157277081600, -3505014374400, -12667473100800, -23286561177600, 17921743257600, 12765015244800, 0, 12342332620800, -7796868710400, -39504568320000, 24060395520000, 76264950988800, -94732930252800] := by
  rw [Id_trunc_mul, Id_n106, Id_trunc_G4z]; rfl

theorem Id_n172 : Id_trunc 29 (((4 * 40320) * G4z) * (Fz ^ 4)) =
    [0, 0, 0, 0, 0, 0, 6502809600, -91039334400, 494213529600, -1111980441600, -234101145600, 5728975257600, -6197177548800, -13311251251200, 27858036326400, 8349607526400, -39940256563200, 8531686195200, -75263518310400, 252510599577600, -123767975116800, -496255411814400, 1237458655641600, -873541921996800, -1185423173222400, 792881071718400, 2161963096473600, 3443452275916800, -10279160207769600] := by
  rw [Id_trunc_mul, Id_n171, Id_n60]; rfl

theorem Id_n173 : Id_trunc 29 ((6 * (G4z ^ 2)) - (((4 * 40320) * G4z) * (Fz ^ 4))) =
    [0, 0, 0, 0, 9754214400, -117050572800, 500716339200, -591755673600, -1820786688000, 4955140915200, 4243083264000, -25334946201600, 16146476236800, 30147025305600, -36412482355200, 15314116608000, -63230069145600, 100754531942400, 173049517670400, -1038895364505600, 864103093862400, 3039881409331200, -5472348379545600, -25991729971200, 2512386500198400, -185837292748800, 12080916423475200, -27815976153907200, 28584855355392000] := by
  rw [Id_trunc_sub, Id_n170, Id_n172]; rfl

theorem Id_n174 : Id_trunc 29 20 =
    [20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n175 : Id_trunc 29 (20 * (40320 ^ 2)) =
    [32514048000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n174, Id_n96]; rfl

theorem Id_n176 : Id_trunc 29 ((20 * (40320 ^ 2)) * (Fz ^ 8)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 32514048000, -520224768000, 3381460992000, -10404495360000, 8453652480000, 40577531904000, -120692146176000, 54103375872000, 224021790720000, -236702269440000, -181038219264000, -135778664448000, 1087009652736000, 96761806848000, -2247370997760000, 834440527872000, -192905846784000, 3696196976640000, 13525843968000, -8224753582080000, 3836267495424000] := by
  rw [Id_trunc_mul, Id_n175, Id_n114]; rfl

theorem Id_n177 : Id_trunc 29 (((6 * (G4z ^ 2)) - (((4 * 40320) * G4z) * (Fz ^ 4))) - ((20 * (40320 ^ 2)) * (Fz ^ 8))) =
    [0, 0, 0, 0, 9754214400, -117050572800, 500716339200, -591755673600, -1853300736000, 5475365683200, 861622272000, -14930450841600, 7692823756800, -10430506598400, 84279663820800, -38789259264000, -287251859865600, 337456801382400, 354087736934400, -903116700057600, -222906558873600, 2943119602483200, -3224977381785600, -860432257843200, 2705292346982400, -3882034269388800, 12067390579507200, -19591222571827200, 24748587859968000] := by
  rw [Id_trunc_sub, Id_n173, Id_n176]; rfl

theorem Id_n178 : Id_trunc 29 ((60000 ^ 2) * (((6 * (G4z ^ 2)) - (((4 * 40320) * G4z) * (Fz ^ 4))) - ((20 * (40320 ^ 2)) * (Fz ^ 8)))) =
    [0, 0, 0, 0, 35115171840000000000, -421382062080000000000, 1802578821120000000000, -2130320424960000000000, -6671882649600000000000, 19711316459520000000000, 3101840179200000000000, -53749623029760000000000, 27694165524480000000000, -37549823754240000000000, 303406789754880000000000, -139641333350400000000000, -1034106695516160000000000, 1214844484976640000000000, 1274715852963840000000000, -3251220120207360000000000, -802463611944960000000000, 10595230568939520000000000, -11609918574428160000000000, -3097556128235520000000000, 9739052449136640000000000, -13975323369799680000000000, 43442606086225920000000000, -70528401258577920000000000, 89094916295884800000000000] := by
  rw [Id_trunc_mul, Id_n101, Id_n177]; rfl

theorem Id_n179 : Id_trunc 29 (105 * 40320) =
    [4233600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n142, Id_n95]; rfl

theorem Id_n180 : Id_trunc 29 ((105 * 40320) * (Fz ^ 4)) =
    [0, 0, 0, 0, 4233600, -33868800, 84672000, 0, -296352000, 270950400, 237081600, 0, -529200000, -677376000, 1303948800, -33868800, 736646400, -677376000, -2201472000, 2370816000, -1926288000, 474163200, 0, 4233600000, 6189523200, -12599193600, -3640896000, -4402944000, 6731424000] := by
  rw [Id_trunc_mul, Id_n179, Id_n60]; rfl

theorem Id_n181 : Id_trunc 29 (((105 * 40320) * (Fz ^ 4)) + G4z) =
    [0, 0, 40320, -241920, 4556160, -33344640, 83784960, -1572480, -293811840, 269781120, 240992640, 0, -537747840, -657256320, 1240243200, -13870080, 855429120, -699108480, -2280015360, 2226430080, -1815166080, 553311360, 0, 4310127360, 6141179520, -12844137600, -3491712000, -3930071040, 6144042240] := by
  rw [Id_trunc_add, Id_n180, Id_trunc_G4z]; rfl

theorem Id_n182 : Id_trunc 29 (((60000 ^ 2) * (((6 * (G4z ^ 2)) - (((4 * 40320) * G4z) * (Fz ^ 4))) - ((20 * (40320 ^ 2)) * (Fz ^ 8)))) * (((105 * 40320) * (Fz ^ 4)) + G4z)) =
    [0, 0, 0, 0, 0, 0, 1415843728588800000000000, -25485187114598400000000000, 334611067856486400000000000, -3612761247449088000000000000, 25452150760931328000000000000, -102764297560522752000000000000, 177367463359414272000000000000, 261318973350268108800000000000, -1819505495088562176000000000000, 2316132976651193548800000000000, 3969733207259086848000000000000, -13583093140547017113600000000000, 7181100397913702400000000000000, 7173367531416059904000000000000, 10551697621816600166400000000000, 23684500542402330624000000000000, -234082315807323114700800000000000, 209908397731572036403200000000000, 560572616572053907046400000000000, -899797963503114702028800000000000, -870713835191701969305600000000000, 2576780965612254501273600000000000, -38652678678482465587200000000000] := by
  rw [Id_trunc_mul, Id_n178, Id_n181]; rfl

def Id_B24zL : List ℤ :=
  [0, 0, 0, 0, 0, 0, -2359739547648000000000000, 74567769705676800000000000, -1068018119265484800000000000, 9043465842406195200000000000, -49084942330626048000000000000, 168980949007073280000000000000, -305764667730218188800000000000, -130854165187815014400000000000, 2274644507872355942400000000000, -5338188646252019712000000000000, 2887601485759119360000000000000, 10667743477447104921600000000000, -21011804312830790860800000000000, 6538319143832125440000000000000, 2649138477719460249600000000000, 28734595666500648960000000000000, 811108555233951744000000000000, -48322010217996877824000000000000, -317174315209237463040000000000000, 314642848919644746547200000000000, 2361809709397318828032000000000000, -4571201458075110211584000000000000, -2739622895971363454976000000000000]

theorem Id_B24z_root : Id_trunc 29 ((((((((-485) * (40320 ^ 3)) * 60000) * G6z) * (Fz ^ 6)) - (((((68 * (40320 ^ 2)) * 60000) * G4z) * G6z) * (Fz ^ 2))) - ((40320 ^ 3) * (G6z ^ 2))) - (((60000 ^ 2) * (((6 * (G4z ^ 2)) - (((4 * 40320) * G4z) * (Fz ^ 4))) - ((20 * (40320 ^ 2)) * (Fz ^ 8)))) * (((105 * 40320) * (Fz ^ 4)) + G4z))) =
    Id_B24zL := by
  rw [Id_trunc_sub, Id_n168, Id_n182]; rfl

theorem Id_trunc_B24z : Id_trunc 29 B24z = Id_B24zL := by
  rw [B24z]; exact Id_B24z_root

theorem Id_isQ_B24z : IsQ 24 B24z := by
  unfold B24z
  exact (IsQ.sub (IsQ.sub (IsQ.sub (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (-1907456134348800000000) (by norm_num) Id_isQ_G6z) (IsQ.cast (IsQ.pow IsQ_Fz 6) (by norm_num) : IsQ 12 _)) (by norm_num) : IsQ 24 _) (IsQ.cast (IsQ.mul (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (6632865792000000) (by norm_num) Id_isQ_G4z) Id_isQ_G6z) (by norm_num) : IsQ 20 _) (IsQ.cast (IsQ.pow IsQ_Fz 2) (by norm_num) : IsQ 4 _)) (by norm_num) : IsQ 24 _)) (Id_isQ_cmul _ (65548320768000) (by norm_num) (IsQ.cast (IsQ.pow Id_isQ_G6z 2) (by norm_num) : IsQ 24 _))) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (3600000000) (by norm_num) (IsQ.sub (IsQ.sub (Id_isQ_cmul _ (6) (by norm_num) (IsQ.cast (IsQ.pow Id_isQ_G4z 2) (by norm_num) : IsQ 16 _)) (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (161280) (by norm_num) Id_isQ_G4z) (IsQ.cast (IsQ.pow IsQ_Fz 4) (by norm_num) : IsQ 8 _)) (by norm_num) : IsQ 16 _)) (Id_isQ_cmul _ (32514048000) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Fz 8) (by norm_num) : IsQ 16 _)))) (IsQ.add (Id_isQ_cmul _ (4233600) (by norm_num) (IsQ.cast (IsQ.pow IsQ_Fz 4) (by norm_num) : IsQ 8 _)) Id_isQ_G4z)) (by norm_num) : IsQ 24 _))

theorem Id_n184 : Id_trunc 29 ((40320 ^ 3) * (60000 ^ 2)) =
    [235973954764800000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n97, Id_n101]; rfl

theorem Id_n185 : Id_trunc 29 (((40320 ^ 3) * (60000 ^ 2)) * Hz) =
    [0, -2359739547648000000000000, -943895819059200000000000, -3303635366707200000000000, 12270645647769600000000000, 8967010281062400000000000, 23597395476480000000000000, -29260770390835200000000000, 0, -40587520219545600000000000, -46250895133900800000000000, 25957135024128000000000000, 67016603153203200000000000, -122706456477696000000000000, 13214541466828800000000000, 211904611378790400000000000, -35868041124249600000000000, 163293976697241600000000000, -66072707334144000000000000, 0, -146303851954176000000000000, -140640477039820800000000000, 10382854009651200000000000, 64656863605555200000000000, -249188496231628800000000000, -137808789582643200000000000, 75511665524736000000000000, 231726423579033600000000000, 201993705278668800000000000] := by
  rw [Id_trunc_mul, Id_n184, Id_trunc_Hz]; rfl

theorem Id_n186 : Id_trunc 29 ((((40320 ^ 3) * (60000 ^ 2)) * Hz) * Dz) =
    [0, 0, -2359739547648000000000000, 55689853324492800000000000, -575304501716582400000000000, 3327232762183680000000000000, -11126171967160320000000000000, 17476231089881088000000000000, 12865300013776896000000000000, -110849237198674329600000000000, 170691760179118080000000000000, 0, -183351762852249600000000000000, -53881348935175372800000000000, -133866608694342451200000000000, 1193181536560191897600000000000, 444185573751521280000000000000, -1522834319679160320000000000000, -13995052695192128716800000000000, 24093832763035090944000000000000, 33965250509618439782400000000000, -93816967507287736320000000000000, 0, 87675145960688713728000000000000, 52608003270598302105600000000000, -47350460139230881382400000000000, -243851715405990907084800000000000, 296147893725752721408000000000000, -346430450127705263308800000000000] := by
  rw [Id_trunc_mul, Id_n185, Id_trunc_Dz]; rfl

theorem Id_n187 : Id_trunc 29 (((((40320 ^ 3) * (60000 ^ 2)) * Hz) * Dz) * (Fz ^ 6)) =
    [0, 0, 0, 0, 0, 0, 0, 0, -2359739547648000000000000, 84006727896268800000000000, -1371008677183488000000000000, 13445795942498304000000000000, -86786501083398144000000000000, 374500105169928192000000000000, -1002445204767532646400000000000, 995777052753788928000000000000, 3758885759197642752000000000000, -17891465019122515968000000000000, 29149263258250641408000000000000, 6515439109178130432000000000000, -107511618278845631692800000000000, 153145897894664994816000000000000, -691498077042769920000000000000, -127955428091130544128000000000000, -53272474778653949952000000000000, -47582716088364407193600000000000, 421913634539996971008000000000000, 1078312671821263011840000000000000, -26651401075660161024000000000000] := by
  rw [Id_trunc_mul, Id_n186, Id_n66]; rfl

theorem Id_n188 : Id_trunc 29 ((Fz ^ 2) * B24z) =
    [0, 0, 0, 0, 0, 0, 0, 0, -2359739547648000000000000, 84006727896268800000000000, -1371008677183488000000000000, 13445795942498304000000000000, -86786501083398144000000000000, 374500105169928192000000000000, -1002445204767532646400000000000, 995777052753788928000000000000, 3758885759197642752000000000000, -17891465019122515968000000000000, 29149263258250641408000000000000, 6515439109178130432000000000000, -107511618278845631692800000000000, 153145897894664994816000000000000, -691498077042769920000000000000, -127955428091130544128000000000000, -53272474778653949952000000000000, -47582716088364407193600000000000, 421913634539996971008000000000000, 1078312671821263011840000000000000, -26651401075660161024000000000000] := by
  rw [Id_trunc_mul, Id_n37, Id_trunc_B24z]; rfl

def Id_I3eL : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem Id_I3e_root : Id_trunc 29 ((((((40320 ^ 3) * (60000 ^ 2)) * Hz) * Dz) * (Fz ^ 6)) - ((Fz ^ 2) * B24z)) =
    Id_I3eL := by
  rw [Id_trunc_sub, Id_n187, Id_n188]; rfl

theorem Id_trunc_I3e : Id_trunc 29 I3e = Id_I3eL := by
  rw [I3e]; exact Id_I3e_root

theorem Id_isQ_I3e : IsQ 28 I3e := by
  unfold I3e
  exact (IsQ.sub (IsQ.cast (IsQ.mul (IsQ.cast (IsQ.mul (Id_isQ_cmul _ (235973954764800000000000) (by norm_num) IsQ_Hz) IsQ_Dz) (by norm_num) : IsQ 16 _) (IsQ.cast (IsQ.pow IsQ_Fz 6) (by norm_num) : IsQ 12 _)) (by norm_num) : IsQ 28 _) (IsQ.cast (IsQ.mul (IsQ.cast (IsQ.pow IsQ_Fz 2) (by norm_num) : IsQ 4 _) Id_isQ_B24z) (by norm_num) : IsQ 28 _))

theorem Id_n190 : Id_trunc 29 5 =
    [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n191 : Id_trunc 29 (5 * (G4z ^ 2)) =
    [0, 0, 0, 0, 8128512000, -97542144000, 422682624000, -568995840000, -1105477632000, 3202633728000, 3340818432000, -16338309120000, 8291082240000, 14029811712000, -7128705024000, 19719770112000, -85975271424000, 91071848448000, 81488332800000, -655320637440000, 616945932288000, 2119688331264000, -3529074769920000, -749611376640000, 1105802772480000, 505869815808000, 11869066266624000, -20310436564992000, 15254745956352000] := by
  rw [Id_trunc_mul, Id_n190, Id_n103]; rfl

theorem Id_n192 : Id_trunc 29 (5 * 40320) =
    [201600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n190, Id_n95]; rfl

theorem Id_n193 : Id_trunc 29 ((5 * 40320) * G4z) =
    [0, 0, 8128512000, -48771072000, 65028096000, 105670656000, -178827264000, -317011968000, 512096256000, -235726848000, 788465664000, 0, -1723244544000, 4056127488000, -12843048960000, 4031741952000, 23946596352000, -4381267968000, -15834341376000, -29108201472000, 22402179072000, 15956269056000, 0, 15427915776000, -9746085888000, -49380710400000, 30075494400000, 95331188736000, -118416162816000] := by
  rw [Id_trunc_mul, Id_n192, Id_trunc_G4z]; rfl

theorem Id_n194 : Id_trunc 29 (((5 * 40320) * G4z) * (Fz ^ 4)) =
    [0, 0, 0, 0, 0, 0, 8128512000, -113799168000, 617766912000, -1389975552000, -292626432000, 7161219072000, -7746471936000, -16639064064000, 34822545408000, 10437009408000, -49925320704000, 10664607744000, -94079397888000, 315638249472000, -154709968896000, -620319264768000, 1546823319552000, -1091927402496000, -1481778966528000, 991101339648000, 2702453870592000, 4304315344896000, -12848950259712000] := by
  rw [Id_trunc_mul, Id_n193, Id_n60]; rfl

theorem Id_n195 : Id_trunc 29 ((5 * (G4z ^ 2)) + (((5 * 40320) * G4z) * (Fz ^ 4))) =
    [0, 0, 0, 0, 8128512000, -97542144000, 430811136000, -682795008000, -487710720000, 1812658176000, 3048192000000, -9177090048000, 544610304000, -2609252352000, 27693840384000, 30156779520000, -135900592128000, 101736456192000, -12591065088000, -339682387968000, 462235963392000, 1499369066496000, -1982251450368000, -1841538779136000, -375976194048000, 1496971155456000, 14571520137216000, -16006121220096000, 2405795696640000] := by
  rw [Id_trunc_add, Id_n191, Id_n194]; rfl

theorem Id_n196 : Id_trunc 29 29 =
    [29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n197 : Id_trunc 29 (29 * (40320 ^ 2)) =
    [47145369600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_mul, Id_n196, Id_n96]; rfl

theorem Id_n198 : Id_trunc 29 ((29 * (40320 ^ 2)) * (Fz ^ 8)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 47145369600, -754325913600, 4903118438400, -15086518272000, 12257796096000, 58837421260800, -175003611955200, 78449895014400, 324831596544000, -343218290688000, -262505417932800, -196879063449600, 1576163996467200, 140304619929600, -3258687946752000, 1209938765414400, -279713477836800, 5359485616128000, 19612473753600, -11925892694016000, 5562587868364800] := by
  rw [Id_trunc_mul, Id_n197, Id_n114]; rfl

theorem Id_n199 : Id_trunc 29 (((5 * (G4z ^ 2)) + (((5 * 40320) * G4z) * (Fz ^ 4))) - ((29 * (40320 ^ 2)) * (Fz ^ 8))) =
    [0, 0, 0, 0, 8128512000, -97542144000, 430811136000, -682795008000, -534856089600, 2566984089600, -1854926438400, 5909428224000, -11713185792000, -61446673612800, 202697452339200, -48293115494400, -460732188672000, 444954746880000, 249914352844800, -142803324518400, -1113928033075200, 1359064446566400, 1276436496384000, -3051477544550400, -96262716211200, -3862514460672000, 14551907663462400, -4080228526080000, -3156792171724800] := by
  rw [Id_trunc_sub, Id_n195, Id_n198]; rfl

theorem Id_n200 : Id_trunc 29 (G4z ^ 4) =
    [0, 0, 0, 0, 0, 0, 0, 0, 2642908293365760000, -63429799040778240000, 655441256754708480000, -3668356711191674880000, 10867638902320005120000, -8531307970984673280000, -47249914468793057280000, 121922645389549240320000, 148954311414094233600000, -1043356764421761269760000, 1024777119119399976960000, 2466340876102580305920000, -5562330866924912640000000, -1761741525091268689920000, 12656036800458160865280000, -4726630050021192499200000, -712697222022184304640000, -35492736064725178122240000, 2374869820069191352320000, 291272364676612431544320000, -561833084288413225451520000] := by
  rw [Id_trunc_pow_succ (n := 3), Id_n104, Id_trunc_G4z]; rfl

theorem Id_n201 : Id_trunc 29 (G4z ^ 5) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 106562062388507443200000, -3196861871655223296000000, 42624824955402977280000000, -325547100596890238976000000, 1501459459054069874688000000, -3760681743752816177971200000, 1266490111487410962432000000, 21350242009849408782336000000, -45324574806015813353472000000, -83396535645869810122752000000, 495445177262506189101465600000, -488921128116894597906432000000, -1435703740026305529249792000000, 3678789864427872092946432000000, 1008301956146920163377152000000, -12352158724817947216733798400000, 9280577394306271804391424000000, 13468564483272011748999168000000, -10138599669159487403458560000000] := by
  rw [Id_trunc_pow_succ (n := 4), Id_n200, Id_trunc_G4z]; rfl

theorem Id_n202 : Id_trunc 29 (G4z ^ 6) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4296582355504620109824000000, -154676964798166323953664000000, 2526390425036716624576512000000, -24413180943977251464019968000000, 151274071572606664826683392000000, -594861827119614654205132800000000, 1242008764923365030526713856000000, 341913430686346659099574272000000, -9262726918961658199082532864000000, 15238525370138726967948607488000000, 45873256386280844957256253440000000, -223711279208636197468674981888000000, 196172961902053238549294088192000000, 784778535453817615412512161792000000, -2034325555298521325315649699840000000, -645038115031515731706997899264000000, 8653515361794546859129989758976000000] := by
  rw [Id_trunc_pow_succ (n := 5), Id_n201, Id_trunc_G4z]; rfl

theorem Id_n203 : Id_trunc 29 3 =
    [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n204 : Id_trunc 29 (3 * (G4z ^ 5)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 319686187165522329600000, -9590585614965669888000000, 127874474866208931840000000, -976641301790670716928000000, 4504378377162209624064000000, -11282045231258448533913600000, 3799470334462232887296000000, 64050726029548226347008000000, -135973724418047440060416000000, -250189606937609430368256000000, 1486335531787518567304396800000, -1466763384350683793719296000000, -4307111220078916587749376000000, 11036369593283616278839296000000, 3024905868440760490131456000000, -37056476174453841650201395200000, 27841732182918815413174272000000, 40405693449816035246997504000000, -30415799007478462210375680000000] := by
  rw [Id_trunc_mul, Id_n203, Id_n201]; rfl

theorem Id_n205 : Id_trunc 29 (40320 * (Fz ^ 4)) =
    [0, 0, 0, 0, 40320, -322560, 806400, 0, -2822400, 2580480, 2257920, 0, -5040000, -6451200, 12418560, -322560, 7015680, -6451200, -20966400, 22579200, -18345600, 4515840, 0, 40320000, 58947840, -119992320, -34675200, -41932800, 64108800] := by
  rw [Id_trunc_mul, Id_n95, Id_n60]; rfl

theorem Id_n206 : Id_trunc 29 ((3 * (G4z ^ 5)) * (40320 * (Fz ^ 4))) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12889747066513860329472000000, -489810388527526692519936000000, 8507233063899147817451520000000, -88359216140952512558530560000000, 598857648710233950907269120000000, -2667494486173843853603241984000000, 7039722470629478305080803328000000, -4676077992054565681024204800000000, -38025011641157218249148989440000000, 126729544106021637125906104320000000, 736159234462739591136804864000000, -932793331362679718544005922816000000, 2040861997594938769944166268928000000, 1166933099104720154253821214720000000, -11948003520149846581272599592960000000] := by
  rw [Id_trunc_mul, Id_n204, Id_n205]; rfl

theorem Id_n207 : Id_trunc 29 ((G4z ^ 6) + ((3 * (G4z ^ 5)) * (40320 * (Fz ^ 4)))) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4296582355504620109824000000, -154676964798166323953664000000, 2539280172103230484905984000000, -24902991332504778156539904000000, 159781304636505812644134912000000, -683221043260567166763663360000000, 1840866413633598981433982976000000, -2325581055487497194503667712000000, -2223004448332179894001729536000000, 10562447378084161286924402688000000, 7848244745123626708107264000000000, -96981735102614560342768877568000000, 196909121136515978140430893056000000, -148014795908862103131493761024000000, 6536442296417444628516569088000000, 521894984073204422546823315456000000, -3294488158355299722142609833984000000] := by
  rw [Id_trunc_add, Id_n202, Id_n206]; rfl

theorem Id_n208 : Id_trunc 29 54 =
    [54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n209 : Id_trunc 29 (54 * (G4z ^ 4)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 142717047841751040000, -3425209148202024960000, 35393827864754257920000, -198091262404350443520000, 586852500725280276480000, -460690630433172357120000, -2551495381314825093120000, 6583822851035658977280000, 8043532816361088614400000, -56341265278775108567040000, 55337964432447598755840000, 133182407309539336519680000, -300365866813945282560000000, -95134042354928509255680000, 683425987224740686725120000, -255238022701144394956800000, -38485649989197952450560000, -1916607747495159618600960000, 128242970283736333025280000, 15728707692537071303393280000, -30338986551574314174382080000] := by
  rw [Id_trunc_mul, Id_n208, Id_n200]; rfl

theorem Id_n210 : Id_trunc 29 ((40320 * (Fz ^ 4)) ^ 2) =
    [0, 0, 0, 0, 0, 0, 0, 0, 1625702400, -26011238400, 169073049600, -520224768000, 422682624000, 2028876595200, -6034607308800, 2705168793600, 11201089536000, -11835113472000, -9051910963200, -6788933222400, 54350482636800, 4838090342400, -112368549888000, 41722026393600, -9645292339200, 184809848832000, 676292198400, -411237679104000, 191813374771200] := by
  rw [Id_trunc_sq, Id_n205]; rfl

theorem Id_n211 : Id_trunc 29 ((54 * (G4z ^ 4)) * ((40320 * (Fz ^ 4)) ^ 2)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 232015447197249485930496000000, -9280617887889979437219840000000, 170763369137175621644845056000000, -1896030234495922799024013312000000, 13932991635089226129098145792000000, -69076567001353905949170991104000000, 217257872662821235128400871424000000, -296978844350690552993091158016000000, -725008829865381111120191815680000000, 4386701211169775406520788320256000000, -6164410528058516885204826587136000000, -15567000328632773560675243917312000000, 74250836063463198437451868667904000000] := by
  rw [Id_trunc_mul, Id_n209, Id_n210]; rfl

theorem Id_n212 : Id_trunc 29 (((G4z ^ 6) + ((3 * (G4z ^ 5)) * (40320 * (Fz ^ 4)))) - ((54 * (G4z ^ 4)) * ((40320 * (Fz ^ 4)) ^ 2))) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4296582355504620109824000000, -154676964798166323953664000000, 2539280172103230484905984000000, -24902991332504778156539904000000, 159549289189308563158204416000000, -673940425372677187326443520000000, 1670103044496423359789137920000000, -429550820991574395479654400000000, -16155996083421406023099875328000000, 79639014379438067236095393792000000, -209409627917697608420293607424000000, 199997109248075992650322280448000000, 921917951001897089260622708736000000, -4534716007078637509652282081280000000, 6170946970354934329833343156224000000, 16088895312705977983222067232768000000, -77545324221818498159594478501888000000] := by
  rw [Id_trunc_sub, Id_n207, Id_n211]; rfl

theorem Id_n213 : Id_trunc 29 613 =
    [613, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n214 : Id_trunc 29 (613 * (G4z ^ 3)) =
    [0, 0, 0, 0, 0, 0, 40181120630784000, -723260171354112000, 5303907923263488000, -18684221093314560000, 20974544969269248000, 62320918098345984000, -183386634558898176000, -175390591553372160000, 1242922604472041472000, -1027712522373562368000, -2222699049933078528000, 3534572457407545344000, 1162118370883534848000, -1413009288102150144000, -3501543576249040896000, -15048271668555546624000, 54828424896564953088000, -18916025978233552896000, -241513447285802926080000, 518013641013965881344000, 57605261781117173760000, -1197454210901935128576000, 622200956304592207872000] := by
  rw [Id_trunc_mul, Id_n213, Id_n104]; rfl

theorem Id_n215 : Id_trunc 29 ((40320 * (Fz ^ 4)) ^ 3) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65548320768000, -1573159698432000, 16518176833536000, -96487128170496000, 316598389309440000, -396436244004864000, -1097541082939392000, 5537522138480640000, -7449107817037824000, -7598361343426560000, 35042918862422016000, -24316329458663424000, -37831999911100416000, 25944549746540544000, 82098485182070784000, 57106745826213888000, -443157907178520576000] := by
  rw [Id_trunc_pow_succ (n := 2), Id_n210, Id_n205]; rfl

theorem Id_n216 : Id_trunc 29 ((613 * (G4z ^ 3)) * ((40320 * (Fz ^ 4)) ^ 3)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2633804983924332127322112000000, -110619809324821949347528704000000, 2149184866882255015894843392000000, -25392513850014486039512481792000000, 200885573733876660015112126464000000, -1094211646766379857963844108288000000, 3961021456203545875593761390592000000, -7719089801760834490452462796800000000, -4763020341418472857027599138816000000, 79149808911036954394545340022784000000, -202931811065352264661146330464256000000] := by
  rw [Id_trunc_mul, Id_n214, Id_n215]; rfl

theorem Id_n217 : Id_trunc 29 ((((G4z ^ 6) + ((3 * (G4z ^ 5)) * (40320 * (Fz ^ 4)))) - ((54 * (G4z ^ 4)) * ((40320 * (Fz ^ 4)) ^ 2))) + ((613 * (G4z ^ 3)) * ((40320 * (Fz ^ 4)) ^ 3))) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4296582355504620109824000000, -154676964798166323953664000000, 2539280172103230484905984000000, -24902991332504778156539904000000, 159549289189308563158204416000000, -673940425372677187326443520000000, 1672736849480347691916460032000000, -540170630316396344827183104000000, -14006811216539151007205031936000000, 54246500529423581196582912000000000, -8524054183820948405181480960000000, -894214537518303865313521827840000000, 4882939407205442964854384099328000000, -12253805808839472000104744878080000000, 1407926628936461472805744017408000000, 95238704223742932377767407255552000000, -280477135287170762820740808966144000000] := by
  rw [Id_trunc_add, Id_n212, Id_n216]; rfl

theorem Id_n218 : Id_trunc 29 1752 =
    [1752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n219 : Id_trunc 29 (1752 * (G4z ^ 2)) =
    [0, 0, 0, 0, 2848230604800, -34178767257600, 148107991449600, -199376142336000, -387359362252800, 1122202858291200, 1170622778572800, -5724943515648000, 2905195216896000, 4916046023884800, -2497898240409600, 6909807447244800, -30125735106969600, 31911575696179200, 28553511813120000, -229624351358976000, 216177854673715200, 742738791274905600, -1236587799379968000, -262663826374656000, 387473291476992000, 177256783459123200, 4158920819825049600, -7116776972373196800, 5345262983105740800] := by
  rw [Id_trunc_mul, Id_n218, Id_n103]; rfl

theorem Id_n220 : Id_trunc 29 ((40320 * (Fz ^ 4)) ^ 4) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2642908293365760000, -84573065387704320000, 1226309448121712640000, -10487060108075335680000, 57023389337659637760000, -191304273906987171840000, 288394152972071731200000, 569007583928474664960000, -4077172337642664099840000, 8287399250406534021120000, 574166540917124628480000, -37407427978570110074880000, 66645266986818758246400000] := by
  rw [Id_trunc_pow_succ (n := 3), Id_n215, Id_n205]; rfl

theorem Id_n221 : Id_trunc 29 ((1752 * (G4z ^ 2)) * ((40320 * (Fz ^ 4)) ^ 4)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7527612286844094432411648000000, -331214940621140155026112512000000, 6774851058159684989170483200000000, -84836190472732944253279272960000000, 718314874859810867118449098752000000, -4255856048163898292874843783168000000, 17329609822422976712537718915072000000, -42614791745421708314158552842240000000, 17864529479138404906999323033600000000] := by
  rw [Id_trunc_mul, Id_n219, Id_n220]; rfl

theorem Id_n222 : Id_trunc 29 (((((G4z ^ 6) + ((3 * (G4z ^ 5)) * (40320 * (Fz ^ 4)))) - ((54 * (G4z ^ 4)) * ((40320 * (Fz ^ 4)) ^ 2))) + ((613 * (G4z ^ 3)) * ((40320 * (Fz ^ 4)) ^ 3))) + ((1752 * (G4z ^ 2)) * ((40320 * (Fz ^ 4)) ^ 4))) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4296582355504620109824000000, -154676964798166323953664000000, 2539280172103230484905984000000, -24902991332504778156539904000000, 159549289189308563158204416000000, -673940425372677187326443520000000, 1672736849480347691916460032000000, -540170630316396344827183104000000, -13999283604252306912772620288000000, 53915285588802441041556799488000000, -1749203125661263416010997760000000, -979050727991036809566801100800000000, 5601254282065253831972833198080000000, -16509661857003370292979588661248000000, 18737536451359438185343462932480000000, 52623912478321224063608854413312000000, -262612605808032357913741485932544000000] := by
  rw [Id_trunc_add, Id_n217, Id_n221]; rfl

theorem Id_n223 : Id_trunc 29 8585 =
    [8585, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n224 : Id_trunc 29 (8585 * G4z) =
    [0, 0, 346147200, -2076883200, 2769177600, 4499913600, -7615238400, -13499740800, 21807273600, -10038268800, 33576278400, 0, -73383206400, 172727452800, -546912576000, 171689011200, 1019749651200, -186573340800, -674294745600, -1239553123200, 953981683200, 679486953600, 0, 656987385600, -415030492800, -2102844240000, 1280744640000, 4059614361600, -5042672409600] := by
  rw [Id_trunc_mul, Id_n223, Id_trunc_G4z]; rfl

theorem Id_n225 : Id_trunc 29 ((40320 * (Fz ^ 4)) ^ 5) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 106562062388507443200000, -4262482495540297728000000, 78855926167495507968000000, -886596359072381927424000000, 6663325761153370423296000000, -34318099068094045067673600000, 115645412586503817658368000000, -191777612439349075378176000000, -300618504532034750251008000000] := by
  rw [Id_trunc_pow_succ (n := 4), Id_n220, Id_n205]; rfl

theorem Id_n226 : Id_trunc 29 ((8585 * G4z) * ((40320 * (Fz ^ 4)) ^ 5)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36886159522007163642839040000000, -1696763338012329527570595840000000, 36443525607743077679124971520000000, -481991446474067607320977735680000000, 4346222404159060077708438405120000000, -27787339894235090565569005486080000000, 125226704155397742216420041687040000000] := by
  rw [Id_trunc_mul, Id_n224, Id_n225]; rfl

theorem Id_n227 : Id_trunc 29 ((((((G4z ^ 6) + ((3 * (G4z ^ 5)) * (40320 * (Fz ^ 4)))) - ((54 * (G4z ^ 4)) * ((40320 * (Fz ^ 4)) ^ 2))) + ((613 * (G4z ^ 3)) * ((40320 * (Fz ^ 4)) ^ 3))) + ((1752 * (G4z ^ 2)) * ((40320 * (Fz ^ 4)) ^ 4))) + ((8585 * G4z) * ((40320 * (Fz ^ 4)) ^ 5))) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4296582355504620109824000000, -154676964798166323953664000000, 2539280172103230484905984000000, -24902991332504778156539904000000, 159549289189308563158204416000000, -673940425372677187326443520000000, 1672736849480347691916460032000000, -540170630316396344827183104000000, -13999283604252306912772620288000000, 53915285588802441041556799488000000, -1712316966139256252368158720000000, -980747491329049139094371696640000000, 5637697807672996909651958169600000000, -16991653303477437900300566396928000000, 23083758855518498263051901337600000000, 24836572584086133498039848927232000000, -137385901652634615697321444245504000000] := by
  rw [Id_trunc_add, Id_n222, Id_n226]; rfl

theorem Id_n228 : Id_trunc 29 6451 =
    [6451, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [Id_trunc_ofNat]; rfl

theorem Id_n229 : Id_trunc 29 ((40320 * (Fz ^ 4)) ^ 6) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4296582355504620109824000000, -206235953064221765271552000000, 4640308943944989718609920000000, -64620598626789486451752960000000, 617934474368674464194887680000000] := by
  rw [Id_trunc_pow_succ (n := 5), Id_n225, Id_n205]; rfl

theorem Id_n230 : Id_trunc 29 (6451 * ((40320 * (Fz ^ 4)) ^ 6)) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27717252775360304328474624000000, -1330428133217294607766781952000000, 29934632997389128674752593920000000, -416867481741418977100258344960000000, 3986295294152318968521220423680000000] := by
  rw [Id_trunc_mul, Id_n228, Id_n229]; rfl

theorem Id_n231 : Id_trunc 29 (((((((G4z ^ 6) + ((3 * (G4z ^ 5)) * (40320 * (Fz ^ 4)))) - ((54 * (G4z ^ 4)) * ((40320 * (Fz ^ 4)) ^ 2))) + ((613 * (G4z ^ 3)) * ((40320 * (Fz ^ 4)) ^ 3))) + ((1752 * (G4z ^ 2)) * ((40320 * (Fz ^ 4)) ^ 4))) + ((8585 * G4z) * ((40320 * (Fz ^ 4)) ^ 5))) + (6451 * ((40320 * (Fz ^ 4)) ^ 6))) =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4296582355504620109824000000, -154676964798166323953664000000, 2539280172103230484905984000000, -24902991332504778156539904000000, 159549289189308563158204416000000, -673940425372677187326443520000000, 1672736849480347691916460032000000, -540170630316396344827183104000000, -13999283604252306912772620288000000, 53915285588802441041556799488000000, -1712316966139256252368158720000000, -980747491329049139094371696640000000, 5637725524925772269956286644224000000, -16992983731610655194908333178880000000, 23113693488515887391726653931520000000, 24419705102344714520939590582272000000, -133399606358482296728800223821824000000] := by
  rw [Id_trunc_add, Id_n227, Id_n230]; rfl

theorem R5e_eq : R5e = 0 :=
  IsQ.eq_zero Id_isQ_R5e fun _ hn => Id_eq_zero_of_trunc Id_trunc_R5e (by omega)

theorem I1e_eq : I1e = 0 :=
  IsQ.eq_zero Id_isQ_I1e fun _ hn => Id_eq_zero_of_trunc Id_trunc_I1e (by omega)

theorem I2e_eq : I2e = 0 :=
  IsQ.eq_zero Id_isQ_I2e fun _ hn => Id_eq_zero_of_trunc Id_trunc_I2e (by omega)

theorem I3e_eq : I3e = 0 :=
  IsQ.eq_zero Id_isQ_I3e fun _ hn => Id_eq_zero_of_trunc Id_trunc_I3e (by omega)

theorem Fz_coeff1 : coeff 1 Fz = 1 := by rw [Id_coeff_of_trunc Id_trunc_Fz (by norm_num)]; rfl

theorem G6z_coeff3 : coeff 3 G6z = -120000 := by
  rw [Id_coeff_of_trunc Id_trunc_G6z (by norm_num)]; rfl

theorem B24z_coeff6 : coeff 6 B24z = -10 * 40320 ^ 3 * 60000 ^ 2 := by
  rw [Id_coeff_of_trunc Id_trunc_B24z (by norm_num)]; rfl

theorem K5e_coeff4 :
    coeff 4 (5 * G4z ^ 2 + 5 * 40320 * G4z * Fz ^ 4 - 29 * 40320 ^ 2 * Fz ^ 8) = 5 * 40320 ^ 2 := by
  rw [Id_coeff_of_trunc Id_n199 (by norm_num)]; rfl

theorem Me_coeff12 :
    coeff 12 (G4z ^ 6 + 3 * G4z ^ 5 * (40320 * Fz ^ 4) - 54 * G4z ^ 4 * (40320 * Fz ^ 4) ^ 2
      + 613 * G4z ^ 3 * (40320 * Fz ^ 4) ^ 3 + 1752 * G4z ^ 2 * (40320 * Fz ^ 4) ^ 4
      + 8585 * G4z * (40320 * Fz ^ 4) ^ 5 + 6451 * (40320 * Fz ^ 4) ^ 6) = 40320 ^ 6 := by
  rw [Id_coeff_of_trunc Id_n231 (by norm_num)]; rfl

end EtaCurves.Curve11
