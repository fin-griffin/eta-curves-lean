import EtaCurves.PointCount

/-!
# Rational torsion

A rational point of order `t` with nonzero reduction gives `t ∣ #E(𝔽_p)`.
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace EtaCurves

/-- The curve with coefficients `a₁ a₂ a₃ a₄ a₆` over `ZMod p`. -/
def To_W (a1 a2 a3 a4 a6 : ℤ) (p : ℕ) : WeierstrassCurve (ZMod p) := ⟨a1, a2, a3, a4, a6⟩

theorem To_nonsingular {a1 a2 a3 a4 a6 : ℤ} {p : ℕ} (hΔ : (To_W a1 a2 a3 a4 a6 p).Δ ≠ 0)
    (x y : ZMod p) : (To_W a1 a2 a3 a4 a6 p).toAffine.Nonsingular x y ↔
      y ^ 2 + a1 * x * y + a3 * y = x ^ 3 + a2 * x ^ 2 + a4 * x + a6 := by
  rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, Affine.equation_iff]
  rfl

theorem To_card {a1 a2 a3 a4 a6 : ℤ} {p : ℕ} [Fact p.Prime]
    (hΔ : (To_W a1 a2 a3 a4 a6 p).Δ ≠ 0) :
    Nat.card (To_W a1 a2 a3 a4 a6 p).toAffine.Point = Np a1 a2 a3 a4 a6 p := by
  rw [Nat.card_congr (To_W a1 a2 a3 a4 a6 p).toAffine.nonsingularPointEquiv, Np]
  have e : WithZero {xy : ZMod p × ZMod p //
        (To_W a1 a2 a3 a4 a6 p).toAffine.Nonsingular xy.1 xy.2} ≃
      Option {xy : ZMod p × ZMod p // xy.2 ^ 2 + a1 * xy.1 * xy.2 + a3 * xy.2 =
        xy.1 ^ 3 + a2 * xy.1 ^ 2 + a4 * xy.1 + a6} :=
    Equiv.optionCongr (Equiv.subtypeEquivRight (fun xy => To_nonsingular hΔ xy.1 xy.2))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option]

theorem To_dvd {a1 a2 a3 a4 a6 : ℤ} {p : ℕ} [Fact p.Prime]
    (hΔ : (To_W a1 a2 a3 a4 a6 p).Δ ≠ 0) {n : ℕ}
    (P : (To_W a1 a2 a3 a4 a6 p).toAffine.Point) (hP : addOrderOf P = n) :
    n ∣ Np a1 a2 a3 a4 a6 p := by
  rw [← To_card hΔ, ← hP]
  exact addOrderOf_dvd_natCard P

/-- A point of prime order `q` gives `q ∣ Np`. -/
theorem To_dvd_prime {a1 a2 a3 a4 a6 : ℤ} {p : ℕ} [Fact p.Prime]
    (hΔ : (To_W a1 a2 a3 a4 a6 p).Δ ≠ 0) {q : ℕ} [Fact q.Prime]
    (P : (To_W a1 a2 a3 a4 a6 p).toAffine.Point) (h : q • P = 0) (hne : P ≠ 0) :
    q ∣ Np a1 a2 a3 a4 a6 p :=
  To_dvd hΔ P (addOrderOf_eq_prime h hne)

/-- A point `P` such that `2P` has order 2 gives `4 ∣ Np`. -/
theorem To_dvd_four {a1 a2 a3 a4 a6 : ℤ} {p : ℕ} [Fact p.Prime]
    (hΔ : (To_W a1 a2 a3 a4 a6 p).Δ ≠ 0)
    (P Q : (To_W a1 a2 a3 a4 a6 p).toAffine.Point) (h2 : P + P = Q) (hQ : Q + Q = 0)
    (hne : Q ≠ 0) : 4 ∣ Np a1 a2 a3 a4 a6 p := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine To_dvd hΔ P (n := 2 ^ (1 + 1)) (addOrderOf_eq_prime_pow ?_ ?_)
  · rw [pow_one, two_nsmul, h2]; exact hne
  · rw [show 2 ^ (1 + 1) = 2 + 2 by norm_num, add_nsmul, two_nsmul, h2, hQ]

theorem To_some_eq {W : WeierstrassCurve (ZMod p)} {x y x' y' : ZMod p}
    (h : W.toAffine.Nonsingular x y)
    (h' : W.toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy; rfl

theorem To_prime_mem {p a b c d : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have hp' := hp.prime
  rcases hp'.dvd_or_dvd h with h | h
  · rcases hp'.dvd_or_dvd h with h | h
    · rcases hp'.dvd_or_dvd h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp'.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp'.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp'.dvd_of_dvd_pow h))))
  · exact Or.inr (Or.inr (Or.inr
      ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp'.dvd_of_dvd_pow h))))

/-- `2^a 3^b 5^c 7^d` is nonzero in `ZMod p` under the condition `hN`. -/
theorem To_ne {p : ℕ} [hp : Fact p.Prime] (a b c d : ℕ)
    (hN : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 → ¬ p ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    ((2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hN (To_prime_mem hp.out h) h

theorem To_two_ne (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have := To_ne (p := p) 1 0 0 0 (by rintro (rfl | rfl | rfl | rfl) <;> norm_num at *)
  simpa using this

/-- If `2P = -P`, then `P` has order 3. -/
theorem To_three_dvd {a1 a2 a3 a4 a6 : ℤ} {p : ℕ} [Fact p.Prime]
    (hΔ : (To_W a1 a2 a3 a4 a6 p).Δ ≠ 0)
    (P : (To_W a1 a2 a3 a4 a6 p).toAffine.Point) (h2 : P + P = -P) (hne : P ≠ 0) :
    3 ∣ Np a1 a2 a3 a4 a6 p := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine To_dvd_prime hΔ P ?_ hne
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, h2, one_nsmul, neg_add_cancel]

end EtaCurves
