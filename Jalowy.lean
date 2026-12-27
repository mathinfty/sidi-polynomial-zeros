import RealCount
import Homogeneous

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace BinomialPowers

/-!
# The conjecture for both ranges of the shift

Jalowy, Kabluchko and Marynych, "Zeros and exponential profiles of
polynomials II", Remark 5.10. The stronger exponent is Schubr's
Conjecture 5, LO-2026-0751. Real.rpow uses the convention 0^0 = 1.

For b > 0 this sufficient condition already follows by conjugate pairing
from Sidi and Lubinsky (1983), Theorem 2.2, with the integral case
attributed there to Sidi (1980). The argument here uses finite
differences and Rolle's theorem.
-/

def J (n : ℕ) (b t : ℝ) : ℝ[X] := alt n (fun u => |u|^t) b

theorem J_sum (n : ℕ) (b t : ℝ) :
    J n b t = ∑ k ∈ range (n+1), C ((-1:ℝ)^(n-k) * n.choose k * |(k:ℝ)+b|^t) * X^k := by
  apply Eq.trans (as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (alt_degree n _ _)))
  apply sum_congr rfl
  intro k hk
  rw [alt_coeff n _ _ k (Nat.le_of_lt_succ (mem_range.mp hk)), add_comm b]

variable {b t : ℝ} {n : ℕ}

lemma J_nonneg (n : ℕ) (hb : 0 ≤ b) (t : ℝ) : J n b t = P n b t := by
  rw [J_sum, P_sum]
  apply sum_congr rfl
  intro k _
  rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+b), add_comm (k:ℝ)]

lemma J_reverse (n : ℕ) (hb : b ≤ -(n:ℝ)) (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (J n b t).eval x = (-x)^n * (P n (-(n:ℝ)-b) t).eval (1/x) := by
  induction n generalizing b with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, sub_eq_neg_add] at hb ⊢
    simp [J, P, alt, abs_of_nonpos hb]
  | succ n ih =>
    rw [Nat.cast_succ] at hb ⊢
    have he : J (n+1) b t = X * J n (b+1) t - J n b t := rfl
    rw [he, eval_sub, eval_mul, eval_X, ih (show b+1 ≤ -(n:ℝ) by linarith),
      ih (show b ≤ -(n:ℝ) by linarith), P_rec, eval_sub, eval_mul, eval_X,
      show -((n:ℝ)+1)-b+1 = -(n:ℝ)-b by ring,
      show -((n:ℝ)+1)-b = -(n:ℝ)-(b+1) by ring, pow_succ]
    field_simp
    ring

lemma J_homog (hn : 0 < n) (hb : b ≤ -(n:ℝ)) (t : ℝ) :
    J n b t = homog n (-1) (-X) (P n (-(n:ℝ)-b) t) := by
  have h := degree_condition hn (show 0 ≤ -(n:ℝ)-b by linarith)
  apply after_one_ext
  intro x hx
  have hx' : x ≠ 0 := by linarith
  have he : eval x (-X) ≠ 0 := by simpa using hx'
  rw [J_reverse n hb t hx',eval_homog (P_natDegree t h).le _ _ he]
  simp

/-- Sufficient exponents, with the sharp threshold n-2. -/
theorem shifted_powers (n : ℕ) (hb : b ≤ -(n:ℝ) ∨ 0 ≤ b)
    (ht : (∃ j : ℕ, t = (j:ℝ)) ∨ (n:ℝ)-2 ≤ t) : (J n b t).Splits := by
  by_cases hs : n ≤ 1
  · exact Splits.of_natDegree_le_one ((alt_degree n _ _).trans hs)
  have hn : 0 < n := by omega
  have hpos (a : ℝ) (ha : 0 ≤ a) : (P n a t).Splits := by
    rcases ht with ⟨j,rfl⟩|h
    · exact int_splits n j hn ha
    · exact schubr (by omega) ha h
  rcases hb with hb|hb
  · have ha : 0 ≤ -(n:ℝ)-b := by linarith
    rw [J_homog hn hb]
    apply homog_splits (P_natDegree t (degree_condition hn ha)) (hpos _ ha)
    · intro x hx
      simp only [eval_neg, eval_X, ne_eq, neg_eq_zero]
      linarith
    · intro r
      apply (natDegree_sub_le _ _).trans
      rw [natDegree_neg, natDegree_one]
      exact max_le (by decide) ((natDegree_C_mul_le _ _).trans (by simp))
  · rw [J_nonneg n hb]
    exact hpos b hb

/-- The original conjecture with the exponent at least n. -/
theorem jalowy_kabluchko_marynych (n : ℕ) (hb : b ∉ Set.Ioo (-(n:ℝ)) 0)
    (ht : (n:ℝ) ≤ t) :
    (∑ k ∈ range (n+1), C ((-1:ℝ)^(n-k) * n.choose k * |(k:ℝ)+b|^t) * X^k).Splits := by
  rw [← J_sum]
  apply shifted_powers n _ (Or.inr (by linarith))
  by_cases h : b ≤ -(n:ℝ)
  · exact Or.inl h
  exact Or.inr (le_of_not_gt (fun h' => hb ⟨lt_of_not_ge h,h'⟩))

#print axioms BinomialPowers.shifted_powers
#print axioms BinomialPowers.jalowy_kabluchko_marynych

end BinomialPowers
