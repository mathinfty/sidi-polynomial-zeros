import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace BinomialPowers

/-!
# Alternating binomial sums

We use real polynomials and count roots with multiplicity. The recursion
is convenient for both the power raising operator and the change of
variable to the Bernstein basis.
-/

def alt : ℕ → (ℝ → ℝ) → ℝ → ℝ[X]
  | 0, f, b => C (f b)
  | n+1, f, b => X * alt n f (b+1) - alt n f b

def P (n : ℕ) (b t : ℝ) : ℝ[X] := alt n (fun u => u^t) b

lemma alt_degree (n : ℕ) (f : ℝ → ℝ) (b : ℝ) : (alt n f b).natDegree ≤ n := by
  induction n generalizing b with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt]
    apply le_trans (natDegree_sub_le _ _)
    apply max_le
    · apply le_trans natDegree_mul_le
      rw [natDegree_X, add_comm]
      exact Nat.add_le_add_right (ih _) _
    · exact (ih b).trans (by omega)

lemma alt_coeff (n : ℕ) (f : ℝ → ℝ) (b : ℝ) (k : ℕ) (hk : k ≤ n) :
    (alt n f b).coeff k = (-1:ℝ)^(n-k) * n.choose k * f (b+k) := by
  induction n generalizing b k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [alt]
  | succ n ih =>
    rw [alt, coeff_sub]
    cases k with
    | zero =>
      rw [ih b 0 (by omega)]
      simp [pow_succ]
    | succ k =>
      rw [coeff_X_mul, ih (b+1) k (by omega), Nat.succ_sub_succ_eq_sub,
        Nat.choose_succ_succ, Nat.cast_add, Nat.cast_succ,
        show b + 1 + k = b + ((k:ℝ) + 1) by ring]
      rcases eq_or_lt_of_le (show k ≤ n by omega) with rfl|h
      · rw [coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (alt_degree _ _ _) (Nat.lt_succ_self _)),
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)]
        simp
      · rw [ih b (k+1) h, Nat.cast_succ,
          show n-k = n-(k+1)+1 by omega, pow_succ]
        ring

theorem P_sum (n : ℕ) (b t : ℝ) :
    P n b t = ∑ k ∈ range (n+1), C ((-1:ℝ)^(n-k) * n.choose k * (b+k)^t) * X^k := by
  apply Eq.trans (as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (alt_degree n _ _)))
  apply sum_congr rfl
  intro k hk
  rw [alt_coeff n _ _ k (Nat.le_of_lt_succ (mem_range.mp hk))]

lemma P_coeff_top (n : ℕ) (b t : ℝ) :
    (P n b t).coeff n = (b+n)^t := by
  rw [P, alt_coeff n _ _ n le_rfl]
  simp

lemma P_zero_eval (n : ℕ) (b t : ℝ) :
    (P n b t).eval 0 = (-1)^n * b^t := by
  rw [← coeff_zero_eq_eval_zero, P, alt_coeff n _ _ 0 (Nat.zero_le _)]
  simp

lemma P_natDegree {b : ℝ} (t : ℝ) {n : ℕ} (h : 0 < b + n) :
    (P n b t).natDegree = n := by
  apply le_antisymm (alt_degree n _ _)
  apply le_natDegree_of_ne_zero
  change (P n b t).coeff n ≠ 0
  rw [P_coeff_top]
  exact (Real.rpow_pos_of_pos h t).ne'

lemma P_ne {b : ℝ} (t : ℝ) {n : ℕ} (h : 0 < b+n) : P n b t ≠ 0 := by
  intro hp
  have he := P_coeff_top n b t
  rw [hp, coeff_zero] at he
  exact (Real.rpow_pos_of_pos h t).ne he

lemma P_leadingCoeff {b : ℝ} (t : ℝ) {n : ℕ} (h : 0 < b+n) :
    (P n b t).leadingCoeff = (b+n)^t := by
  rw [leadingCoeff, P_natDegree t h, P_coeff_top]

lemma P_rec (n : ℕ) (b t : ℝ) :
    P (n+1) b t = X * P n (b+1) t - P n b t := rfl

lemma P_zero (n : ℕ) (b : ℝ) : P n b 0 = (X - 1)^n := by
  induction n generalizing b with
  | zero => simp [P,alt]
  | succ n ih =>
    rw [P_rec, ih, ih, pow_succ]
    ring

lemma P_euler (n : ℕ) {b : ℝ} (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    P n b (t+1) = X * derivative (P n b t) + C b * P n b t := by
  induction n generalizing b with
  | zero =>
    rcases eq_or_lt_of_le hb with rfl|hp
    · simp [P,alt,Real.zero_rpow (by linarith : t+1 ≠ 0)]
    simp [P,alt,Real.rpow_add_one hp.ne', mul_comm]
  | succ n ih =>
    rw [P_rec, ih (show 0 ≤ b+1 by linarith), ih hb, P_rec,
      derivative_sub, derivative_mul, derivative_X, map_add, map_one]
    ring

lemma alt_sub (n : ℕ) (f g : ℝ → ℝ) (b : ℝ) :
    alt n (fun u => f u - g u) b = alt n f b - alt n g b := by
  induction n generalizing b with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt, ih, ih, alt, alt]
    ring

lemma alt_derivative (n : ℕ) (f : ℝ → ℝ) (b : ℝ) :
    derivative (alt (n+1) f b) = C ((n:ℝ)+1) * alt n f (b+1) := by
  induction n generalizing b with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt, derivative_sub, derivative_mul, derivative_X,
      ih, ih, alt, Nat.cast_succ]
    simp only [map_add, map_one]
    ring

lemma P_derivative (n : ℕ) (b t : ℝ) :
    derivative (P (n+1) b t) = C ((n:ℝ)+1) * P n (b+1) t :=
  alt_derivative n _ b

def diff : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, b => f b
  | n+1, f, b => diff n f (b+1) - diff n f b

lemma diff_alt (n : ℕ) (f : ℝ → ℝ) (b : ℝ) :
    diff n f b = (alt n f b).eval 1 := by
  induction n generalizing b with
  | zero => simp [diff,alt]
  | succ n ih =>
    rw [alt, eval_sub, eval_mul, eval_X, one_mul, diff, ih, ih]

lemma diff_shift (n : ℕ) (f : ℝ → ℝ) (b : ℝ) :
    diff n (fun x => f (x+1)) b = diff n f (b+1) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [diff, ih, ih, diff]

lemma diff_sub (n : ℕ) (f g : ℝ → ℝ) (b : ℝ) :
    diff n (fun u => f u - g u) b = diff n f b - diff n g b := by
  rw [diff_alt, alt_sub, eval_sub, ← diff_alt, ← diff_alt]

def raise (f : ℝ → ℝ) : ℝ → ℝ := fun u => f (u+1) - f u

lemma diff_raise (n : ℕ) (f : ℝ → ℝ) : diff n (raise f) = diff (n+1) f := by
  funext b
  unfold raise
  rw [diff_sub, diff_shift, diff]

lemma diff_const_mul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (b : ℝ) :
    diff n (fun u => c * f u) b = c * diff n f b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [diff, ih, ih, diff, mul_sub]

end BinomialPowers
