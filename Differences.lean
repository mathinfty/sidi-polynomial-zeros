import Alternating

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace BinomialPowers

/-!
# The sign at one

On the interval (j-1,j) the first j differences are positive.
Every further forward difference reverses the sign. We use a
one-step mean value argument which also applies at a zero shift.
-/

variable {f g : ℝ → ℝ} {b t : ℝ}

lemma diff_cont (n : ℕ) (h : ∀ x, b ≤ x → ContinuousAt f x) :
    ContinuousAt (diff n f) b := by
  induction n generalizing b with
  | zero => exact h b le_rfl
  | succ n ih =>
    have h₁ := (ih (b := b+1) fun x hx => h x (by linarith)).comp
      (x := b) ((continuousAt_id' b).add_const 1)
    exact h₁.sub (ih h)

lemma diff_deriv (n : ℕ) (h : ∀ x, b ≤ x → HasDerivAt f (g x) x) :
    HasDerivAt (diff n f) (diff n g b) b := by
  induction n generalizing b with
  | zero => exact h b le_rfl
  | succ n ih =>
    have h₁ := ih (b := b+1) fun x hx => h x (by linarith)
    exact (h₁.comp_add_const b 1).sub (ih h)

lemma diff_mean (n : ℕ)
    (hc : ∀ x, b ≤ x → ContinuousAt f x)
    (hd : ∀ x, b < x → HasDerivAt f (t * g x) x) :
    ∃ y : ℝ, b < y ∧ diff (n+1) f b = t * diff n g y := by
  have h1 : ContinuousOn (diff n f) (Set.Icc b (b+1)) := by
    intro x hx
    exact (diff_cont n fun y hy => hc y (hx.1.trans hy)).continuousWithinAt
  have h2 : ∀ x ∈ Set.Ioo b (b+1), HasDerivAt (diff n f) (t * diff n g x) x := by
    intro x hx
    rw [← diff_const_mul]
    exact diff_deriv n fun y hy => hd y (lt_of_lt_of_le hx.1 hy)
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope _ _ (by linarith : b < b+1) h1 h2
  refine ⟨y,hy.1,?_⟩
  rw [diff, he, add_sub_cancel_left, div_one]

lemma power_mean (n : ℕ) (hb : 0 ≤ b) (hbt : 0 < b ∨ 0 ≤ t) :
    ∃ y : ℝ, b < y ∧
      (P (n+1) b t).eval 1 = t * (P n y (t-1)).eval 1 := by
  obtain ⟨y,hy,he⟩ := diff_mean (b := b) (t := t) (f := fun u => u^t)
    (g := fun u => u^(t-1)) n
    (fun x hx => Real.continuousAt_rpow_const x t (hbt.imp_left (fun h => (h.trans_le hx).ne')))
    (fun x hx => Real.hasDerivAt_rpow_const (.inl (hb.trans_lt hx).ne'))
  refine ⟨y,hy,?_⟩
  rwa [P, P, ← diff_alt, ← diff_alt]

lemma negative_sign (n : ℕ) (hb : 0 < b) (ht : t < 0) :
    0 < (-1:ℝ)^n * (P n b t).eval 1 := by
  induction n generalizing b t with
  | zero => simpa [P, alt] using Real.rpow_pos_of_pos hb t
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := power_mean (t := t) n hb.le (.inl hb)
    rw [he, pow_succ, show (-1:ℝ)^n * -1 * (t * (P n y (t-1)).eval 1) =
      (-t) * ((-1:ℝ)^n * (P n y (t-1)).eval 1) by ring]
    exact mul_pos (neg_pos.mpr ht) (ih (hb.trans hy) (by linarith))

theorem endpoint_sign (m d : ℕ) (hb : 0 ≤ b) (hbt : 0 < b ∨ 0 ≤ t)
    (hl : (m:ℝ)-1 < t) (hr : t < (m:ℝ)) :
    0 < (-1:ℝ)^d * (P (m+d) b t).eval 1 := by
  induction m generalizing b t with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at hr ⊢
    exact negative_sign d (hbt.resolve_right hr.not_ge) hr
  | succ m ih =>
    rw [Nat.cast_succ] at hl hr
    have ht : 0 < t := by linarith
    rw [Nat.succ_add]
    obtain ⟨y,hy,he⟩ := power_mean (t := t) (m+d) hb hbt
    have hy' := hb.trans_lt hy
    rw [he, mul_left_comm]
    exact mul_pos ht (ih hy'.le (.inl hy') (by linarith) (by linarith))

lemma endpoint_nat_zero {n j : ℕ} (hn : j < n) (hb : 0 ≤ b) :
    (P n b (j:ℝ)).eval 1 = 0 := by
  induction j generalizing n b with
  | zero =>
    rw [Nat.cast_zero, P_zero, eval_pow, eval_sub, eval_X, eval_one, sub_self]
    exact zero_pow (by omega)
  | succ j ih =>
    rcases n with _|n
    · omega
    obtain ⟨y,hy,he⟩ := power_mean (t := (↑(j+1) : ℝ)) n hb (.inr (by positivity))
    rw [he, Nat.cast_succ, add_sub_cancel_right, ih (by omega) (hb.trans hy.le), mul_zero]

end BinomialPowers
