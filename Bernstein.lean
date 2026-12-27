import Differences
import Homogeneous

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace BinomialPowers

/-!
# The Bernstein transform

Taking the derivative replaces the data by forward differences.
We turn Rolle's theorem into a bound with multiplicities, requiring
only a single Bernstein polynomial of differences to have no real zero.
-/

def bern : ℕ → (ℝ → ℝ) → ℝ → ℝ[X]
  | 0, f, b => C (f b)
  | n+1, f, b => X * bern n f (b+1) + (1-X) * bern n f b

lemma bern_eval (n : ℕ) (f : ℝ → ℝ) (b x : ℝ) :
    (bern (n+1) f b).eval x =
      x * (bern n f (b+1)).eval x + (1-x) * (bern n f b).eval x := by
  rw [bern, eval_add, eval_mul, eval_X, eval_mul, eval_sub, eval_one, eval_X]

lemma bern_one (n : ℕ) (f : ℝ → ℝ) (b : ℝ) :
    (bern n f b).eval 1 = f (b+n) := by
  induction n generalizing b with
  | zero => simp [bern]
  | succ n ih =>
    rw [bern_eval, ih]
    simp [add_comm, add_left_comm]

lemma bern_ne (n : ℕ) (f : ℝ → ℝ) (b : ℝ) (hf : f (b+n) ≠ 0) :
    bern n f b ≠ 0 := by
  intro he
  exact hf (by rw [← bern_one n f b, he, eval_zero])

lemma bern_homog (n : ℕ) (f : ℝ → ℝ) (b : ℝ) :
    bern n f b = homog n X (X-1) (alt n f b) := by
  apply after_one_ext
  intro x hx
  have hne : eval x (X-1) ≠ 0 := by rw [eval_sub,eval_X,eval_one]; linarith
  rw [eval_homog (alt_degree n f b) _ _ hne, eval_sub, eval_X, eval_one]
  induction n generalizing b with
  | zero => simp [bern, alt]
  | succ n ih =>
    rw [bern_eval, ih, ih, alt, eval_sub, eval_mul, eval_X, pow_succ]
    have : x-1 ≠ 0 := by linarith
    field_simp
    ring

lemma bern_raise (n : ℕ) (f : ℝ → ℝ) (b : ℝ) :
    bern n (raise f) b = bern n f (b+1) - bern n f b := by
  induction n generalizing b with
  | zero => simp [bern,raise]
  | succ n ih =>
    rw [bern, ih, ih, bern, bern]
    ring

lemma bern_derivative (n : ℕ) (f : ℝ → ℝ) (b : ℝ) :
    derivative (bern (n+1) f b) = C ((n:ℝ)+1) * bern n (raise f) b := by
  induction n generalizing b with
  | zero => simp [bern,raise,sub_eq_add_neg]
  | succ n ih =>
    rw [bern, derivative_add, derivative_mul, derivative_mul,
      derivative_sub, derivative_one, derivative_X, ih, ih,
      bern, bern, bern, Nat.cast_succ]
    rw [bern_raise, bern_raise]
    simp only [map_add,map_one]
    ring

lemma bern_difference (n m : ℕ) (f : ℝ → ℝ) (b x : ℝ) :
    (bern n (diff m f) b).eval x =
      diff m (fun y => (bern n f y).eval x) b := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    have he : (fun y => (bern n (raise f) y).eval x) =
        raise (fun y => (bern n f y).eval x) := by
      funext y
      rw [bern_raise, eval_sub]
      rfl
    rw [← diff_raise, ih, he, diff_raise]

lemma bern_root_bound (m d : ℕ) (f : ℝ → ℝ) (b : ℝ)
    (h : ∀ x : ℝ, diff m (fun y => (bern d f y).eval x) b ≠ 0) :
    (bern (m+d) f b).roots.card ≤ m := by
  induction m generalizing f with
  | zero =>
    rw [zero_add]
    by_contra! hh
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp hh
    have hn : bern d f b ≠ 0 := fun he => by simp [he] at hx
    exact h x ((mem_roots hn).mp hx)
  | succ m ih =>
    rw [Nat.succ_add]
    apply le_trans (card_roots_le_derivative _)
    rw [bern_derivative, roots_C_mul _ (by positivity)]
    apply Nat.add_le_add_right
    apply ih
    intro x
    rw [← bern_difference, diff_raise, bern_difference]
    exact h x

end BinomialPowers
