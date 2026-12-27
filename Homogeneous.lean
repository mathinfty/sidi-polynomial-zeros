import Alternating

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace BinomialPowers

/-!
# A change of variable

Homogenize a polynomial to order n, then evaluate at the pair
of affine polynomials A,B. Two uses are inversion and the map
x ↦ x/(x-1). The latter preserves all finite real roots with
multiplicity if 1 is not a zero.
-/

def homog (n : ℕ) (A B p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range (n+1), C (p.coeff k) * A^k * B^(n-k)

variable {p A B : ℝ[X]} {n : ℕ}

lemma eval_homog (hp : p.natDegree ≤ n) (A B : ℝ[X]) {x : ℝ} (hb : B.eval x ≠ 0) :
    (homog n A B p).eval x = B.eval x ^ n * p.eval (A.eval x / B.eval x) := by
  have he := congrArg (Polynomial.eval (A.eval x / B.eval x))
    (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp))
  rw [eval_finsetSum] at he
  rw [homog, eval_finsetSum, he, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [eval_mul, eval_pow, eval_X, eval_C, div_pow]
  have hpow : B.eval x ^ n = B.eval x ^ (n-k) * B.eval x ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hpow]
  field_simp

lemma after_one_ext {p q : ℝ[X]} (he : ∀ x : ℝ, 1 < x → p.eval x = q.eval x) :
    p = q :=
  eq_of_infinite_eval_eq p q ((Set.Ioi_infinite (1:ℝ)).mono (fun x hx => he x hx))

lemma homog_factor (hp : p.natDegree ≤ n) (r : ℝ)
    (hb : ∀ x : ℝ, 1 < x → B.eval x ≠ 0) :
    homog (n+1) A B ((X - C r) * p) = (A - C r * B) * homog n A B p := by
  have hd : ((X - C r) * p).natDegree ≤ n+1 :=
    natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
  apply after_one_ext
  intro x hx
  rw [eval_homog hd _ _ (hb x hx), eval_mul, eval_sub, eval_X, eval_C, eval_mul,
    eval_sub, eval_mul, eval_C, eval_homog hp _ _ (hb x hx), pow_succ]
  have := hb x hx
  field_simp

lemma factor_data {r : ℝ} (hd : ((X - C r) * p).natDegree = n+1) :
    p ≠ 0 ∧ p.natDegree = n := by
  have h : p ≠ 0 := fun he => by simp [he] at hd
  rw [natDegree_mul (X_sub_C_ne_zero _) h, natDegree_X_sub_C] at hd
  exact ⟨h, by omega⟩

lemma homog_splits (hd : p.natDegree = n) (hp : p.Splits)
    (hb : ∀ x : ℝ, 1 < x → B.eval x ≠ 0)
    (hli : ∀ r : ℝ, (A - C r * B).natDegree ≤ 1) :
    (homog n A B p).Splits := by
  induction n generalizing p with
  | zero =>
    simp [homog]
  | succ n ih =>
    have hd' : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by omega)
    have hp' : p ≠ 0 := fun h => by simp [h] at hd
    obtain ⟨r,hr⟩ := hp.exists_eval_eq_zero hd'.ne'
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot r from hr)
    have h := (factor_data hd).2
    rw [homog_factor h.le r hb]
    exact (Splits.of_natDegree_le_one (hli r)).mul
      (ih h (hp.of_dvd hp' (dvd_mul_left _ _)))

lemma homog_count (hd : p.natDegree = n) (hp : p.eval 1 ≠ 0)
    (hq : homog n X (X-1) p ≠ 0) :
    p.roots.card ≤ (homog n X (X-1) p).roots.card := by
  induction n generalizing p with
  | zero =>
    apply le_trans (card_roots' p)
    rw [hd]
    exact Nat.zero_le _
  | succ n ih =>
    by_cases hh : p.roots = 0
    · simp [hh]
    have hp' : p ≠ 0 := fun h => by simp [h] at hd
    obtain ⟨r,hr⟩ := Multiset.exists_mem_of_ne_zero hh
    obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr ((mem_roots hp').mp hr)
    have hdq := (factor_data hd).2
    rw [eval_mul, eval_sub, eval_X, eval_C] at hp
    have hr1 := left_ne_zero_of_mul hp
    have hfac : X - C r * (X-1) =
        C (1-r) * (X - C (-r / (1-r))) := by
      rw [mul_sub (C (1-r)), ← map_mul, mul_div_cancel₀ _ hr1]
      simp only [map_sub, map_neg, map_one]
      ring
    have hb : ∀ x : ℝ, 1 < x → eval x (X-1) ≠ 0 :=
      fun x hx => by rw [eval_sub, eval_X, eval_one]; exact (sub_pos.mpr hx).ne'
    rw [homog_factor hdq.le r hb, hfac] at hq ⊢
    have h := ih hdq (right_ne_zero_of_mul hp) (right_ne_zero_of_mul hq)
    rw [roots_mul hp', roots_mul hq, roots_C_mul _ hr1, roots_X_sub_C, roots_X_sub_C,
      Multiset.card_add, Multiset.card_add, Multiset.card_singleton, Multiset.card_singleton]
    exact Nat.add_le_add_left h _

end BinomialPowers
