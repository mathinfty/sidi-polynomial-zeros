import ExactCount

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace BinomialPowers

/-!
# Exponents at each shift and a sharp obstruction for normalized powers

The sum below is the alternating family of Jalowy, Kabluchko and
Marynych. In particular the exponents excluded by the theorem fail
even at a single fixed shift strictly outside [-n,0].
-/

variable {n : ℕ} {b t : ℝ}

lemma reverse_splits {p : ℝ[X]} (hp : p.Splits) (hd : p.natDegree ≤ n) :
    (homog n (-1) (-X) p).Splits := by
  have hb : ∀ x : ℝ, 1 < x → eval x (-X) ≠ 0 := by
    intro x hx
    simp only [eval_neg, eval_X, ne_eq, neg_eq_zero]
    linarith
  have he : homog n (-1) (-X) p =
      (-X)^(n-p.natDegree) * homog p.natDegree (-1) (-X) p := by
    apply after_one_ext
    intro x hx
    rw [eval_homog hd _ _ (hb x hx), eval_mul, eval_pow,
      eval_homog le_rfl _ _ (hb x hx), ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  rw [he]
  apply Splits.mul
  · exact (Splits.of_natDegree_le_one (show (-X : ℝ[X]).natDegree ≤ 1 by simp)).pow _
  apply homog_splits rfl hp hb
  intro r
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_neg, natDegree_one]
  exact max_le (by decide) ((natDegree_C_mul_le _ _).trans (by simp))

lemma involution (p : ℝ[X]) (hd : p.natDegree ≤ n) :
    homog n (-1) (-X) (homog n (-1) (-X) p) = p := by
  have hd' : (homog n (-1) (-X) p).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    apply natDegree_mul_le.trans
    apply le_trans (Nat.add_le_add (natDegree_C_mul_le _ _) (le_refl _))
    rw [natDegree_pow, natDegree_pow, natDegree_neg, natDegree_neg, natDegree_one, natDegree_X]
    simp
  apply after_one_ext
  intro x hx
  have hx0 : x ≠ 0 := by linarith
  rw [eval_homog hd' _ _ (show eval x (-X) ≠ 0 by simpa using hx0)]
  simp only [eval_neg,eval_one,eval_X,neg_div_neg_eq]
  rw [eval_homog hd _ _ (show eval (1/x) (-X) ≠ 0 by simp [hx0])]
  simp only [eval_neg,eval_one,eval_X,neg_div_neg_eq,one_div_one_div]
  rw [← mul_assoc,← mul_pow,neg_mul_neg,mul_one_div,div_self hx0,one_pow,one_mul]

def exponents (n : ℕ) (t : ℝ) : Prop :=
  (∃ j : ℕ, t = (j:ℝ)) ∨ (n:ℝ)-2 ≤ t

/-- Both ranges of the shift. Negative exponents are allowed exactly
where the bases in the binomial sum are all nonzero. -/
theorem shifted_iff (hn : 2 ≤ n) (hb : b ∉ Set.Ioo (-(n:ℝ)) 0)
    (hbt : (b ≠ 0 ∧ b ≠ -(n:ℝ)) ∨ 0 ≤ t) :
    (J n b t).Splits ↔ exponents n t := by
  by_cases h : 0 ≤ b
  · rw [J_nonneg n h]
    exact schubr_iff hn h (hbt.imp_left (fun ne => lt_of_le_of_ne h ne.1.symm))
  have hb' : b ≤ -(n:ℝ) := le_of_not_gt (fun g => hb ⟨g,lt_of_not_ge h⟩)
  have ha : 0 ≤ -(n:ℝ)-b := by linarith
  refine ⟨fun hp => ?_, shifted_powers n (Or.inl hb')⟩
  have hc := degree_condition (show 0 < n by omega) ha
  have hd : (J n b t).natDegree ≤ n := alt_degree _ _ _
  have hs := reverse_splits hp hd
  rw [J_homog (by omega) hb', involution _ (P_natDegree t hc).le] at hs
  exact (schubr_iff hn ha (hbt.imp_left fun ne =>
    sub_pos.mpr (lt_of_le_of_ne hb' ne.2))).mp hs

theorem alternating_binomial (hn : 2 ≤ n) (hb : b ∉ Set.Ioo (-(n:ℝ)) 0)
    (hbt : (b ≠ 0 ∧ b ≠ -(n:ℝ)) ∨ 0 ≤ t) :
    (∑ k ∈ range (n+1), C ((-1:ℝ)^(n-k) * n.choose k * |(k:ℝ)+b|^t) * X^k).Splits ↔
      ((∃ j : ℕ, t = (j:ℝ)) ∨ (n:ℝ)-2 ≤ t) := by
  rw [← J_sum]
  exact shifted_iff hn hb hbt

#print axioms BinomialPowers.alternating_binomial

end BinomialPowers
