import Crossings
import Mathlib.Topology.Algebra.Order.Polynomial

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace BinomialPowers

/-!
# Lower counts and the conjectured sufficient exponent

The count on [0,1) comes from the sign argument. At a nonintegral
exponent there is an additional root after 1 whenever the degree
deficit is odd. At a nonnegative integer we count the roots at 1.
-/

open Filter
variable {p : ℝ[X]} {n j d k : ℕ} {b t : ℝ}

lemma degree_condition (hn : 0 < n) (hb : 0 ≤ b) : 0 < b+n :=
  add_pos_of_nonneg_of_pos hb (by exact_mod_cast hn)

lemma root_after_one (hn : 0 < n) (hb : 0 ≤ b)
    (he : (P n b t).eval 1 < 0) :
    ∃ x : ℝ, 1 < x ∧ (P n b t).eval x = 0 := by
  have h := degree_condition hn hb
  have hd : 0 < (P n b t).degree := by
    rw [← natDegree_pos_iff_degree_pos, P_natDegree t h]
    exact hn
  have hl : 0 ≤ (P n b t).leadingCoeff := by
    rw [P_leadingCoeff t h]
    exact (Real.rpow_pos_of_pos h _).le
  have hp := tendsto_atTop_of_leadingCoeff_nonneg hd hl
  obtain ⟨x,hx,hx'⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (hp.eventually_gt_atTop 0)).exists
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Ioo hx.le (P n b t).continuous.continuousOn
    (show 0 ∈ Set.Ioo ((P n b t).eval 1) ((P n b t).eval x) from ⟨he,hx'⟩)
  exact ⟨y,hy.1,hy'⟩

lemma marks_finset (h : Marks (P n b t) k (firstSign n) 0)
    (hb : 0 ≤ b) (hn : 0 < n) :
    ∃ u : Finset ℝ, u.card = k ∧ u ⊆ (P n b t).roots.toFinset ∧
      ∀ x ∈ u, 0 ≤ x ∧ x < 1 := by
  obtain ⟨u,hu,he⟩ := h.roots (firstSign_zero n hb t)
  refine ⟨u,hu,?_,fun x hx => ⟨(he x hx).1,(he x hx).2.1⟩⟩
  intro x hx
  exact Multiset.mem_toFinset.mpr
    ((mem_roots (P_ne t (degree_condition hn hb))).mpr (he x hx).2.2)

lemma int_splits (n j : ℕ) (hn : 0 < n) (hb : 0 ≤ b) :
    (P n b (j:ℝ)).Splits := by
  classical
  let p := P n b (j:ℝ)
  have hc := degree_condition hn hb
  have hp : p ≠ 0 := P_ne _ hc
  obtain ⟨u,hu,hs,hi⟩ := marks_finset (marks_int n j hb) hb hn
  have h1 : n-j ≤ p.roots.count 1 := by
    rw [count_roots, le_rootMultiplicity_iff hp, map_one]
    exact one_divides n j hb
  have hle : u.val + Multiset.replicate (n-j) 1 ≤ p.roots := by
    apply Multiset.le_iff_count.mpr
    intro x
    rw [Multiset.count_add]
    by_cases hx : x = 1
    · subst x
      have hn1 : (1:ℝ) ∉ u.val := fun he => (hi _ he).2.false
      simpa [Multiset.count_eq_zero.mpr hn1] using h1
    have hn1 : x ∉ Multiset.replicate (n-j) (1:ℝ) :=
      fun he => hx (Multiset.mem_replicate.mp he).2
    rw [Multiset.count_eq_zero.mpr hn1, add_zero]
    by_cases hxu : x ∈ u.val
    · rw [Multiset.count_eq_one_of_mem u.nodup hxu]
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hs hxu))
    rw [Multiset.count_eq_zero.mpr hxu]
    exact Nat.zero_le _
  have hcard := Multiset.card_le_card hle
  rw [Multiset.card_add, Multiset.card_replicate, ← Finset.card_def, hu] at hcard
  apply splits_iff_card_roots.mpr
  apply le_antisymm (card_roots' _)
  change p.natDegree ≤ p.roots.card
  rw [show p.natDegree = n from P_natDegree _ hc]
  omega

lemma deficit_sign (hd : d % 2 = 1) : (-1:ℝ)^d = -1 := by
  rw [show d = 2 * (d/2) + 1 by omega, pow_succ, pow_mul]
  norm_num

lemma marked_count (h : Marks (P n b t) k (firstSign n) 0)
    (hn : 0 < n) (hb : 0 ≤ b) (he : 0 < (-1:ℝ)^d * (P n b t).eval 1) :
    k + d % 2 ≤ (P n b t).roots.toFinset.card := by
  obtain ⟨u,hu,hs,hi⟩ := marks_finset h hb hn
  rcases Nat.mod_two_eq_zero_or_one d with h0|h1
  · rw [h0,add_zero,← hu]
    exact card_le_card hs
  rw [deficit_sign h1, neg_one_mul] at he
  obtain ⟨x,hx,hpx⟩ := root_after_one hn hb (neg_pos.mp he)
  have hx' : x ∉ u := fun e => (hi _ e).2.not_ge hx.le
  rw [h1,← hu,← card_insert_of_notMem hx']
  apply card_le_card
  apply insert_subset _ hs
  exact Multiset.mem_toFinset.mpr
    ((mem_roots (P_ne t (degree_condition hn hb))).mpr hpx)

lemma frac_lower (hn : 0 < n) (hb : 0 ≤ b)
    (hl : (j:ℝ) < t) (hr : t < (j:ℝ)+1) :
    min n (j+1) + (n-(j+1)) % 2 ≤ (P n b t).roots.toFinset.card := by
  have hm := marks_frac n j hb hl hr
  by_cases h : n ≤ j+1
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_mod, add_zero]
    obtain ⟨u,hu,hs,_⟩ := marks_finset hm hb hn
    rw [← hu]
    exact card_le_card hs
  apply marked_count hm hn hb
  have ht : 0 ≤ t := (Nat.cast_nonneg j).trans hl.le
  have he := endpoint_sign (j+1) (n-(j+1)) hb (Or.inr ht)
    (by push_cast; linarith) (by push_cast; linarith)
  rwa [show j+1+(n-(j+1)) = n by omega] at he

lemma negative_lower (hn : 0 < n) (hb : 0 < b) (ht : t < 0) :
    n % 2 ≤ (P n b t).roots.toFinset.card := by
  have h : Marks (P n b t) 0 (firstSign n) 0 := trivial
  simpa only [zero_add] using marked_count h hn hb.le (negative_sign n hb ht)

/-- The sharp universal sufficient exponent in the alternating family.
This includes a possible zero root at shift zero. -/
theorem schubr (hn : 2 ≤ n) (hb : 0 ≤ b) (ht : (n:ℝ)-2 ≤ t) :
    (P n b t).Splits := by
  have hn' : 0 < n := by omega
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : 0 ≤ t := by linarith
  let j := ⌊t⌋₊
  rcases eq_or_lt_of_le (Nat.floor_le ht0) with he|hl
  · rw [← he]
    exact int_splits n _ hn' hb
  have hr : t < (j:ℝ)+1 := Nat.lt_floor_add_one t
  have hj : n < j+3 := by exact_mod_cast (show (n:ℝ) < (j:ℝ)+3 by linarith)
  have hu := (frac_lower hn' hb hl hr).trans (Multiset.toFinset_card_le _)
  rw [splits_iff_card_roots]
  apply le_antisymm (card_roots' _)
  rw [P_natDegree t (degree_condition hn' hb)]
  change min n (j+1) + (n-(j+1)) % 2 ≤ _ at hu
  omega

#print axioms BinomialPowers.schubr

end BinomialPowers
