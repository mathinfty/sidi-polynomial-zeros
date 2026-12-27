import Laplace
import Jalowy

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace BinomialPowers

/-!
# The exact number of real roots

For the nonnegative shift, nonintegral powers below the threshold
lose the largest even number of roots allowed by the deficit.
The upper count includes multiplicities. The lower count is distinct.
-/

variable {n m j : ℕ} {b t : ℝ}

theorem count_upper (hn : 0 < n) (hb : 0 ≤ b) (hbt : 0 < b ∨ 0 ≤ t)
    (hm : m ≤ n) (hd : Even (n-m)) (ht : t < (m:ℝ))
    (hi : ∀ r : ℕ, r < m → t ≠ (r:ℝ)) (hp : (P n b t).eval 1 ≠ 0) :
    (P n b t).roots.card ≤ m := by
  have h0 := degree_condition hn hb
  have hnz := bern_ne n (fun u => u^t) b (Real.rpow_pos_of_pos h0 t).ne'
  rw [bern_homog] at hnz
  apply le_trans (homog_count (P_natDegree t h0) hp hnz)
  have h := bern_root_bound m (n-m) (fun u => u^t) b
    (fun x => diff_bern_ne m hd x hb hbt ht hi)
  rwa [Nat.add_sub_of_le hm,bern_homog] at h

lemma exact_by_bounds {p : ℝ[X]} {m : ℕ}
    (hl : m ≤ p.roots.toFinset.card) (hu : p.roots.card ≤ m) :
    p.roots.card = m ∧ p.roots.toFinset.card = m := by
  have hc := Multiset.toFinset_card_le p.roots
  exact ⟨le_antisymm hu (hl.trans hc),le_antisymm (hc.trans hu) hl⟩

lemma odd_remainder (n : ℕ) : Even (n - n%2) := by
  exact ⟨n/2, by omega⟩

theorem negative_count (hn : 0 < n) (hb : 0 < b) (ht : t < 0) :
    (P n b t).roots.card = n % 2 ∧ (P n b t).roots.toFinset.card = n % 2 := by
  apply exact_by_bounds (negative_lower hn hb ht)
  apply count_upper hn hb.le (.inl hb) (by omega) (odd_remainder n)
    (lt_of_lt_of_le ht (Nat.cast_nonneg _))
    (fun r _ => (lt_of_lt_of_le ht (Nat.cast_nonneg r)).ne)
  exact right_ne_zero_of_mul (negative_sign n hb ht).ne'

def realCount (n j : ℕ) := min n (j+1) + (n-(j+1)) % 2

theorem fractional_count (hn : 0 < n) (hb : 0 ≤ b)
    (hl : (j:ℝ) < t) (hr : t < (j:ℝ)+1) :
    (P n b t).roots.card = realCount n j ∧
      (P n b t).roots.toFinset.card = realCount n j := by
  apply exact_by_bounds (frac_lower hn hb hl hr)
  by_cases h : n ≤ j+1
  · rw [min_eq_left h, Nat.sub_eq_zero_of_le h,Nat.zero_mod,add_zero]
    exact (card_roots' _).trans (alt_degree n _ _)
  have hj : j+1 ≤ n := by omega
  rw [min_eq_right hj]
  have ht : 0 ≤ t := (Nat.cast_nonneg _).trans hl.le
  refine count_upper hn hb (.inr ht) (by omega) ?_ ?_ ?_ ?_
  · exact ⟨(n-(j+1))/2,by omega⟩
  · push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ((n-(j+1)) % 2)]
  · intro r _ he
    have h0 : (j:ℝ) < r := hl.trans_eq he
    have h1 : (r:ℝ) < j+1 := he.symm.trans_lt hr
    have h2 : j < r := by exact_mod_cast h0
    have h3 : r < j+1 := by exact_mod_cast h1
    omega
  have hh := endpoint_sign (j+1) (n-(j+1)) hb (.inr ht)
    (by push_cast;linarith) (by push_cast;linarith)
  rw [Nat.add_sub_of_le hj] at hh
  exact right_ne_zero_of_mul hh.ne'

theorem realCount_deficit (n j : ℕ) :
    n - realCount n j = 2 * ((n-(j+1))/2) := by
  unfold realCount
  omega

/-- Exact classification at each nonnegative shift, including
all admissible negative exponents when the shift is positive. -/
theorem schubr_iff (hn : 2 ≤ n) (hb : 0 ≤ b) (hbt : 0 < b ∨ 0 ≤ t) :
    (P n b t).Splits ↔ (∃ j : ℕ, t = (j:ℝ)) ∨ (n:ℝ)-2 ≤ t := by
  have hn' : 0 < n := by omega
  constructor
  · intro hp
    have hc := splits_iff_card_roots.mp hp
    rw [P_natDegree t (degree_condition hn' hb)] at hc
    rcases lt_or_ge t 0 with ht|ht
    · have hh := (negative_count hn' (hbt.resolve_right ht.not_ge) ht).1
      omega
    let j := ⌊t⌋₊
    rcases eq_or_lt_of_le (Nat.floor_le ht) with he|hl
    · exact .inl ⟨j,he.symm⟩
    have hr : t < (j:ℝ)+1 := Nat.lt_floor_add_one t
    have hh : n = realCount n j := hc.symm.trans (fractional_count hn' hb hl hr).1
    have h2 := realCount_deficit n j
    have hj : (n:ℝ) ≤ j+2 := by exact_mod_cast (show n ≤ j+2 by omega)
    exact .inr (by linarith)
  · intro h
    rw [← J_nonneg n hb]
    exact shifted_powers n (.inr hb) h

#print axioms BinomialPowers.negative_count
#print axioms BinomialPowers.fractional_count
#print axioms BinomialPowers.schubr_iff

end BinomialPowers
