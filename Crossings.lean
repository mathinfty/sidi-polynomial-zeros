import Differences

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace BinomialPowers

/-!
# Alternating signs and a weighted Rolle argument

Marks are strictly ordered points before 1 at which p has the
indicated alternating signs, starting with a positive value of s p.
-/

def Marks (p : ℝ[X]) : ℕ → ℝ → ℝ → Prop
  | 0, _, _ => True
  | k+1, s, a => ∃ x : ℝ, a < x ∧ x < 1 ∧ 0 < s * p.eval x ∧ Marks p k (-s) x

variable {p : ℝ[X]} {n k : ℕ} {a b t s : ℝ}

lemma Marks.mono (h : Marks p k s b) (hab : a ≤ b) : Marks p k s a := by
  rcases k with _|k
  · trivial
  obtain ⟨x,hx,hx',hp,hm⟩ := h
  exact ⟨x,hab.trans_lt hx,hx',hp,hm⟩

lemma Marks.roots (h : Marks p k s a) (ha : s * p.eval a ≤ 0) :
    ∃ u : Finset ℝ, u.card = k ∧ ∀ x ∈ u, a ≤ x ∧ x < 1 ∧ p.eval x = 0 := by
  induction k generalizing a s with
  | zero => exact ⟨∅,rfl, by simp⟩
  | succ k ih =>
    obtain ⟨b,hab,hb,hp,hm⟩ := h
    have hs : s ≠ 0 := left_ne_zero_of_mul (ne_of_gt hp)
    obtain ⟨x,⟨hx,hx'⟩,he⟩ := intermediate_value_Ico hab.le
      (continuous_const.mul p.continuous).continuousOn (show 0 ∈ Set.Ico
        (s * p.eval a) (s * p.eval b) from ⟨ha,hp⟩)
    have hpx : p.eval x = 0 := (mul_eq_zero.mp he).resolve_left hs
    obtain ⟨u,hu,he'⟩ := ih hm (by linarith)
    have hxu : x ∉ u := fun hxu => hx'.not_ge (he' x hxu).1
    refine ⟨insert x u, by rw [card_insert_of_notMem hxu,hu], ?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨hx,hx'.trans hb,hpx⟩
    exact ⟨hab.le.trans (he' z hz).1,(he' z hz).2⟩

lemma left_point (ha : a < 1) (h : 0 < s * p.eval 1) :
    ∃ x : ℝ, a < x ∧ x < 1 ∧ 0 < s * p.eval x := by
  obtain ⟨y,hy,hy'⟩ := exists_between ha
  by_cases hp : 0 < s * p.eval y
  · exact ⟨y,hy,hy',hp⟩
  obtain ⟨d,hd,hd'⟩ := exists_between h
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := intermediate_value_Ioo hy'.le
    (continuous_const.mul p.continuous).continuousOn
    (show d ∈ Set.Ioo (s * p.eval y) (s * p.eval 1) from
      ⟨(le_of_not_gt hp).trans_lt hd,hd'⟩)
  change s * p.eval x = d at he
  exact ⟨x,hy.trans hx,hx',by rwa [he]⟩

def weighted (n : ℕ) (b t x : ℝ) := x^b * (P n b t).eval x

lemma weighted_deriv (n : ℕ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hx : 0 < a) :
    HasDerivAt (weighted n b t) (a^(b-1) * (P n b (t+1)).eval a) a := by
  have hh := (Real.hasDerivAt_rpow_const (p := b) (.inl hx.ne')).mul
    ((P n b t).hasDerivAt a)
  have hid : a^b = a^(b-1) * a := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  rw [P_euler n hb ht, eval_add, eval_mul, eval_X, eval_mul, eval_C]
  convert hh using 1
  · rfl
  rw [hid]
  ring

lemma next_mark {x : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hx : a < x) (h : s * weighted n b t a < s * weighted n b t x) :
    ∃ y : ℝ, a < y ∧ y < x ∧ 0 < s * (P n b (t+1)).eval y := by
  have hc : Continuous (weighted n b t) :=
    (Real.continuous_rpow_const hb).mul (P n b t).continuous
  have hd : ∀ y ∈ Set.Ioo a x, HasDerivAt (weighted n b t)
      (y^(b-1) * (P n b (t+1)).eval y) y :=
    fun y hy => weighted_deriv n hb ht (ha.trans_lt hy.1)
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := exists_hasDerivAt_eq_slope _ _ hx hc.continuousOn hd
  refine ⟨y,hy,hy',?_⟩
  apply pos_of_mul_pos_right _ (Real.rpow_pos_of_pos (ha.trans_lt hy) (b-1)).le
  rw [mul_left_comm, he, ← mul_div_assoc, mul_sub]
  exact div_pos (sub_pos.mpr h) (sub_pos.mpr hx)

/-- A value zero at the right endpoint supplies a final derivative
sign. A strict sign of the next polynomial at 1 works as well. -/
theorem Marks.step {e : ℕ} (h : Marks (P n b t) k s a)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a < 1)
    (hl : s * weighted n b t a ≤ 0)
    (hend : e = 0 ∨ e = 1 ∧
      (0 < (-1:ℝ)^k * s * (P n b (t+1)).eval 1 ∨
      (P n b t).eval 1 = 0 ∧ (0 < k ∨ s * weighted n b t a < 0))) :
    Marks (P n b (t+1)) (k+e) s a := by
  induction k generalizing a s with
  | zero =>
    rcases hend with h0|⟨h1,h1'⟩
    · rw [h0]
      trivial
    rw [h1, zero_add]
    have hm : ∃ x : ℝ, a < x ∧ x < 1 ∧ 0 < s * (P n b (t+1)).eval x := by
      rcases h1' with h1'|⟨h1',hs⟩
      · rw [pow_zero, one_mul] at h1'
        exact left_point ha' h1'
      · apply next_mark hb ht ha ha'
        rw [show weighted n b t 1 = 0 by simp [weighted,h1'], mul_zero]
        exact hs.resolve_left (by omega)
    obtain ⟨x,hx,hx',hp⟩ := hm
    exact ⟨x,hx,hx',hp, trivial⟩
  | succ k ih =>
    obtain ⟨x,hx,hx',hp,hm⟩ := h
    have hx0 := ha.trans_lt hx
    have hw : 0 < s * weighted n b t x := by
      rw [weighted, mul_left_comm]
      exact mul_pos (Real.rpow_pos_of_pos hx0 _) hp
    obtain ⟨y,hy,hy',hp'⟩ := next_mark hb ht ha hx (hl.trans_lt hw)
    rw [Nat.succ_add]
    refine ⟨y,hy,hy'.trans hx',hp',Marks.mono (ih hm hx0.le hx' (by linarith) ?_) hy'.le⟩
    rcases hend with h0|⟨h1,h1'|⟨h1',_⟩⟩
    · exact Or.inl h0
    · rw [pow_succ, mul_assoc ((-1:ℝ)^k), neg_one_mul] at h1'
      exact Or.inr ⟨h1,Or.inl h1'⟩
    · exact Or.inr ⟨h1,Or.inr ⟨h1',Or.inr (by linarith)⟩⟩

def firstSign (n : ℕ) : ℝ := -(-1:ℝ)^n

lemma adjust_sign {d : ℕ} (he : n = k+1+d) :
    (-1:ℝ)^k * firstSign n = (-1:ℝ)^d := by
  rw [firstSign, he, pow_add, pow_succ]
  have h : (-1:ℝ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((-1:ℝ)^d) * h

lemma firstSign_zero (n : ℕ) (hb : 0 ≤ b) (t : ℝ) :
    firstSign n * (P n b t).eval 0 ≤ 0 := by
  rw [P_zero_eval, firstSign, ← mul_assoc, neg_mul, ← mul_pow]
  norm_num
  exact Real.rpow_nonneg hb _

lemma weighted_zero (n : ℕ) (hb : 0 ≤ b) (ht : 0 < t) :
    weighted n b t 0 = 0 := by
  rcases eq_or_lt_of_le hb with rfl|hp
  · simp [weighted, P_zero_eval, Real.zero_rpow ht.ne']
  simp [weighted, Real.zero_rpow hp.ne']

lemma marks_same (hm : Marks (P n b t) k s 0) (hb : 0 ≤ b) (ht : 0 < t) :
    Marks (P n b (t+1)) k s 0 :=
  hm.step (e := 0) hb ht.le le_rfl zero_lt_one
    (by rw [weighted_zero n hb ht, mul_zero]) (.inl rfl)

lemma marks_frac (n j : ℕ) (hb : 0 ≤ b) (hl : (j:ℝ) < t) (hr : t < (j:ℝ)+1) :
    Marks (P n b t) (min n (j+1)) (firstSign n) 0 := by
  induction j generalizing t with
  | zero =>
    cases n with
    | zero => trivial
    | succ n =>
      rw [min_eq_right (by omega)]
      have hh := endpoint_sign 1 n hb (Or.inr (by push_cast at hl; linarith))
        (show ((1:ℕ):ℝ)-1 < t by push_cast at *; linarith)
        (show t < ((1:ℕ):ℝ) by push_cast at *; linarith)
      rw [Nat.add_comm 1 n] at hh
      have he := adjust_sign (n := n+1) (k := 0) (d := n) (by omega)
      rw [pow_zero, one_mul] at he
      rw [he]
      obtain ⟨x,hx,hx',hp⟩ := left_point zero_lt_one hh
      exact ⟨x,hx,hx',hp,trivial⟩
  | succ j ih =>
    rw [Nat.cast_succ] at hl hr
    have ht : 0 < t-1 := by linarith [(Nat.cast_nonneg (α := ℝ) j)]
    have hm := ih (t := t-1) (by linarith) (by linarith)
    conv => arg 1; arg 3; rw [← sub_add_cancel t 1]
    by_cases hn : n ≤ j+1
    · rw [min_eq_left (by omega)]
      rw [min_eq_left hn] at hm
      exact marks_same hm hb ht
    rw [min_eq_right (by omega)]
    rw [min_eq_right (by omega)] at hm
    refine hm.step (e := 1) hb ht.le le_rfl zero_lt_one
      (by rw [weighted_zero n hb ht, mul_zero]) (Or.inr ⟨rfl,Or.inl ?_⟩)
    let d := n-(j+1+1)
    have he : n = j+1+1+d := by dsimp [d]; omega
    rw [adjust_sign he, sub_add_cancel]
    rw [he]
    exact endpoint_sign _ _ hb (Or.inr (by linarith)) (by push_cast; linarith)
      (by push_cast; linarith)

lemma mark_one (hn : 0 < n) (hb : 0 ≤ b) :
    Marks (P n b 1) 1 (firstSign n) 0 := by
  have h1 : firstSign n * weighted n b 0 (1/2) < firstSign n * weighted n b 0 1 := by
    rw [weighted, weighted, P_zero, eval_pow, eval_pow, eval_sub, eval_X,
      eval_one, eval_sub, eval_X, eval_one, sub_self, zero_pow hn.ne', mul_zero, mul_zero]
    rw [show (1:ℝ)/2-1 = (-1)*(1/2) by norm_num, mul_pow, firstSign]
    have he : (-1:ℝ)^n * (-1:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
    rw [show -(-1:ℝ)^n * ((1/2:ℝ)^b * ((-1:ℝ)^n * (1/2:ℝ)^n)) =
      -(((-1:ℝ)^n * (-1:ℝ)^n) * (1/2:ℝ)^b * (1/2:ℝ)^n) by ring, he]
    exact neg_neg_of_pos (by positivity)
  obtain ⟨x,hx,hx',hm⟩ :=
    next_mark hb (le_refl (0:ℝ)) (by norm_num) (by norm_num) h1
  rw [zero_add] at hm
  exact ⟨x,by linarith,hx',hm,trivial⟩

lemma marks_int (n j : ℕ) (hb : 0 ≤ b) :
    Marks (P n b (j:ℝ)) (min n j) (firstSign n) 0 := by
  induction j with
  | zero => rw [min_eq_right (Nat.zero_le _)]; trivial
  | succ j ih =>
    rw [Nat.cast_succ]
    rcases j with _|j
    · rw [Nat.cast_zero, zero_add]
      by_cases hn : 0 < n
      · rw [min_eq_right (by omega)]
        exact mark_one hn hb
      rw [show n = 0 by omega, min_eq_left (by omega)]
      trivial
    have ht : 0 < ((j+1:ℕ):ℝ) := by positivity
    by_cases h : n ≤ j+1
    · rw [min_eq_left (by omega)]
      rw [min_eq_left h] at ih
      exact marks_same ih hb ht
    rw [min_eq_right (by omega)]
    rw [min_eq_right (by omega)] at ih
    exact ih.step (e := 1) hb ht.le le_rfl zero_lt_one
      (by rw [weighted_zero n hb ht, mul_zero])
      (Or.inr ⟨rfl, Or.inr ⟨endpoint_nat_zero (by omega) hb,Or.inl (by omega)⟩⟩)

theorem one_divides (n j : ℕ) (hb : 0 ≤ b) :
    (X-1)^(n-j) ∣ P n b (j:ℝ) := by
  induction j with
  | zero => rw [Nat.cast_zero, P_zero, Nat.sub_zero]
  | succ j ih =>
    by_cases h : n ≤ j
    · rw [show n-(j+1) = 0 by omega, pow_zero]
      exact one_dvd _
    obtain ⟨q,hq⟩ := ih
    let d := n-(j+1)
    rw [Nat.cast_succ,P_euler n hb (Nat.cast_nonneg _), hq, show n-j = d+1 by
      dsimp [d]; omega, derivative_mul, derivative_pow, Nat.add_sub_cancel, pow_succ]
    refine ⟨X * (C ((d:ℝ)+1) * derivative (X-1) * q + (X-1) * derivative q)
      + C b * ((X-1)*q), ?_⟩
    change _ = (X-1)^d * _
    simp only [Nat.cast_succ, C_add, C_1, C_eq_natCast]
    ring

end BinomialPowers
