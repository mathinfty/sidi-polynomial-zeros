import Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace BinomialPowers

/-!
# Positivity of even Bernstein transforms of negative powers

Write the powers as Gamma integrals. The integrand acquires the
power of a real linear function of exp(-s). It is nonnegative at
every positive s in even degree and positive near zero.
-/

open MeasureTheory Set Filter

def kernel (n : ℕ) (b t x s : ℝ) : ℝ :=
  s^(-t-1) * Real.exp (-(b*s)) * (x * Real.exp (-s) + (1-x))^n

lemma kernel_rec (n : ℕ) (b t x : ℝ) :
    kernel (n+1) b t x =
      fun s => x * kernel n (b+1) t x s + (1-x) * kernel n b t x s := by
  funext s
  simp only [kernel, pow_succ, show -((b+1)*s) = -(b*s) + (-s) by ring, Real.exp_add]
  ring

variable {b t : ℝ}

lemma kernel_gamma (n : ℕ) (hb : 0 < b) (ht : t < 0) (x : ℝ) :
    IntegrableOn (kernel n b t x) (Ioi 0) ∧
    (∫ s in Ioi 0, kernel n b t x s) =
      (bern n (fun u => u^t) b).eval x * Real.Gamma (-t) := by
  induction n generalizing b with
  | zero =>
    have he : (∫ s in Ioi 0, kernel 0 b t x s) = b^t * Real.Gamma (-t) := by
      simp only [kernel, pow_zero, mul_one]
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (neg_pos.mpr ht) hb,
          one_div, Real.inv_rpow hb.le, Real.rpow_neg hb.le, inv_inv]
    refine ⟨Integrable.of_integral_ne_zero (show (∫ s in Ioi 0, kernel 0 b t x s) ≠ 0 by
        rw [he]; exact (mul_pos (Real.rpow_pos_of_pos hb _)
          (Real.Gamma_pos_of_pos (neg_pos.mpr ht))).ne'), ?_⟩
    simpa [bern] using he
  | succ n ih =>
    obtain ⟨hi,h1⟩ := ih (b := b+1) (by positivity)
    obtain ⟨hj,h2⟩ := ih hb
    rw [kernel_rec]
    have hi' := Integrable.const_mul (c := x) hi
    have hj' := Integrable.const_mul (c := 1-x) hj
    refine ⟨hi'.add hj', ?_⟩
    rw [integral_add hi' hj', integral_const_mul, integral_const_mul, h1,h2,bern_eval]
    ring

theorem bern_positive {n : ℕ} (hn : Even n) (hb : 0 < b) (ht : t < 0) (x : ℝ) :
    0 < (bern n (fun u => u^t) b).eval x := by
  obtain ⟨hi,he⟩ := kernel_gamma n hb ht x
  apply pos_of_mul_pos_left _ (Real.Gamma_pos_of_pos (neg_pos.mpr ht)).le
  rw [← he]
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi 0)] kernel n b t x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with s hs
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le)
      (hn.pow_nonneg _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hpos hi]
  have hc : ContinuousAt (fun s : ℝ => x * Real.exp (-s) + (1-x)) 0 := by fun_prop
  have h0 : 0 < x * Real.exp (-(0:ℝ)) + (1-x) := by simp
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (continuousAt_const.eventually_lt hc h0)
  apply measure_pos_of_superset (s := Ioo 0 ε)
  · intro s hs
    have hs' : 0 < s := hs.1
    have ht' := h (show dist s 0 < ε by rw [Real.dist_eq,sub_zero,abs_of_pos hs']; exact hs.2)
    refine ⟨Function.mem_support.mpr ?_,hs'⟩
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hs' _) (Real.exp_pos _))
      (pow_pos ht' n)).ne'
  rw [Real.volume_Ioo, sub_zero]
  exact (ENNReal.ofReal_pos.mpr hε).ne'

def value (n : ℕ) (x t b : ℝ) := (bern n (fun y => y^t) b).eval x

lemma value_zero (x t : ℝ) : value 0 x t = fun y => y^t := by
  funext y
  simp [value,bern]

lemma value_derivative (n : ℕ) (x : ℝ) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (value n x t) (t * value n x (t-1) b) b := by
  induction n generalizing b with
  | zero =>
    rw [value_zero,value_zero]
    exact Real.hasDerivAt_rpow_const (.inl hb.ne')
  | succ n ih =>
    have h := (((ih (b := b+1) (by positivity)).comp_add_const b 1).const_mul x).add
      ((ih hb).const_mul (1-x))
    have he (t y : ℝ) : value (n+1) x t y =
        x * value n x t (y+1) + (1-x) * value n x t y := bern_eval _ _ _ _
    have he' : value (n+1) x t = fun y => x * value n x t (y+1) + (1-x) * value n x t y :=
      funext (he t)
    rw [he,he']
    convert h using 1
    ring

lemma value_cont (n : ℕ) (x : ℝ) (hb : 0 ≤ b) (hbt : 0 < b ∨ 0 ≤ t) :
    ContinuousAt (value n x t) b := by
  induction n generalizing b with
  | zero =>
    rw [value_zero]
    exact Real.continuousAt_rpow_const b t (hbt.imp_left (fun h => h.ne'))
  | succ n ih =>
    have he : value (n+1) x t = fun y => x * value n x t (y+1) + (1-x) * value n x t y :=
      funext (fun y => bern_eval _ _ _ _)
    rw [he]
    have hh := (value_derivative n x (by positivity : 0 < b+1) t).comp_add_const b 1
    have h1 := (hh.const_mul x).continuousAt
    have h2 : ContinuousAt (fun y => (1-x) * value n x t y) b :=
      (ih hb hbt).const_mul _
    exact h1.add h2

lemma diff_bern_ne (m : ℕ) {d : ℕ} (hd : Even d) (x : ℝ)
    (hb : 0 ≤ b) (hbt : 0 < b ∨ 0 ≤ t) (ht : t < (m:ℝ))
    (hi : ∀ j : ℕ, j < m → t ≠ (j:ℝ)) :
    diff m (value d x t) b ≠ 0 := by
  induction m generalizing t b with
  | zero =>
    rw [Nat.cast_zero] at ht
    exact (bern_positive hd (hbt.resolve_right ht.not_ge) ht x).ne'
  | succ m ih =>
    obtain ⟨y,hy,he⟩ := diff_mean (f := value d x t) (g := value d x (t-1)) (t := t) (b := b) m
      (fun z hz => value_cont _ _ (hb.trans hz) (hbt.imp_left fun h => h.trans_le hz))
      (fun z hz => value_derivative _ _ (hb.trans_lt hz) _)
    have hy' := hb.trans_lt hy
    have ht0 := hi 0 (Nat.succ_pos _)
    rw [Nat.cast_zero] at ht0
    rw [he]
    apply mul_ne_zero ht0
    rw [Nat.cast_succ] at ht
    refine ih hy'.le (.inl hy') (by linarith) ?_
    intro j hj h
    apply hi (j+1) (by omega)
    rw [Nat.cast_succ]
    linarith

end BinomialPowers
