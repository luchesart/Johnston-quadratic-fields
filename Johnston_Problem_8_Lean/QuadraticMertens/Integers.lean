import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The first integer cutoffs for discriminants 5 and 13.
The product uses the local factors in the quadratic splitting law. The
analytic estimates use only a bounded coefficient, instantiated by the
exact two coefficients in the public module. -/

namespace QuadraticMertens.IntegerCutoff

/-- For the two positive prime discriminants 5 and 13, the number of
degree-one primes above p, computed by quadratic reciprocity. -/
def linearCount (D p : ℕ) : ℕ :=
  if p = D then 1 else
  if (List.range D).any (fun a => (a * a) % D == p % D) then 2 else 0

/-- The complete factor at integer norm n, including inert primes at p². -/
def localFactor (D n : ℕ) : ℚ :=
  let v : ℚ := (n : ℚ) / ((n : ℚ) - 1)
  if n.Prime then v ^ linearCount D n else
    let p := Nat.sqrt n
    if p.Prime ∧ p*p = n ∧ linearCount D p = 0 then v else 1

def partialProduct (D n : ℕ) : ℚ :=
  (Finset.range (n+1)).prod (localFactor D)

noncomputable def error (D n : ℕ) (c : ℝ) : ℝ :=
  (partialProduct D n : ℝ) - c * Real.log (n : ℝ)

private def taylor (q : ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range k, q^j / (j.factorial : ℚ)

private theorem log_lt_of_taylor {n : ℕ} {q : ℚ} (hn : 0 < n)
    (hq : 0 ≤ q) (ht : (n : ℚ) < taylor q 13) : Real.log (n : ℝ) < (q : ℝ) := by
  apply (Real.log_lt_iff_lt_exp (by exact_mod_cast hn)).2
  have h : (n : ℝ) < (taylor q 13 : ℝ) := by exact_mod_cast ht
  refine h.trans_le ?_
  simpa only [taylor, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
    using Real.sum_le_exp_of_nonneg (x := (q : ℝ)) (by exact_mod_cast hq) 13

/-- One rational bound for the logarithm on each constant-product interval. -/
private def upper5 (n : ℕ) : ℚ :=
  if n < 4 then 11/10 else if n < 5 then 139/100 else if n < 9 then 208/100
  else if n < 11 then 231/100 else if n < 19 then 29/10 else 3296/1000

private def upper13 (n : ℕ) : ℚ :=
  if n < 3 then 694/1000 else if n < 4 then 11/10
  else if n < 13 then 249/100 else 271/100

private def finiteCheck (D N : ℕ) (c : ℚ) (u : ℕ → ℚ) : Prop :=
  ∀ i : Fin N, 0 ≤ u i ∧ (i : ℕ) < taylor (u i) 13 ∧ c * u i < partialProduct D i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem check5 : finiteCheck 5 28 (7668/10000) upper5 := by
  unfold finiteCheck
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem check13 : finiteCheck 13 16 (119/100) upper13 := by
  unfold finiteCheck
  decide +kernel

private theorem earlier {D N n : ℕ} {hi : ℚ} {C : ℝ} {u : ℕ → ℚ}
    (h : finiteCheck D N hi u) (hhi : 0 ≤ hi) (hC : C ≤ (hi : ℝ))
    (hn : 0 < n) (hb : n < N) : 0 < error D n C := by
  obtain ⟨hq, ht, hp⟩ := h ⟨n,hb⟩
  have hlog := log_lt_of_taylor (n := n) (q := u n) hn hq ht
  have hp' : (hi : ℝ) * (u n : ℝ) < (partialProduct D n : ℝ) := by exact_mod_cast hp
  apply sub_pos.mpr
  calc
    C * Real.log (n : ℝ) ≤ (hi : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hC (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from hn)))
    _ ≤ (hi : ℝ) * (u n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog.le (by exact_mod_cast hhi)
    _ < _ := hp'

private theorem log28_lower : (333/100 : ℝ) < Real.log 28 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 28)).2
  have hx := Real.exp_bound' (x := (333/400 : ℝ)) (by norm_num) (by norm_num)
    (n := 8) (by decide)
  rw [show (333/100 : ℝ) = (4 : ℕ) * (333/400 : ℝ) by norm_num, Real.exp_nat_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le hx 4)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private theorem log16_lower : (276/100 : ℝ) < Real.log 16 := by
  rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_gt_d9]

private theorem product5 : partialProduct 5 28 = 43681/17280 := by decide +kernel
private theorem product13 : partialProduct 13 16 = 13/4 := by decide +kernel

/-- Exact first negative integer cutoff for D=5 under the stated enclosure. -/
theorem first_integer_5 {C : ℝ} (lo : 760/1000 ≤ C) (hi : C ≤ 7668/10000) :
    error 5 28 C < 0 ∧ ∀ n : ℕ, 0 < n → n < 28 → 0 < error 5 n C := by
  constructor
  · change (partialProduct 5 28 : ℝ) - C * Real.log 28 < 0
    rw [product5]
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    have h := mul_le_mul_of_nonneg_right lo (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 28))
    linarith [log28_lower]
  · intro n hn hb
    exact earlier check5 (by norm_num) (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hi) hn hb

/-- Exact first negative integer cutoff for D=13 under the stated enclosure. -/
theorem first_integer_13 {C : ℝ} (lo : 118/100 ≤ C) (hi : C ≤ 119/100) :
    error 13 16 C < 0 ∧ ∀ n : ℕ, 0 < n → n < 16 → 0 < error 13 n C := by
  constructor
  · change (partialProduct 13 16 : ℝ) - C * Real.log 16 < 0
    rw [product13]
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    have h := mul_le_mul_of_nonneg_right lo (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16))
    linarith [log16_lower]
  · intro n hn hb
    exact earlier check13 (by norm_num) (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hi) hn hb

end QuadraticMertens.IntegerCutoff
