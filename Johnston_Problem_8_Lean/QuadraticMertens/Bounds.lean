import QuadraticMertens.Constants
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Rational enclosures and witnesses for the first real crossings. -/

namespace QuadraticMertens
noncomputable section

private theorem crossing_enclosure {k l u : ℝ}
    (hl : 0 < l) (hlc : l < coefficient k) (hcu : coefficient k < u) :
    Real.exp (1/u) < crossing k ∧ crossing k < Real.exp (1/l) := by
  unfold crossing
  rw [← one_div]
  exact ⟨Real.exp_lt_exp.mpr (one_div_lt_one_div_of_lt (hl.trans hlc) hcu),
    Real.exp_lt_exp.mpr (one_div_lt_one_div_of_lt hl hlc)⟩

local macro "lower_exp" : tactic => `(tactic|
  (apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
   norm_num [Finset.sum_range_succ, Nat.factorial]))

local macro "upper_exp" : tactic => `(tactic|
  (apply lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide))
   norm_num [Finset.sum_range_succ, Nat.factorial]))

theorem five_crossing_bounds :
    3.684 < crossing kappa5 ∧ crossing kappa5 < 3.690 := by
  obtain ⟨hl, hu⟩ := coefficient5_bounds
  obtain ⟨he₁, he₂⟩ := crossing_enclosure (by norm_num) hl hu
  constructor
  · exact lt_trans (by lower_exp) he₁
  · apply lt_trans he₂
    have hh : Real.exp (1 / (766/1000 : ℝ) / 2) < 1.9209 := by upper_exp
    have hsq := mul_self_lt_mul_self (Real.exp_pos _).le hh
    rw [show (1 / (766/1000 : ℝ)) =
      1 / (766/1000 : ℝ) / 2 + 1 / (766/1000 : ℝ) / 2 by norm_num, Real.exp_add]
    exact hsq.trans (by norm_num)

theorem thirteen_crossing_bounds :
    2.332 < crossing kappa13 ∧ crossing kappa13 < 2.334 := by
  obtain ⟨hl, hu⟩ := coefficient13_bounds
  obtain ⟨he₁, he₂⟩ := crossing_enclosure (by norm_num) hl hu
  exact ⟨lt_trans (by lower_exp) he₁, lt_trans he₂ (by upper_exp)⟩

theorem five_window : 2 < crossing kappa5 ∧ crossing kappa5 < 15/4 := by
  constructor <;> linarith [five_crossing_bounds.1, five_crossing_bounds.2]

theorem thirteen_window : 2 < crossing kappa13 ∧ crossing kappa13 < 5/2 := by
  constructor <;> linarith [thirteen_crossing_bounds.1, thirteen_crossing_bounds.2]

theorem five_witness {P : ℝ → ℝ} (hp : P (15/4) = 1) : delta P kappa5 (15/4) < 0 :=
  (negative_iff_crossing_lt (by linarith [coefficient5_bounds.1]) (by norm_num) hp).2 five_window.2

theorem thirteen_witness {P : ℝ → ℝ} (hp : P (5/2) = 1) : delta P kappa13 (5/2) < 0 :=
  (negative_iff_crossing_lt (by linarith [coefficient13_bounds.1]) (by norm_num) hp).2 thirteen_window.2

theorem five_at_first_norm {P : ℝ → ℝ} (hp : 4/3 ≤ P 4) : 0 < delta P kappa5 4 := by
  have hlog : Real.log (4 : ℝ) < 1.4 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hu := mul_lt_mul_of_pos_right coefficient5_bounds.2
    (Real.log_pos (by norm_num : (1:ℝ) < 4))
  have hv := mul_lt_mul_of_pos_left hlog (by norm_num : (0:ℝ)<7668/10000)
  unfold delta
  linarith

theorem thirteen_at_first_norm {P : ℝ → ℝ} (hp : 3/2 ≤ P 3) : 0 < delta P kappa13 3 := by
  have hlog : Real.log (3 : ℝ) < 5/4 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hu := mul_lt_mul_of_pos_right coefficient13_bounds.2
    (Real.log_pos (by norm_num : (1:ℝ) < 3))
  have hv := mul_lt_mul_of_pos_left hlog (by norm_num : (0:ℝ)<1181/1000)
  unfold delta
  linarith

end
end QuadraticMertens
