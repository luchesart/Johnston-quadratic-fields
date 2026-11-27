import QuadraticMertens.GammaTight
import QuadraticMertens.Threshold

namespace QuadraticMertens

-- Finite exponential series establish the small numerical bounds in this module.
local macro "exp_upper" : tactic => `(tactic|
  (apply lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 11) (by decide))
   norm_num [Finset.sum_range_succ, Nat.factorial]))
local macro "exp_lower" : tactic => `(tactic|
  (apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 11)
   norm_num [Finset.sum_range_succ, Nat.factorial]))

private theorem exp_gamma_tight : (1.78058 : ℝ) < Real.exp Real.eulerMascheroniConstant ∧
    Real.exp Real.eulerMascheroniConstant < 1.78112 := by
  constructor
  · exact lt_trans (by exp_lower : (1.78058 : ℝ) < Real.exp 0.57694)
      (Real.exp_lt_exp.mpr gamma_tight.1)
  · exact lt_trans (Real.exp_lt_exp.mpr gamma_tight.2)
      (by exp_upper : Real.exp 0.57724 < (1.78112 : ℝ))

private theorem root5 : (2.23606 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.23608 := by
  exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

private theorem root13 : (3.60555 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 3.60556 := by
  exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

private theorem unit5_log : (0.48120 : ℝ) < Real.log ((1+Real.sqrt 5)/2) ∧
    Real.log ((1+Real.sqrt 5)/2) < 0.48122 := by
  constructor
  · apply (Real.lt_log_iff_exp_lt (by positivity)).2
    have he : Real.exp 0.48120 < (1.61802:ℝ) := by exp_upper
    linarith [root5.1]
  · apply (Real.log_lt_iff_lt_exp (by positivity)).2
    have he : (1.61804:ℝ) < Real.exp 0.48122 := by exp_lower
    linarith [root5.2]

private theorem unit13_log : (1.19475 : ℝ) < Real.log ((3+Real.sqrt 13)/2) ∧
    Real.log ((3+Real.sqrt 13)/2) < 1.19479 := by
  have hlo : (0.50161:ℝ) < Real.log ((3+Real.sqrt 13)/4) := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).2
    have he : Real.exp 0.50161 < (1.65138:ℝ) := by exp_upper
    linarith [root13.1]
  have hhi : Real.log ((3+Real.sqrt 13)/4) < (0.50163:ℝ) := by
    apply (Real.log_lt_iff_lt_exp (by positivity)).2
    have he : (1.65140:ℝ) < Real.exp 0.50163 := by exp_lower
    linarith [root13.2]
  rw [show (3+Real.sqrt 13)/2 = 2*((3+Real.sqrt 13)/4) by ring,
    Real.log_mul (by norm_num) (by positivity)]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem coefficient5_bounds : (766/1000:ℝ) < coefficient kappa5 ∧
    coefficient kappa5 < 7668/10000 := by
  unfold coefficient kappa5
  rw [← mul_div_assoc]
  have hp : (0:ℝ) < Real.sqrt 5 := by positivity
  have hl := mul_lt_mul_of_pos_left unit5_log.1 (Real.exp_pos Real.eulerMascheroniConstant)
  have hu := mul_lt_mul_of_pos_left unit5_log.2 (Real.exp_pos Real.eulerMascheroniConstant)
  constructor
  · apply (lt_div_iff₀ hp).2
    nlinarith [root5.2, exp_gamma_tight.1]
  · apply (div_lt_iff₀ hp).2
    nlinarith [root5.1, exp_gamma_tight.2]

theorem coefficient13_bounds : (118/100:ℝ) < coefficient kappa13 ∧
    coefficient kappa13 < 1181/1000 := by
  unfold coefficient kappa13
  rw [← mul_div_assoc]
  have hp : (0:ℝ) < Real.sqrt 13 := by positivity
  have hl := mul_lt_mul_of_pos_left unit13_log.1 (Real.exp_pos Real.eulerMascheroniConstant)
  have hu := mul_lt_mul_of_pos_left unit13_log.2 (Real.exp_pos Real.eulerMascheroniConstant)
  constructor
  · apply (lt_div_iff₀ hp).2
    nlinarith [root13.2, exp_gamma_tight.1]
  · apply (div_lt_iff₀ hp).2
    nlinarith [root13.1, exp_gamma_tight.2]

end QuadraticMertens
