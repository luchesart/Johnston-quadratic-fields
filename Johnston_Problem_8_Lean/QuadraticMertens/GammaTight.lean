import Mertens.EulerBound

namespace QuadraticMertens

private def harmonicGrid : ℕ → ℕ
  | 0 => 0
  | n+1 => harmonicGrid n + 100000000 / (n+1)

private theorem harmonicGrid_le (n : ℕ) :
    (harmonicGrid n : ℝ) ≤ 100000000 * (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonicGrid, harmonic]
  | succ n ih =>
    have hp : (0 : ℝ) < n + 1 := by positivity
    have ht : (↑(100000000 / (n+1) : ℕ) : ℝ) * (n+1) ≤ 100000000 := by
      exact_mod_cast Nat.div_mul_le_self 100000000 (n+1)
    have hd := (le_div_iff₀ hp).2 ht
    rw [harmonicGrid, Nat.cast_add, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, Nat.cast_add_one, mul_add]
    simpa [div_eq_mul_inv] using add_le_add ih hd

set_option maxRecDepth 20000 in
private theorem harmonicGrid_value : harmonicGrid 2047 = 820158090 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem harmonic128_le : harmonic 128 ≤ (5433148 : ℚ)/1000000 := by
  decide +kernel

/-- A short two-sided enclosure. The upper half uses the earlier midpoint estimate. -/
theorem gamma_tight : (0.57694 : ℝ) < Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant < 0.57724 := by
  constructor
  · have hg := harmonicGrid_le 2047
    rw [harmonicGrid_value] at hg
    have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 2047
    unfold Real.eulerMascheroniSeq at h
    have hl : Real.log (2048 : ℝ) = 11 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 11 using 1
      norm_num
    norm_num only [Nat.cast_ofNat, show (2047 : ℝ) + 1 = 2048 by norm_num, hl] at h
    norm_num only [Nat.cast_ofNat] at hg
    linarith [Real.log_two_lt_d9]
  · have hm := Mertens.euler_le_harmonic_midpoint 128
    have hh : (harmonic 128 : ℝ) ≤ (((5433148 : ℚ) / 1000000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr harmonic128_le
    push_cast at hh
    have hr := Real.le_log_one_add_of_nonneg (x := (1/256 : ℝ)) (by norm_num)
    have hl : Real.log ((128 : ℝ) + 1/2) = 7 * Real.log 2 + Real.log (1 + (1:ℝ)/256) := by
      rw [show (128 : ℝ) + 1/2 = 2^7 * (1 + 1/256) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    change Real.eulerMascheroniConstant ≤ (harmonic 128 : ℝ) - Real.log ((128 : ℝ) + 1/2) at hm
    rw [hl] at hm
    linarith [Real.log_two_gt_d9]

end QuadraticMertens
