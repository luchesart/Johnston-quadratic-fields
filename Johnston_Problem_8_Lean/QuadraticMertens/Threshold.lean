import Mathlib.Data.Real.Sqrt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The first real crossing of a Dedekind–Mertens product before the
first prime ideal enters. -/

namespace QuadraticMertens
noncomputable section

def kappa5 : ℝ := 2 * Real.log ((1 + Real.sqrt 5) / 2) / Real.sqrt 5
def kappa13 : ℝ := 2 * Real.log ((3 + Real.sqrt 13) / 2) / Real.sqrt 13
def coefficient (k : ℝ) : ℝ := Real.exp Real.eulerMascheroniConstant * k
def crossing (k : ℝ) : ℝ := Real.exp (coefficient k)⁻¹
def delta (P : ℝ → ℝ) (k x : ℝ) : ℝ := P x - coefficient k * Real.log x

theorem negative_iff_crossing_lt {P : ℝ → ℝ} {k x : ℝ}
    (hc : 0 < coefficient k) (hx : 0 < x) (hp : P x = 1) :
    delta P k x < 0 ↔ crossing k < x := by
  rw [delta, hp, sub_neg, crossing, ← Real.lt_log_iff_exp_lt hx,
    ← one_div, div_lt_iff₀ hc, mul_comm (Real.log x)]

theorem positive_iff_lt_crossing {P : ℝ → ℝ} {k x : ℝ}
    (hc : 0 < coefficient k) (hx : 0 < x) (hp : P x = 1) :
    0 < delta P k x ↔ x < crossing k := by
  rw [delta, hp, sub_pos, crossing, ← Real.log_lt_iff_lt_exp hx,
    ← one_div, lt_div_iff₀ hc, mul_comm (Real.log x)]

theorem delta_at_crossing {P : ℝ → ℝ} {k : ℝ} (hc : 0 < coefficient k)
    (hp : P (crossing k) = 1) : delta P k (crossing k) = 0 := by
  rw [delta, hp, crossing, Real.log_exp, mul_inv_cancel₀ hc.ne', sub_self]

/-- The boundary is the infimum over all admissible negative cutoffs;
the product beyond the gap may be arbitrary. -/
theorem first_gap {P : ℝ → ℝ} {a q k : ℝ} (hc : 0 < coefficient k)
    (ha : 0 < a) (hac : a ≤ crossing k) (hcq : crossing k < q)
    (hp : ∀ x, a ≤ x → x < q → P x = 1) :
    delta P k (crossing k) = 0 ∧
    (∀ x, a ≤ x → x < crossing k → 0 < delta P k x) ∧
    (∀ x, crossing k < x → x < q → delta P k x < 0) ∧
    sInf {x : ℝ | a ≤ x ∧ delta P k x < 0} = crossing k := by
  have below : ∀ x, a ≤ x → x < crossing k → 0 < delta P k x := by
    intro x hax hxc
    exact (positive_iff_lt_crossing hc (ha.trans_le hax)
      (hp x hax (hxc.trans hcq))).2 hxc
  have above : ∀ x, crossing k < x → x < q → delta P k x < 0 := by
    intro x hcx hxq
    exact (negative_iff_crossing_lt hc (ha.trans (hac.trans_lt hcx))
      (hp x (hac.trans hcx.le) hxq)).2 hcx
  refine ⟨delta_at_crossing hc (hp _ hac hcq), below, above, ?_⟩
  have near : ∀ w, crossing k < w →
      ∃ x ∈ {x : ℝ | a ≤ x ∧ delta P k x < 0}, x < w := by
    intro w hw
    obtain ⟨x, hcx, hxm⟩ := exists_between (lt_min hw hcq)
    exact ⟨x, ⟨hac.trans hcx.le, above x hcx (hxm.trans_le (min_le_right _ _))⟩,
      hxm.trans_le (min_le_left _ _)⟩
  obtain ⟨x, hx, _⟩ := near q hcq
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨x, hx⟩ ?_ near
  rintro x ⟨hax, hneg⟩
  exact le_of_not_gt (fun hxc => (lt_asymm (below x hax hxc)) hneg)

theorem no_least_negative {P : ℝ → ℝ} {k a : ℝ}
    (hzero : delta P k (crossing k) = 0)
    (hinf : sInf {x : ℝ | a ≤ x ∧ delta P k x < 0} = crossing k)
    (x : ℝ) : ¬ IsLeast {s : ℝ | a ≤ s ∧ delta P k s < 0} x := by
  intro hx
  have h := hx.csInf_mem
  rw [hinf] at h
  have hneg : delta P k (crossing k) < 0 := h.2
  rw [hzero] at hneg
  exact (lt_irrefl _) hneg

theorem negative_at_two_of_large_residue {P : ℝ → ℝ} {k : ℝ}
    (hproduct : P 2 ≤ 4)
    (hres : 4 / (Real.exp Real.eulerMascheroniConstant * Real.log 2) < k) :
    delta P k 2 < 0 := by
  have hpos : 0 < Real.exp Real.eulerMascheroniConstant * Real.log 2 :=
    mul_pos (Real.exp_pos _) (Real.log_pos (by norm_num))
  have h := (div_lt_iff₀ hpos).1 hres
  apply sub_neg.mpr (hproduct.trans_lt ?_)
  simpa only [coefficient, mul_assoc, mul_left_comm, mul_comm] using h

end
end QuadraticMertens
