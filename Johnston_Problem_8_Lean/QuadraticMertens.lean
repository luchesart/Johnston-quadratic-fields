import QuadraticMertens.Jumps
import QuadraticMertens.AbelLimit
import QuadraticMertens.Bounds
import QuadraticMertens.ClosedIntegers

/-! Public declarations for Johnston's two fields. The standard quadratic factorization identifies the verified character-series
limits with the Dedekind residues in the accompanying paper. -/

namespace QuadraticMertens
noncomputable section

/-- Signs throughout the initial gap, and the infimum over every real cutoff from two. -/
def FirstCrossing (P : ℝ → ℝ) (k q : ℝ) : Prop :=
  delta P k (crossing k) = 0 ∧
  (∀ x, 2 ≤ x → x < crossing k → 0 < delta P k x) ∧
  (∀ x, crossing k < x → x < q → delta P k x < 0) ∧
  sInf {x : ℝ | 2 ≤ x ∧ delta P k x < 0} = crossing k

theorem first_crossing_five :
    FirstCrossing (primeIdealProduct (quadraticField 5)) kappa5 4 := by
  apply first_gap (a := 2) (q := 4) (k := kappa5)
    (by linarith [coefficient5_bounds.1]) (by norm_num) five_window.1.le
    (lt_trans five_window.2 (by norm_num))
  exact fun x _ hx => five_product_one hx

theorem first_crossing_thirteen :
    FirstCrossing (primeIdealProduct (quadraticField 13)) kappa13 3 := by
  apply first_gap (a := 2) (q := 3) (k := kappa13)
    (by linarith [coefficient13_bounds.1]) (by norm_num) thirteen_window.1.le
    (lt_trans thirteen_window.2 (by norm_num))
  exact fun x _ hx => thirteen_product_one hx

theorem explicit_witnesses :
    delta (primeIdealProduct (quadraticField 5)) kappa5 (15/4) < 0 ∧
    delta (primeIdealProduct (quadraticField 13)) kappa13 (5/2) < 0 :=
  ⟨five_witness (five_product_one (by norm_num)),
   thirteen_witness (thirteen_product_one (by norm_num))⟩

/-- The first negative interval in each actual field ends at an upward jump. -/
theorem positive_at_first_jumps :
    0 < delta (primeIdealProduct (quadraticField 5)) kappa5 4 ∧
    0 < delta (primeIdealProduct (quadraticField 13)) kappa13 3 := by
  constructor
  · apply five_at_first_norm
    exact five_product_at_four.ge
  · apply thirteen_at_first_norm
    rw [thirteen_product_at_three]
    norm_num

end
end QuadraticMertens
