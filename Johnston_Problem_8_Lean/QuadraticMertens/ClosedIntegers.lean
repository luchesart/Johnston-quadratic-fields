import QuadraticMertens.NormFibers
import QuadraticMertens.NormSupport
import QuadraticMertens.ActualBins
import QuadraticMertens.Bounds

/-! First negative integer cutoffs for the products over actual prime ideals.
The field-specific arithmetic enters through the finite list of possible
norms and the exact size of each nonempty fiber. -/

open scoped NumberField
namespace QuadraticMertens
noncomputable section

private theorem norm_fiber_empty_of_not_mem (K : Type*) [Field K] [NumberField K]
    {q : ℕ} {allowed : List ℕ}
    (hs : ∀ I ∈ idealsOfNorm K q, I.absNorm ∈ allowed)
    (hn : q ∉ allowed) : (idealsOfNorm K q).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_not_mem
  intro I hI
  exact hn (((mem_idealsOfNorm K).mp hI).2.2 ▸ hs I hI)

private theorem exists_ideal_of_bin_pos (K : Type*) [Field K] [NumberField K]
    {q : ℕ} (h : 0 < (idealsOfNorm K q).card) : ∃ J : Ideal (𝓞 K), J.absNorm = q := by
  obtain ⟨J,hJ⟩ := Finset.card_pos.mp h
  exact ⟨J,((mem_idealsOfNorm K).mp hJ).2.2⟩

theorem five_product_eq_local (n : ℕ) (hn : n ≤ 28) :
    primeIdealProduct (quadraticField 5) n = (IntegerCutoff.partialProduct 5 n : ℝ) := by
  apply primeIdealProduct_eq_partialProduct
  intro q hqn
  have hq := hqn.trans hn
  by_cases hm : q ∈ ([4, 5, 9, 11, 19] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact five_bin_four.trans (by decide +kernel)
    · exact five_bin_five.trans (by decide +kernel)
    · exact five_bin_nine.trans (by decide +kernel)
    · exact five_bin_eleven.trans (by decide +kernel)
    · exact five_bin_nineteen.trans (by decide +kernel)
  · have hzero : ∀ i : Fin 29, (i:ℕ) ∉ ([4, 5, 9, 11, 19] : List ℕ) →
        IntegerCutoff.normMultiplicity 5 i = 0 := by decide +kernel
    rw [hzero ⟨q,Nat.lt_succ_iff.mpr hq⟩ hm]
    apply norm_fiber_empty_of_not_mem (quadraticField 5) _ hm
    intro I hI
    obtain ⟨h0,hp,he⟩ := (mem_idealsOfNorm (quadraticField 5)).mp hI
    have ha := five_norm_support I h0 hp (he.trans_le hq)
      (exists_ideal_of_bin_pos (quadraticField 5) (by rw [five_bin_five]; decide))
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using ha

theorem integer_primeIdeals_five :
    delta (primeIdealProduct (quadraticField 5)) kappa5 28 < 0 ∧
    ∀ n : ℕ, 0 < n → n < 28 → 0 < delta (primeIdealProduct (quadraticField 5)) kappa5 n := by
  have h := IntegerCutoff.first_integer_5 (by linarith [coefficient5_bounds.1] : (760/1000:ℝ) ≤ coefficient kappa5) coefficient5_bounds.2.le
  constructor
  · have hN := five_product_eq_local 28 le_rfl
    norm_num only [Nat.cast_ofNat] at hN
    unfold delta
    rw [hN]
    exact h.1
  · intro n hn hlt
    unfold delta
    rw [five_product_eq_local n hlt.le]
    exact h.2 n hn hlt

theorem thirteen_product_eq_local (n : ℕ) (hn : n ≤ 16) :
    primeIdealProduct (quadraticField 13) n = (IntegerCutoff.partialProduct 13 n : ℝ) := by
  apply primeIdealProduct_eq_partialProduct
  intro q hqn
  have hq := hqn.trans hn
  by_cases hm : q ∈ ([3, 4, 13] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact thirteen_bin_three.trans (by decide +kernel)
    · exact thirteen_bin_four.trans (by decide +kernel)
    · exact thirteen_bin_thirteen.trans (by decide +kernel)
  · have hzero : ∀ i : Fin 17, (i:ℕ) ∉ ([3, 4, 13] : List ℕ) →
        IntegerCutoff.normMultiplicity 13 i = 0 := by decide +kernel
    rw [hzero ⟨q,Nat.lt_succ_iff.mpr hq⟩ hm]
    apply norm_fiber_empty_of_not_mem (quadraticField 13) _ hm
    intro I hI
    obtain ⟨h0,hp,he⟩ := (mem_idealsOfNorm (quadraticField 13)).mp hI
    have ha := thirteen_norm_support I h0 hp (he.trans_le hq)
      (exists_ideal_of_bin_pos (quadraticField 13) (by rw [thirteen_bin_three]; decide))
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using ha

theorem integer_primeIdeals_thirteen :
    delta (primeIdealProduct (quadraticField 13)) kappa13 16 < 0 ∧
    ∀ n : ℕ, 0 < n → n < 16 → 0 < delta (primeIdealProduct (quadraticField 13)) kappa13 n := by
  have h := IntegerCutoff.first_integer_13 coefficient13_bounds.1.le (by linarith [coefficient13_bounds.2])
  constructor
  · have hN := thirteen_product_eq_local 16 le_rfl
    norm_num only [Nat.cast_ofNat] at hN
    unfold delta
    rw [hN]
    exact h.1
  · intro n hn hlt
    unfold delta
    rw [thirteen_product_eq_local n hlt.le]
    exact h.2 n hn hlt

end
end QuadraticMertens
