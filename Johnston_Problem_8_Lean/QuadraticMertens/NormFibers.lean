import QuadraticMertens.Fields
import QuadraticMertens.Integers

/-! Group the actual ideal product by absolute norm. For an integer
cutoff, matching the finite list of multiplicities identifies the
ideal product with the rational splitting-law product. -/

noncomputable section
open scoped BigOperators NumberField
namespace QuadraticMertens

variable (K : Type*) [Field K] [NumberField K]

/-- All nonzero prime ideals of a given absolute norm. -/
def idealsOfNorm (q : ℕ) : Finset (Ideal (𝓞 K)) :=
  (primeIdealsBelow K q).filter fun I => I.absNorm = q

@[simp] theorem mem_idealsOfNorm {q : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ idealsOfNorm K q ↔ I ≠ ⊥ ∧ I.IsPrime ∧ I.absNorm = q := by
  simp only [idealsOfNorm, Finset.mem_filter, mem_primeIdealsBelow]
  exact ⟨fun ⟨⟨h0,hp,_⟩,hq⟩ => ⟨h0,hp,hq⟩,
    fun ⟨h0,hp,hq⟩ => ⟨⟨h0,hp,by rw [hq]⟩,hq⟩⟩

theorem primeIdealProduct_nat_eq (n : ℕ) : primeIdealProduct K n =
    ∏ q ∈ Finset.range (n+1), ((1 - (q:ℝ)⁻¹)⁻¹) ^ (idealsOfNorm K q).card := by
  classical
  have hm : ∀ I ∈ primeIdealsBelow K n, I.absNorm ∈ Finset.range (n+1) := by
    intro I hI
    apply Finset.mem_range.mpr
    have h := ((mem_primeIdealsBelow K).mp hI).2.2
    exact Nat.lt_succ_of_le (by exact_mod_cast h)
  unfold primeIdealProduct
  rw [← Finset.prod_fiberwise_of_maps_to' hm (fun q : ℕ => (1 - (q:ℝ)⁻¹)⁻¹)]
  apply Finset.prod_congr rfl
  intro q hq
  have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hf : (primeIdealsBelow K n).filter (fun I => I.absNorm = q) = idealsOfNorm K q := by
    ext I
    simp only [Finset.mem_filter, mem_primeIdealsBelow, mem_idealsOfNorm]
    refine ⟨fun ⟨⟨h0,hp,_⟩,he⟩ => ⟨h0,hp,he⟩, ?_⟩
    rintro ⟨h0,hp,he⟩
    exact ⟨⟨h0,hp,by rw [he]; exact_mod_cast hqn⟩,he⟩
  rw [hf, Finset.prod_const]

namespace IntegerCutoff

/-- Prime-ideal multiplicity predicted at norm q by the quadratic splitting law. -/
def normMultiplicity (D q : ℕ) : ℕ :=
  if q.Prime then linearCount D q else
    let p := Nat.sqrt q
    if p.Prime ∧ p*p = q ∧ linearCount D p = 0 then 1 else 0

theorem localFactor_eq_pow (D q : ℕ) :
    (localFactor D q : ℝ) = ((1-(q:ℝ)⁻¹)⁻¹) ^ normMultiplicity D q := by
  by_cases hq : q = 0
  · subst q
    simp [localFactor, normMultiplicity, Nat.not_prime_zero]
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have he : ((q:ℝ)/((q:ℝ)-1)) = (1-(q:ℝ)⁻¹)⁻¹ := by
    have hf : 1 - (q:ℝ)⁻¹ = ((q:ℝ)-1)/(q:ℝ) := by field_simp
    rw [hf, inv_div]
  simp only [localFactor, normMultiplicity]
  split_ifs <;> simp [Rat.cast_div, Rat.cast_sub, he]

end IntegerCutoff

/-- Knowing the ideal counts up to the cutoff suffices to pass from the
quadratic rational product to the product in the full ring of integers. -/
theorem primeIdealProduct_eq_partialProduct (D n : ℕ)
    (h : ∀ q ≤ n, (idealsOfNorm K q).card = IntegerCutoff.normMultiplicity D q) :
    primeIdealProduct K n = (IntegerCutoff.partialProduct D n : ℝ) := by
  rw [primeIdealProduct_nat_eq, IntegerCutoff.partialProduct, Rat.cast_prod]
  apply Finset.prod_congr rfl
  intro q hq
  rw [h q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), IntegerCutoff.localFactor_eq_pow]

end QuadraticMertens
