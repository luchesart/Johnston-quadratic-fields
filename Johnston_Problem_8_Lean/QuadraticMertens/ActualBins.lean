import QuadraticMertens.LocalArithmetic
import QuadraticMertens.NormFibers

/-! Exact cardinalities of all nonempty norm fibers up to the cutoffs 28 and 16. -/
noncomputable section
open NumberField
open scoped NumberField
namespace QuadraticMertens


private theorem norm_prime_mem {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {I : Ideal (𝓞 K)} (hn : I.absNorm = p) :
    I ∈ idealsOfNorm K p := by
  apply (mem_idealsOfNorm K).mpr
  refine ⟨fun h => ?_,Ideal.isPrime_of_irreducible_absNorm ?_,hn⟩
  · rw [h,Ideal.absNorm_bot] at hn
    exact hp.ne_zero hn.symm
  · rw [hn]
    exact (Nat.irreducible_iff_nat_prime _).mpr hp

private theorem split_count {d : ℕ} (hd : d.Prime) (p a b : ℕ) (hp : p.Prime)
    (hnum : a*a = p + b*b*d) (hsep : ¬ p ∣ (2*a)^2) :
    (idealsOfNorm (quadraticField d) p).card = 2 := by
  classical
  let K := quadraticField d
  obtain ⟨u,v,hmul,hu,hv,hne⟩ := conjugate_split_data hd p a b hnum hsep
  let U : Ideal (𝓞 K) := Ideal.span {u}
  let V : Ideal (𝓞 K) := Ideal.span {v}
  change U.absNorm = p at hu
  change V.absNorm = p at hv
  change U ≠ V at hne
  have hT : idealsOfNorm K p = {U,V} := by
    ext I
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hI
      obtain ⟨_,hpr,hn⟩ := (mem_idealsOfNorm K).mp hI
      have hm : (p:𝓞 K) ∈ I := by simpa only [hn] using Ideal.absNorm_mem I
      rw [← hmul] at hm
      rcases hpr.mem_or_mem hm with h | h
      · exact Or.inl (eq_of_le_of_equal_norm ((Ideal.span_singleton_le_iff_mem _).mpr h)
          (hu.trans hn.symm) (hn ▸ hp.pos)).symm
      · exact Or.inr (eq_of_le_of_equal_norm ((Ideal.span_singleton_le_iff_mem _).mpr h)
          (hv.trans hn.symm) (hn ▸ hp.pos)).symm
    · rintro (rfl|rfl)
      · exact norm_prime_mem hp hu
      · exact norm_prime_mem hp hv
  change (idealsOfNorm K p).card = 2
  rw [hT]
  simp [hne]

private theorem ramified_count {d : ℕ} (hd : d.Prime) :
    (idealsOfNorm (quadraticField d) d).card = 1 := by
  classical
  let K := quadraticField d
  obtain ⟨r,hmul,hr⟩ := ramified_data hd
  let U : Ideal (𝓞 K) := Ideal.span {r}
  have hT : idealsOfNorm K d = {U} := by
    ext I
    simp only [Finset.mem_singleton]
    constructor
    · intro hi
      obtain ⟨_,hp,hn⟩ := (mem_idealsOfNorm K).mp hi
      have hm : (d:𝓞 K) ∈ I := by simpa only [hn] using Ideal.absNorm_mem I
      rw [← hmul] at hm
      have hmem := or_self_iff.mp (hp.mem_or_mem hm)
      exact (eq_of_le_of_equal_norm ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
        (hr.trans hn.symm) (by rw [hn]; exact hd.pos)).symm
    · rintro rfl
      exact norm_prime_mem hd hr
  change (idealsOfNorm K d).card = 1
  simp [hT]

private theorem inert_count {d p : ℕ} (hd : d.Prime) (hp : p.Prime)
    (hnorm : ∀ I : Ideal (𝓞 (quadraticField d)), I.absNorm ≠ p) :
    (idealsOfNorm (quadraticField d) (p^2)).card = 1 := by
  classical
  let K := quadraticField d
  let U : Ideal (𝓞 K) := Ideal.span {(p:𝓞 K)}
  have hu : U.absNorm = p^2 := rational_principal_norm d hd p
  have hbig : 1 < p^2 := by nlinarith [hp.two_le]
  have hproper : U ≠ ⊤ := by intro H; have h1 := Ideal.absNorm_eq_one_iff.mpr H; omega
  obtain ⟨I,hmax,hle⟩ := Ideal.exists_le_maximal U hproper
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hu] at hdiv
  obtain ⟨k,hk,hpow⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hone : I.absNorm ≠ 1 := fun h => hmax.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hin : I.absNorm = p^2 := by
    interval_cases k
    · exact (hone (by simpa only [pow_zero] using hpow)).elim
    · simp at hpow
      exact (hnorm I hpow).elim
    · exact hpow
  have hUI := eq_of_le_of_equal_norm hle (hu.trans hin.symm) (hin ▸ by omega)
  have hUprime : U.IsPrime := hUI ▸ hmax.isPrime
  have hU0 : U ≠ ⊥ := fun h => by have h0 := Ideal.absNorm_eq_zero_iff.mpr h; omega
  have hT : idealsOfNorm K (p^2) = {U} := by
    ext J
    simp only [Finset.mem_singleton]
    constructor
    · intro H
      obtain ⟨_,hj,hn⟩ := (mem_idealsOfNorm K).mp H
      have hm : (p:𝓞 K)*(p:𝓞 K) ∈ J := by
        simpa only [hn,Nat.cast_pow,pow_two,Nat.cast_mul] using Ideal.absNorm_mem J
      have hmem := or_self_iff.mp (hj.mem_or_mem hm)
      exact (eq_of_le_of_equal_norm ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
        (hu.trans hn.symm) (hn ▸ by omega)).symm
    · rintro rfl
      exact (mem_idealsOfNorm K).mpr ⟨hU0,hUprime,hu⟩
  change (idealsOfNorm K (p^2)).card = 1
  simp [hT]

theorem five_bin_four : (idealsOfNorm (quadraticField 5) 4).card = 1 :=
  inert_count (d:=5) (p:=2) (by decide) (by decide)
    (norm_ne_prime_of_root _ Nat.prime_two (quadratic_integral_root 1) (by decide))
theorem five_bin_nine : (idealsOfNorm (quadraticField 5) 9).card = 1 :=
  inert_count (d:=5) (p:=3) (by decide) (by decide)
    (norm_ne_prime_of_root _ Nat.prime_three (quadratic_integral_root 1) (by decide))
theorem thirteen_bin_four : (idealsOfNorm (quadraticField 13) 4).card = 1 :=
  inert_count (d:=13) (p:=2) (by decide) (by decide)
    (norm_ne_prime_of_root _ Nat.prime_two (quadratic_integral_root 3) (by decide))
theorem five_bin_five : (idealsOfNorm (quadraticField 5) 5).card = 1 := ramified_count (by decide)
theorem thirteen_bin_thirteen : (idealsOfNorm (quadraticField 13) 13).card = 1 := ramified_count (by decide)
theorem five_bin_eleven : (idealsOfNorm (quadraticField 5) 11).card = 2 :=
  split_count (d:=5) (by decide) 11 4 1 (by decide) (by decide) (by decide)
theorem five_bin_nineteen : (idealsOfNorm (quadraticField 5) 19).card = 2 :=
  split_count (d:=5) (by decide) 19 8 3 (by decide) (by decide) (by decide)
theorem thirteen_bin_three : (idealsOfNorm (quadraticField 13) 3).card = 2 :=
  split_count (d:=13) (by decide) 3 4 1 (by decide) (by decide) (by decide)

end QuadraticMertens
