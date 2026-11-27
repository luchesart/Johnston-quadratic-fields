import QuadraticMertens.Fields
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Rat.Lemmas

/-! Quadratic conjugation and ideal norms used in both integer-cutoff computations. -/

noncomputable section

open NumberField Polynomial
open scoped NumberField
namespace QuadraticMertens
theorem sqrt_minpoly (p : ℕ) (hp : p.Prime) :
    minpoly ℚ (Real.sqrt (p : ℝ)) = X^2 - C (p : ℚ) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_sub_C]
      decide
    · intro y hy
      have hs : y ^ 2 = (p : ℚ) := by
        simpa [Polynomial.IsRoot.def, sub_eq_zero] using hy
      exact hp.not_isSquare (Rat.isSquare_natCast_iff.mp ⟨y, by simpa [pow_two] using hs.symm⟩)
  · simp [Real.sq_sqrt (Nat.cast_nonneg p)]
  · exact monic_X_pow_sub_C _ (by decide)

theorem rank_two (p : ℕ) (hp : p.Prime) :
    Module.finrank ℚ (quadraticField p) = 2 := by
  rw [quadraticField, IntermediateField.adjoin.finrank (sqrt_isIntegral p),
    sqrt_minpoly p hp, natDegree_X_pow_sub_C]

theorem rational_principal_norm (p : ℕ) (hp : p.Prime) (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 (quadraticField p))}) = n ^ 2 := by
  let K := quadraticField p
  have h := Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis K) (n : ℤ)
  rw [← Module.finrank_eq_card_basis (RingOfIntegers.basis K),
    RingOfIntegers.rank, rank_two p hp] at h
  simpa [Ideal.absNorm_span_singleton, Int.natAbs_pow] using congrArg Int.natAbs h

theorem eq_of_le_of_equal_norm {K : Type*} [Field K] [NumberField K]
    {J I : Ideal (𝓞 K)} (hle : J ≤ I) (he : J.absNorm = I.absNorm)
    (hpos : 0 < I.absNorm) : J = I := by
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr hle
  have h : I.absNorm * 1 = I.absNorm * A.absNorm := by
    rw [mul_one, ← map_mul, ← hA, he]
  have ha : A.absNorm = 1 := (Nat.eq_of_mul_eq_mul_left hpos h).symm
  simpa only [Ideal.absNorm_eq_one_iff.mp ha, ← Ideal.one_eq_top, mul_one] using hA



/-- A generator in the full ring of integers, with its conjugation automorphism. -/
theorem conjugate_root (d : ℕ) (hd : d.Prime) :
    ∃ r : 𝓞 (quadraticField d), r^2 = (d : 𝓞 _) ∧
      ∃ e : 𝓞 (quadraticField d) ≃+* 𝓞 (quadraticField d), e r = -r := by
  let K := quadraticField d
  let s : K := IntermediateField.AdjoinSimple.gen ℚ (Real.sqrt (d:ℝ))
  have hs : s^2 = (d:K) := by apply Subtype.ext; exact Real.sq_sqrt (Nat.cast_nonneg d)
  have hint : IsIntegral ℤ s := by
    refine ⟨X^2 - C (d:ℤ), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hs]
  let r : 𝓞 K := ⟨s,hint⟩
  have hr : r^2 = (d:𝓞 K) := by apply RingOfIntegers.ext; exact hs
  have hroot : -s ∈ (minpoly ℚ (Real.sqrt (d:ℝ))).aroots K := by
    rw [sqrt_minpoly d hd, Polynomial.mem_aroots]
    exact ⟨(monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero, by simp [hs]⟩
  let f : K →ₐ[ℚ] K := (IntermediateField.algHomAdjoinIntegralEquiv ℚ
    (sqrt_isIntegral d)).symm ⟨-s,hroot⟩
  have hf : f s = -s := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen
    ℚ (sqrt_isIntegral d) ⟨-s,hroot⟩
  let fe : K ≃ₐ[ℚ] K := AlgEquiv.ofBijective f
    ⟨f.injective, (LinearMap.injective_iff_surjective (f:=f.toLinearMap)).mp f.injective⟩
  exact ⟨r,hr,RingOfIntegers.mapRingEquiv fe, RingOfIntegers.ext hf⟩

private theorem norm_equality_of_square (a b : ℕ) (h : a*a = b*b) : a=b := by
  nlinarith only [h, sq_nonneg (a-b:ℤ)]

/-- Norm and product information for two conjugate elements of rational product p. -/
theorem conjugate_split_data {d : ℕ} (hd : d.Prime) (p a b : ℕ)
    (hnum : a*a = p + b*b*d) (hsep : ¬ p ∣ (2*a)^2) :
    ∃ u v : 𝓞 (quadraticField d), u*v = p ∧
      (Ideal.span {u}).absNorm = p ∧ (Ideal.span {v}).absNorm = p ∧ Ideal.span {u} ≠ Ideal.span {v} := by
  let K := quadraticField d
  obtain ⟨r, hrr, e, he⟩ := conjugate_root d hd
  let u : 𝓞 K := (a:𝓞 K) + (b:𝓞 K)*r
  let v : 𝓞 K := (a:𝓞 K) - (b:𝓞 K)*r
  have huv : u*v = p := by
    change ((a:𝓞 K)+(b:𝓞 K)*r)*((a:𝓞 K)-(b:𝓞 K)*r) = _
    rw [← sq_sub_sq, mul_pow, hrr]
    have h : (a:𝓞 K)*a = p + b*b*d := by exact_mod_cast hnum
    linear_combination h
  have hev : e u = v := by simp [u,v,he,sub_eq_add_neg]
  let U : Ideal (𝓞 K) := Ideal.span {u}
  let V : Ideal (𝓞 K) := Ideal.span {v}
  have hn : U.absNorm = V.absNorm := by
    apply Nat.card_congr (Ideal.quotientEquiv U V e ?_).toEquiv
    simp only [U,V,Ideal.map_span,Set.image_singleton]
    change Ideal.span {v} = Ideal.span {e u}
    rw [hev]
  have hN : U.absNorm * V.absNorm = p^2 := by
    rw [← map_mul, show U*V = Ideal.span {(p:𝓞 K)} by
      change Ideal.span {u} * Ideal.span {v} = _
      rw [Ideal.span_singleton_mul_span_singleton,huv]]
    exact rational_principal_norm d hd p
  have hu : U.absNorm = p := norm_equality_of_square _ _ (by simpa only [← hn,pow_two] using hN)
  have hv := hn.symm.trans hu
  have hne : U ≠ V := by
    intro hh
    have hm1 : u ∈ U := Ideal.mem_span_singleton_self _
    have hm2 : v ∈ U := by rw [hh]; exact Ideal.mem_span_singleton_self _
    have hm : ((2*a:ℕ):𝓞 K) ∈ U := by
      convert U.add_mem hm1 hm2 using 1
      simp [u,v]
      ring
    have hI := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem U).mpr hm)
    rw [hu, rational_principal_norm d hd (2*a)] at hI
    exact hsep hI
  exact ⟨u,v,huv,hu,hv,hne⟩

theorem ramified_data {d : ℕ} (hd : d.Prime) :
    ∃ r : 𝓞 (quadraticField d), r*r = d ∧ (Ideal.span {r}).absNorm = d := by
  obtain ⟨r,hr,_⟩ := conjugate_root d hd
  rw [pow_two] at hr
  refine ⟨r,hr,norm_equality_of_square _ _ ?_⟩
  rw [← map_mul,Ideal.span_singleton_mul_span_singleton,hr,rational_principal_norm d hd d,pow_two]

end QuadraticMertens
