import QuadraticMertens.LocalArithmetic
import Mathlib.Data.Nat.Factorization.Induction

open NumberField
open scoped NumberField
namespace QuadraticMertens


/-- A positive integer in a prime ideal has a rational prime factor in that ideal. -/
private theorem prime_mem_of_nat_mem {R : Type*} [CommRing R] (I : Ideal R) (hi : I.IsPrime)
    (n : ℕ) (hn : n ≠ 0) (hm : (n:R) ∈ I) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p:R) ∈ I := by
  revert hn hm
  induction n using Nat.recOnMul with
  | h0 => simp
  | h1 =>
    intro _ h
    exact False.elim (hi.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using h)))
  | hp p hp => exact fun _ h => ⟨p,hp,dvd_refl _,h⟩
  | h a b ha hb =>
    intro h0 hm
    rw [Nat.cast_mul] at hm
    rcases hi.mem_or_mem hm with hA | hB
    · obtain ⟨p,hp,hd,hm⟩ := ha (left_ne_zero_of_mul h0) hA
      exact ⟨p,hp,dvd_mul_of_dvd_left hd _,hm⟩
    · obtain ⟨p,hp,hd,hm⟩ := hb (right_ne_zero_of_mul h0) hB
      exact ⟨p,hp,dvd_mul_of_dvd_right hd _,hm⟩

/-- For a quadratic field a prime ideal above p has norm p or p squared. -/
theorem quadratic_norm_cases {D : ℕ} (hD : D.Prime)
    (I : Ideal (𝓞 (quadraticField D))) (h0 : I ≠ ⊥) (hi : I.IsPrime) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 (quadraticField D)) ∈ I ∧
      (I.absNorm = p ∨ I.absNorm = p^2) := by
  obtain ⟨p,hp,_,hm⟩ := prime_mem_of_nat_mem I hi I.absNorm
    (fun h => h0 (Ideal.absNorm_eq_zero_iff.mp h)) (Ideal.absNorm_mem I)
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  rw [rational_principal_norm D hD p] at hd
  obtain ⟨e, he, hne⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨p,hp,hm,?_⟩
  interval_cases e
  · exact False.elim (hi.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using hne)))
  · exact Or.inl (by simpa using hne)
  · exact Or.inr hne

/-- If norm p occurs then the rational prime cannot also give a prime ideal of norm p². -/
theorem square_norm_excluded {D p : ℕ} (hD : D.Prime) (hp : p.Prime)
    {J : Ideal (𝓞 (quadraticField D))} (hj : J.absNorm = p)
    {I : Ideal (𝓞 (quadraticField D))} (hi : I.IsPrime) : I.absNorm ≠ p^2 := by
  intro he
  have h0 : I ≠ ⊥ := by rintro rfl; exact (pow_ne_zero 2 hp.ne_zero) (by simpa using he.symm)
  have hmem := Ideal.absNorm_mem I
  rw [he, Nat.cast_pow] at hmem
  have hpi : (p : 𝓞 (quadraticField D)) ∈ I := hi.mem_of_pow_mem 2 hmem
  have hJI := eq_of_le_of_equal_norm ((Ideal.span_singleton_le_iff_mem _).mpr hpi)
    ((rational_principal_norm D hD p).trans he.symm) (by rw [he]; exact pow_pos hp.pos _)
  have hpJ := Ideal.absNorm_mem J
  rw [hj] at hpJ
  have hle : I ≤ J := hJI ▸ (Ideal.span_singleton_le_iff_mem _).mpr hpJ
  have hproper : J ≠ ⊤ := by
    intro ht
    exact hp.ne_one (hj.symm.trans (Ideal.absNorm_eq_one_iff.mpr ht))
  have hIJ := (hi.isMaximal h0).eq_of_le hproper hle
  have hh : p^2 = p := he.symm.trans ((congrArg Ideal.absNorm hIJ).trans hj)
  nlinarith [hp.two_le]


private theorem five_table : ∀ n p : Fin 29, p.val.Prime →
    (n.val = p.val ∨ n.val = p.val^2) →
    n.val ≠ 2 → n.val ≠ 3 → n.val ≠ 7 → n.val ≠ 13 → n.val ≠ 17 → n.val ≠ 23 → n.val ≠ 25 →
    n.val = 4 ∨ n.val = 5 ∨ n.val = 9 ∨ n.val = 11 ∨ n.val = 19 := by decide +kernel

theorem five_norm_support (I : Ideal (𝓞 (quadraticField 5))) (h0 : I ≠ ⊥) (hi : I.IsPrime)
    (hle : I.absNorm ≤ 28) (hsmall : ∃ J : Ideal (𝓞 (quadraticField 5)), J.absNorm = 5) :
    I.absNorm = 4 ∨ I.absNorm = 5 ∨ I.absNorm = 9 ∨ I.absNorm = 11 ∨ I.absNorm = 19 := by
  obtain ⟨p,hp,_,hc⟩ := quadratic_norm_cases (by decide : Nat.Prime 5) I h0 hi
  have hb : p < 29 := by rcases hc with h | h <;> nlinarith [hp.two_le]
  obtain ⟨J,hJ⟩ := hsmall
  apply five_table ⟨I.absNorm,by omega⟩ ⟨p,hb⟩ hp hc
  all_goals first
    | exact square_norm_excluded (by decide : Nat.Prime 5) (by decide : Nat.Prime 5) hJ hi
    | exact norm_ne_prime_of_root _ (by decide) (quadratic_integral_root 1) (by decide) I

set_option maxRecDepth 10000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 4000000 in
private theorem thirteen_table : ∀ n p : Fin 17, p.val.Prime →
    (n.val = p.val ∨ n.val = p.val^2) →
    n.val ≠ 2 → n.val ≠ 5 → n.val ≠ 7 → n.val ≠ 11 → n.val ≠ 9 →
    n.val = 3 ∨ n.val = 4 ∨ n.val = 13 := by
  rintro ⟨n,hn⟩ ⟨p,hp⟩ hpr hcases h2 h5 h7 h11 h9
  change Nat.Prime p at hpr
  change n = p ∨ n = p^2 at hcases
  change n ≠ 2 at h2
  change n ≠ 5 at h5
  change n ≠ 7 at h7
  change n ≠ 11 at h11
  change n ≠ 9 at h9
  change n = 3 ∨ n = 4 ∨ n = 13
  have hlist : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    interval_cases p <;> norm_num at * <;> exact absurd hpr (by decide)
  rcases hlist with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hcases <;> omega

theorem thirteen_norm_support (I : Ideal (𝓞 (quadraticField 13))) (h0 : I ≠ ⊥) (hi : I.IsPrime)
    (hle : I.absNorm ≤ 16) (hsmall : ∃ J : Ideal (𝓞 (quadraticField 13)), J.absNorm = 3) :
    I.absNorm = 3 ∨ I.absNorm = 4 ∨ I.absNorm = 13 := by
  obtain ⟨p,hp,_,hc⟩ := quadratic_norm_cases (by decide : Nat.Prime 13) I h0 hi
  have hb : p < 17 := by rcases hc with h | h <;> nlinarith [hp.two_le]
  obtain ⟨J,hJ⟩ := hsmall
  apply thirteen_table ⟨I.absNorm,by omega⟩ ⟨p,hb⟩ hp hc
  all_goals first
    | exact square_norm_excluded (by decide : Nat.Prime 13) (by decide : Nat.Prime 3) hJ hi
    | exact norm_ne_prime_of_root _ (by decide) (quadratic_integral_root 3) (by decide) I

end QuadraticMertens
