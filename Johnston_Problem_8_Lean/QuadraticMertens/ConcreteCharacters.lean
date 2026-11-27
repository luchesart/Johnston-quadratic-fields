import QuadraticMertens.CharacterValues
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! The two residue tests written in the paper define genuine primitive
quadratic Dirichlet characters, via mathlib's quadratic character of a
finite field and the canonical inclusion of its integer values into ℂ. -/

noncomputable section
namespace QuadraticMertens.Character

/-- The complex-valued quadratic Dirichlet character at a prime modulus. -/
def quadraticDirichlet (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem quadraticDirichlet_nat (p : ℕ) [Fact p.Prime] (n : ℕ) :
    quadraticDirichlet p (n : ZMod p) = (legendreSym p (n : ℤ) : ℂ) := by
  simp [quadraticDirichlet, legendreSym, MulChar.ringHomComp_apply]

theorem quadraticDirichlet_quadratic (p : ℕ) [Fact p.Prime] :
    (quadraticDirichlet p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

abbrev chi5 : DirichletCharacter ℂ 5 := quadraticDirichlet 5
abbrev chi13 : DirichletCharacter ℂ 13 := quadraticDirichlet 13

theorem chi5_nat (n : ℕ) : chi5 (n : ZMod 5) = (characterInt 5 n : ℂ) := by
  rw [five_eq_legendre]
  exact quadraticDirichlet_nat 5 n

theorem chi13_nat (n : ℕ) : chi13 (n : ZMod 13) = (characterInt 13 n : ℂ) := by
  rw [thirteen_eq_legendre]
  exact quadraticDirichlet_nat 13 n

private theorem character_ne_one_of_neg_one {p : ℕ} (χ : DirichletCharacter ℂ p)
    {a : ZMod p} (hu : IsUnit a) (ha : χ a = -1) : χ ≠ 1 := by
  intro h
  rw [h, MulChar.one_apply hu] at ha
  norm_num at ha

theorem chi5_ne_one : chi5 ≠ 1 := by
  apply character_ne_one_of_neg_one chi5 (a := ((2 : ℕ) : ZMod 5)) (isUnit_iff_ne_zero.mpr (by decide))
  rw [chi5_nat, show characterInt 5 2 = -1 by decide]
  norm_num

theorem chi13_ne_one : chi13 ≠ 1 := by
  apply character_ne_one_of_neg_one chi13 (a := ((2 : ℕ) : ZMod 13)) (isUnit_iff_ne_zero.mpr (by decide))
  rw [chi13_nat, show characterInt 13 2 = -1 by decide]
  norm_num

/-- At a prime modulus every nonprincipal character has full conductor. -/
private theorem primitive_of_prime_level {p : ℕ} (hp : p.Prime) (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) : χ.IsPrimitive := by
  rcases hp.eq_one_or_self_of_dvd χ.conductor χ.conductor_dvd_level with h | h
  · exact False.elim (hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one hp.ne_zero).2 h))
  · exact h

theorem chi5_primitive : chi5.IsPrimitive :=
  primitive_of_prime_level (by decide) _ chi5_ne_one

theorem chi13_primitive : chi13.IsPrimitive :=
  primitive_of_prime_level (by decide) _ chi13_ne_one

end QuadraticMertens.Character
