import QuadraticMertens.Threshold
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Ordinary convergence of the harmonic series weighted by the two
real quadratic characters. Cauchy’s mean value theorem gives a uniform
remainder bound of D/(N+1), including ungrouped partial sums. -/

set_option maxHeartbeats 1600000
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace QuadraticMertens.Character

private def block (a : ℕ → ℝ) (d n : ℕ) (x : ℝ) :=
  ∑ i ∈ range d, a (n+i) * x^i

private theorem rotate (a : ℕ → ℝ) {d : ℕ} (per : ∀ n, a (n+d)=a n) (n : ℕ) (x : ℝ) :
    block a d n x + a n * x^d = a n + x * block a d (n+1) x := by
  calc
    _ = ∑ i ∈ range (d+1), a (n+i)*x^i := by rw [sum_range_succ, per]; rfl
    _ = _ := by
      rw [sum_range_succ', block, mul_sum]
      simp only [Nat.add_zero, pow_zero, mul_one]
      rw [add_comm (a n)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show n+(i+1)=n+1+i by omega, pow_succ]
      ring

private def remainder (a : ℕ → ℝ) (d n : ℕ) (x : ℝ) :=
  block a d n x / (1-x^d)

private theorem remainder_step {a : ℕ → ℝ} {d : ℕ} (hd : 0<d)
    (per : ∀ n, a (n+d)=a n) (n : ℕ) {x : ℝ} (hx : x∈Set.Ioo 0 1) :
    remainder a d n x = a n + x * remainder a d (n+1) x := by
  have hxD : 0 < 1-x^d := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hd.ne')
  unfold remainder
  field_simp [hxD.ne']
  linarith only [rotate a per n x]

private theorem tail_bound {a : ℕ → ℝ} {d : ℕ} (hd : 0<d)
    (per : ∀ n, a (n+d)=a n) (hs : block a d 0 1 = 0)
    (ha : ∀ n, |a n| ≤ 1) (n : ℕ) {x : ℝ} (hx : x∈Set.Ioo 0 1) :
    |remainder a d n x| ≤ d := by
  have hs' : ∀ j, block a d j 1 = 0 := by
    intro j
    induction j with
    | zero => exact hs
    | succ k hk =>
      have h := rotate a per k 1
      simpa [hk] using h.symm
  have hz : ∑ i ∈ range d, a (n+i) = 0 := by simpa [block] using hs' n
  have he : block a d n x = ∑ i ∈ range d, a (n+i)*(x^i-1) := by
    simp [block,mul_sub,sum_sub_distrib,hz]
  have hp : 0 < 1-x^d := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hd.ne')
  rw [remainder, abs_div, abs_of_pos hp, div_le_iff₀ hp, he]
  calc
    _ ≤ ∑ i ∈ range d, |a (n+i)*(x^i-1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range d, (1-x^d) := by
      apply Finset.sum_le_sum
      intro i hi
      have hix := pow_le_one₀ hx.1.le hx.2.le (n:=i)
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hix)]
      have hb := mul_le_mul_of_nonneg_right (ha (n+i)) (sub_nonneg.mpr hix)
      have hpx := pow_le_pow_of_le_one hx.1.le hx.2.le
        (Finset.mem_range.mp hi).le
      linarith only [hb,hpx]
    _ = _ := by simp; ring

private def primitiveSum (a : ℕ → ℝ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ range N, (a n / (n+1)) * x^(n+1)

private theorem primitive_deriv {a : ℕ → ℝ} {d : ℕ} {F : ℝ → ℝ}
    (hd : 0<d) (per : ∀ n, a (n+d)=a n)
    (hF : ∀ x∈Set.Ioo 0 1, HasDerivAt F (remainder a d 0 x) x) (N : ℕ)
    (x : ℝ) (hx : x∈Set.Ioo 0 1) :
    HasDerivAt (fun t => F t - primitiveSum a N t) (x^N * remainder a d N x) x := by
  induction N with
  | zero => simpa [primitiveSum] using hF x hx
  | succ N ih =>
    have hterm : HasDerivAt (fun t : ℝ => a N / (N+1) * t^(N+1)) (a N * x^N) x := by
      convert (hasDerivAt_pow (N+1) x).const_mul (a N/(N+1)) using 1
      simp only [Nat.cast_add_one, Nat.add_sub_cancel]
      field_simp
      ring
    convert ih.sub hterm using 1
    · ext y
      simp [primitiveSum,Finset.sum_range_succ]
      ring
    · rw [remainder_step hd per N hx, pow_succ]
      ring

/-- Evaluation at one via the ordinary (ordered) real character partial sums. -/
private theorem periodic_primitive {a : ℕ → ℝ} {d : ℕ} {F : ℝ → ℝ}
    (hd : 0<d) (per : ∀ n, a (n+d)=a n) (hs : block a d 0 1=0) (ha : ∀ n, |a n|≤1)
    (hFc : ContinuousOn F (Set.Icc 0 1))
    (hF : ∀ x∈Set.Ioo 0 1, HasDerivAt F (remainder a d 0 x) x) :
    Tendsto (fun N => ∑ n ∈ range N, a n / (n+1)) atTop (𝓝 (F 1-F 0)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun n => dist_nonneg)
    (g := fun N : ℕ => (d:ℝ) * (1/(N+1)))
  · intro N
    let E (t : ℝ) := F t - primitiveSum a N t
    have hEc : ContinuousOn E (Set.Icc 0 1) := by
      apply hFc.sub
      unfold primitiveSum
      fun_prop
    obtain ⟨c,hc,heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope E
      (fun c => c^N * remainder a d N c) (show (0:ℝ)<1 by norm_num) hEc
      (primitive_deriv hd per hF N) (fun t => t^(N+1))
      (fun t => ((N:ℝ)+1)*t^N) (continuous_pow _).continuousOn
      (fun x _ => by simpa using hasDerivAt_pow (N+1) x)
    simp only [one_pow, zero_pow (Nat.succ_ne_zero N), sub_zero, one_mul] at heq
    have hc' : 0 < c^N := pow_pos hc.1 N
    have he : remainder a d N c = (E 1-E 0)*((N:ℝ)+1) := by
      apply (mul_right_cancel₀ hc'.ne')
      linear_combination heq
    have hb := tail_bound hd per hs ha N hc
    rw [he, abs_mul, abs_of_pos (by positivity : 0<(N:ℝ)+1)] at hb
    have hr := (le_div_iff₀ (by positivity : 0<(N:ℝ)+1)).mpr hb
    simp [E,primitiveSum] at hr
    rw [Real.dist_eq, ← abs_neg]
    convert hr using 1 <;> ring_nf
  · simpa using (tendsto_const_nhds (x := (d:ℝ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat

end QuadraticMertens.Character

namespace QuadraticMertens.Character

/-- The real quadratic character (n/D), evaluated by the defining square
test in the prime field. The present application has D an odd prime. -/
def characterInt (D n : ℕ) : ℤ :=
  if n % D = 0 then 0 else
  if (List.range D).any (fun b => (b*b)%D == n%D) then 1 else -1

def shifted (D n : ℕ) : ℝ := characterInt D (n+1)

private theorem char_per (D n : ℕ) : shifted D (n+D)=shifted D n := by
  simp only [shifted, characterInt, show n+D+1 = n+1+D by omega, Nat.add_mod_right]

private theorem char_bound (D n : ℕ) : |shifted D n| ≤ 1 := by
  unfold shifted characterInt
  split_ifs <;> norm_num

private def q5 (r x : ℝ) := x^2 + (1+r)/2*x + 1
private def q5' (r x : ℝ) := 2*x + (1+r)/2
private def q13 (r x : ℝ) :=
  x^6 + (1+r)/2*x^5 + 2*x^4 + (r-1)/2*x^3 + 2*x^2 + (1+r)/2*x + 1
private def q13' (r x : ℝ) :=
  6*x^5 + 5*((1+r)/2)*x^4 + 8*x^3 + 3*((r-1)/2)*x^2 + 4*x + (1+r)/2

private theorem dq5 (r x : ℝ) : HasDerivAt (q5 r) (q5' r x) x := by
  convert (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul ((1+r)/2))).add_const 1) using 1
  simp [q5',q5]
private theorem dq13 (r x : ℝ) : HasDerivAt (q13 r) (q13' r x) x := by
  convert ((((((((hasDerivAt_pow 6 x).add ((hasDerivAt_pow 5 x).const_mul ((1+r)/2))).add ((hasDerivAt_pow 4 x).const_mul 2)).add ((hasDerivAt_pow 3 x).const_mul ((r-1)/2))).add ((hasDerivAt_pow 2 x).const_mul 2)).add ((hasDerivAt_id x).const_mul ((1+r)/2))).add_const 1)) using 1
  simp [q13',q13]
  ring

private theorem block5 (x : ℝ) : block (shifted 5) 5 0 x = (1 : ℝ)*x^0 + (-1 : ℝ)*x^1 + (-1 : ℝ)*x^2 + (1 : ℝ)*x^3 := by
  have hc1 : characterInt 5 1 = (1:ℤ) := by decide +kernel
  have hc2 : characterInt 5 2 = (-1:ℤ) := by decide +kernel
  have hc3 : characterInt 5 3 = (-1:ℤ) := by decide +kernel
  have hc4 : characterInt 5 4 = (1:ℤ) := by decide +kernel
  have hc5 : characterInt 5 5 = (0:ℤ) := by decide +kernel
  norm_num [block, shifted, Finset.sum_range_succ, hc1, hc2, hc3, hc4, hc5]

private def F5 (x : ℝ) := (Real.log (q5 (Real.sqrt 5) x) - Real.log (q5 (-Real.sqrt 5) x)) / Real.sqrt 5

private theorem q5_positive {x : ℝ} (hx : 0 ≤ x) :
    0 < q5 (Real.sqrt 5) x ∧ 0 < q5 (-Real.sqrt 5) x := by
  have hs : (1:ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hc : 0 < Real.sqrt 5-1 := by linarith
  have hp : 0 < q5 (Real.sqrt 5) x := by unfold q5; positivity
  have he : q5 (-Real.sqrt 5) x * q5 (Real.sqrt 5) x = 1 + x^1 + x^2 + x^3 + x^4 := by
    unfold q5
    ring_nf
    simp only [Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)]
    ring
  exact ⟨hp,(mul_pos_iff_of_pos_right hp).mp (he ▸ (by positivity))⟩

/-- The ordered partial sums giving L(1,χ₅) converge to the explicit residue. -/
theorem five_character_value :
    Tendsto (fun N => ∑ n ∈ range N, (characterInt 5 (n+1):ℝ)/(n+1))
      atTop (𝓝 kappa5) := by
  let r := Real.sqrt 5
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : r^2=5 := Real.sq_sqrt (by norm_num)
  have hs3 : r^3 = 5*r := by rw [show r^3 = r^2*r by ring, hs]
  have hd (x : ℝ) (hx : x∈Set.Icc 0 1) :
      HasDerivAt (F5) ((q5' r x / q5 r x - q5' (-r) x / q5 (-r) x) / r) x :=
    (((dq5 r x).log (q5_positive hx.1).1.ne').sub
      ((dq5 (-r) x).log (q5_positive hx.1).2.ne')).div_const r
  have hu : ∀ x∈Set.Ioo 0 1, HasDerivAt (F5) (remainder (shifted 5) 5 0 x) x := by
    intro x hx
    apply (hd x ⟨hx.1.le,hx.2.le⟩).congr_deriv
    have h1 := (q5_positive hx.1.le).1.ne'
    have h2 := (q5_positive hx.1.le).2.ne'
    have den : 0 < 1-x^5 := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide))
    change q5 r x ≠ 0 at h1
    change q5 (-r) x ≠ 0 at h2
    rw [remainder, block5]
    field_simp [hr.ne', h1, h2, den.ne']
    unfold q5' q5
    ring_nf
    simp only [hs,hs3]
    ring
  have limit := periodic_primitive (d:=5) (a:=shifted 5) (F:=F5)
    (by decide) (char_per 5) (by rw [block5]; norm_num) (char_bound 5)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) hu
  have hratio : q5 r 1 / q5 (-r) 1 = ((1+r)/2)^2 := by
    apply (div_eq_iff (q5_positive (show (0:ℝ)≤1 by norm_num)).2.ne').2
    change q5 r 1 = ((1+r)/2)^2 * q5 (-r) 1
    unfold q5
    ring_nf
    simp only [hs,hs3]
    ring
  have hend : F5 1 - F5 0 = 2*Real.log ((1+r)/2)/r := by
    change (Real.log (q5 r 1)-Real.log (q5 (-r) 1))/r -
      (Real.log (q5 r 0)-Real.log (q5 (-r) 0))/r = _
    rw [← Real.log_div (q5_positive (show (0:ℝ)≤1 by norm_num)).1.ne'
      (q5_positive (show (0:ℝ)≤1 by norm_num)).2.ne', hratio, Real.log_pow]
    norm_num [q5]
  rwa [hend] at limit

private theorem block13 (x : ℝ) : block (shifted 13) 13 0 x = (1 : ℝ)*x^0 + (-1 : ℝ)*x^1 + (1 : ℝ)*x^2 + (1 : ℝ)*x^3 + (-1 : ℝ)*x^4 + (-1 : ℝ)*x^5 + (-1 : ℝ)*x^6 + (-1 : ℝ)*x^7 + (1 : ℝ)*x^8 + (1 : ℝ)*x^9 + (-1 : ℝ)*x^10 + (1 : ℝ)*x^11 := by
  have hc1 : characterInt 13 1 = (1:ℤ) := by decide +kernel
  have hc2 : characterInt 13 2 = (-1:ℤ) := by decide +kernel
  have hc3 : characterInt 13 3 = (1:ℤ) := by decide +kernel
  have hc4 : characterInt 13 4 = (1:ℤ) := by decide +kernel
  have hc5 : characterInt 13 5 = (-1:ℤ) := by decide +kernel
  have hc6 : characterInt 13 6 = (-1:ℤ) := by decide +kernel
  have hc7 : characterInt 13 7 = (-1:ℤ) := by decide +kernel
  have hc8 : characterInt 13 8 = (-1:ℤ) := by decide +kernel
  have hc9 : characterInt 13 9 = (1:ℤ) := by decide +kernel
  have hc10 : characterInt 13 10 = (1:ℤ) := by decide +kernel
  have hc11 : characterInt 13 11 = (-1:ℤ) := by decide +kernel
  have hc12 : characterInt 13 12 = (1:ℤ) := by decide +kernel
  have hc13 : characterInt 13 13 = (0:ℤ) := by decide +kernel
  norm_num [block, shifted, Finset.sum_range_succ, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13]

private def F13 (x : ℝ) := (Real.log (q13 (Real.sqrt 13) x) - Real.log (q13 (-Real.sqrt 13) x)) / Real.sqrt 13

private theorem q13_positive {x : ℝ} (hx : 0 ≤ x) :
    0 < q13 (Real.sqrt 13) x ∧ 0 < q13 (-Real.sqrt 13) x := by
  have hs : (1:ℝ) < Real.sqrt 13 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hc : 0 < Real.sqrt 13-1 := by linarith
  have hp : 0 < q13 (Real.sqrt 13) x := by unfold q13; positivity
  have he : q13 (-Real.sqrt 13) x * q13 (Real.sqrt 13) x = 1 + x^1 + x^2 + x^3 + x^4 + x^5 + x^6 + x^7 + x^8 + x^9 + x^10 + x^11 + x^12 := by
    unfold q13
    ring_nf
    simp only [Real.sq_sqrt (show (0:ℝ)≤13 by norm_num)]
    ring
  exact ⟨hp,(mul_pos_iff_of_pos_right hp).mp (he ▸ (by positivity))⟩

/-- The ordered partial sums giving L(1,χ₁₃) converge to the explicit residue. -/
theorem thirteen_character_value :
    Tendsto (fun N => ∑ n ∈ range N, (characterInt 13 (n+1):ℝ)/(n+1))
      atTop (𝓝 kappa13) := by
  let r := Real.sqrt 13
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : r^2=13 := Real.sq_sqrt (by norm_num)
  have hs3 : r^3 = 13*r := by rw [show r^3 = r^2*r by ring, hs]
  have hd (x : ℝ) (hx : x∈Set.Icc 0 1) :
      HasDerivAt (F13) ((q13' r x / q13 r x - q13' (-r) x / q13 (-r) x) / r) x :=
    (((dq13 r x).log (q13_positive hx.1).1.ne').sub
      ((dq13 (-r) x).log (q13_positive hx.1).2.ne')).div_const r
  have hu : ∀ x∈Set.Ioo 0 1, HasDerivAt (F13) (remainder (shifted 13) 13 0 x) x := by
    intro x hx
    apply (hd x ⟨hx.1.le,hx.2.le⟩).congr_deriv
    have h1 := (q13_positive hx.1.le).1.ne'
    have h2 := (q13_positive hx.1.le).2.ne'
    have den : 0 < 1-x^13 := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide))
    change q13 r x ≠ 0 at h1
    change q13 (-r) x ≠ 0 at h2
    rw [remainder, block13]
    field_simp [hr.ne', h1, h2, den.ne']
    unfold q13' q13
    ring_nf
    simp only [hs,hs3]
    ring
  have limit := periodic_primitive (d:=13) (a:=shifted 13) (F:=F13)
    (by decide) (char_per 13) (by rw [block13]; norm_num) (char_bound 13)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) hu
  have hratio : q13 r 1 / q13 (-r) 1 = ((3+r)/2)^2 := by
    apply (div_eq_iff (q13_positive (show (0:ℝ)≤1 by norm_num)).2.ne').2
    change q13 r 1 = ((3+r)/2)^2 * q13 (-r) 1
    unfold q13
    ring_nf
    simp only [hs,hs3]
    ring
  have hend : F13 1 - F13 0 = 2*Real.log ((3+r)/2)/r := by
    change (Real.log (q13 r 1)-Real.log (q13 (-r) 1))/r -
      (Real.log (q13 r 0)-Real.log (q13 (-r) 0))/r = _
    rw [← Real.log_div (q13_positive (show (0:ℝ)≤1 by norm_num)).1.ne'
      (q13_positive (show (0:ℝ)≤1 by norm_num)).2.ne', hratio, Real.log_pow]
    norm_num [q13]
  rwa [hend] at limit


private theorem character_eq_legendre_of_table {D : ℕ} [Fact D.Prime]
    (h : ∀ i : Fin D, characterInt D i = legendreSym D (i:ℤ)) (n : ℕ) :
    characterInt D n = legendreSym D (n:ℤ) := by
  let i : Fin D := ⟨n%D, Nat.mod_lt _ (@Fact.out D.Prime _).pos⟩
  have hi : characterInt D n = characterInt D i := by simp [i,characterInt]
  rw [hi, h i]
  change legendreSym D ((n%D : ℕ):ℤ) = legendreSym D (n:ℤ)
  rw [Int.natCast_mod]
  exact (legendreSym.mod D _).symm

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem five_eq_legendre (n : ℕ) : characterInt 5 n = legendreSym 5 (n:ℤ) :=
  character_eq_legendre_of_table (by decide +kernel) n

theorem thirteen_eq_legendre (n : ℕ) : characterInt 13 n = legendreSym 13 (n:ℤ) :=
  character_eq_legendre_of_table (by decide +kernel) n

/-- The ordinary Dirichlet series at one, with mathlib's Legendre symbol. -/
theorem five_legendre_value :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (legendreSym 5 ((n+1 : ℕ):ℤ) : ℝ)/(n+1))
      atTop (𝓝 kappa5) := by
  simpa only [five_eq_legendre] using five_character_value

/-- The ordinary Dirichlet series at one, with mathlib's Legendre symbol. -/
theorem thirteen_legendre_value :
    Tendsto (fun N : ℕ => ∑ n ∈ range N, (legendreSym 13 ((n+1 : ℕ):ℤ) : ℝ)/(n+1))
      atTop (𝓝 kappa13) := by
  simpa only [thirteen_eq_legendre] using thirteen_character_value

end QuadraticMertens.Character
