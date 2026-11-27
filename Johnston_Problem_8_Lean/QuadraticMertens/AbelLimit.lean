import QuadraticMertens.ConcreteCharacters
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Abelian continuity at the real boundary of an ordered Dirichlet series. -/
open Filter Finset Topology

namespace QuadraticMertens.Ordered

private def prefixSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, a i

/-- The error by which a decreasing weighted average differs from its
last weight times the unweighted partial sum. -/
private theorem weighted_tail (a w : ℕ → ℝ) (B : ℝ) (hB : ∀ n, |prefixSum a n| ≤ B)
    (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n) (n : ℕ) :
    |prefixSum (fun i => w i*a i) n| ≤ w 0*B := by
  have h : ∀ k, |prefixSum (fun i => w i*a i) k - w k * prefixSum a k| ≤ (w 0-w k)*B := by
    intro k
    induction k with
    | zero => simp [prefixSum]
    | succ k ih =>
      have hstep : prefixSum (fun i => w i*a i) (k+1) - w (k+1)*prefixSum a (k+1) =
          prefixSum (fun i => w i*a i) k - w k*prefixSum a k +
            (w k - w (k+1))*prefixSum a (k+1) := by
        simp only [prefixSum, sum_range_succ]
        ring
      rw [hstep]
      calc _ ≤ _ := abs_add_le _ _
           _ ≤ (w 0-w k)*B + (w k-w (k+1))*B := by
             rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw (Nat.le_succ k)))]
             exact add_le_add ih (mul_le_mul_of_nonneg_left (hB _) (sub_nonneg.mpr (hw (Nat.le_succ k))))
           _ = _ := by ring
  calc _ = |(prefixSum (fun i => w i*a i) n - w n*prefixSum a n) + w n*prefixSum a n| := by rw [sub_add_cancel]
       _ ≤ _ := abs_add_le _ _
       _ ≤ (w 0-w n)*B + w n*B := by
         rw [abs_mul, abs_of_nonneg (hw0 n)]
         exact add_le_add (h n) (mul_le_mul_of_nonneg_left (hB n) (hw0 n))
       _ = _ := by ring

private theorem tendsto_weighted {I : Type*} {l : Filter I} (a : ℕ → ℝ) (w : I → ℕ → ℝ)
    {A : ℝ} {F : I → ℝ} (hA : Tendsto (prefixSum a) atTop (𝓝 A))
    (h1 : ∀ n, Tendsto (fun t => w t n) l (𝓝 1))
    (hw : ∀ᶠ t in l, Antitone (w t) ∧ (∀ n, 0 ≤ w t n) ∧ w t 0 ≤ 1)
    (hF : ∀ᶠ t in l, Tendsto (prefixSum (fun n => w t n * a n)) atTop (𝓝 (F t))) :
    Tendsto F l (𝓝 A) := by
  rw [Metric.tendsto_nhds] at hA ⊢
  intro ε hε
  have hδ : 0 < ε/5 := by linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hA _ hδ)
  have hfix : Tendsto (fun t => prefixSum (fun i => w t i * a i) N) l (𝓝 (prefixSum a N)) := by
    unfold prefixSum
    apply tendsto_finset_sum
    intro i _
    simpa using (h1 i).mul (tendsto_const_nhds (x := a i))
  filter_upwards [hw,hF,Metric.tendsto_nhds.mp hfix _ hδ] with t ht hF hx
  obtain ⟨hm,hp,hle⟩ := ht
  have htail (M : ℕ) :
      |prefixSum (fun i => w t i * a i) (N+M) - prefixSum (fun i => w t i * a i) N| ≤ 2*(ε/5) := by
    rw [show prefixSum (fun i => w t i*a i) (N+M) - prefixSum (fun i => w t i*a i) N =
      prefixSum (fun i => w t (N+i) * a (N+i)) M by simp [prefixSum, Finset.sum_range_add]]
    have hsum (k : ℕ) : |prefixSum (fun i => a (N+i)) k| ≤ 2*(ε/5) := by
      have hNk := hN (N+k) (Nat.le_add_right N k)
      have hN' := hN N le_rfl
      rw [Real.dist_eq] at hNk hN'
      rw [show prefixSum (fun i => a (N+i)) k = (prefixSum a (N+k)-A) - (prefixSum a N-A) by
        simp [prefixSum, Finset.sum_range_add]]
      exact (abs_sub _ _).trans (by linarith)
    exact (weighted_tail (fun i => a (N+i)) (fun i => w t (N+i)) _ hsum
      (fun _ _ hij => hm (Nat.add_le_add_left hij N)) (fun _ => hp _) M).trans
      (by simpa only [Nat.add_zero, one_mul] using
        mul_le_mul_of_nonneg_right ((hm (Nat.zero_le N)).trans hle) (show 0 ≤ 2*(ε/5) by positivity))
  have hFt : |F t - prefixSum (fun i => w t i * a i) N| ≤ 2*(ε/5) := by
    apply le_of_tendsto ((hF.sub_const _).abs)
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [Nat.add_sub_of_le hn] using htail (n-N)
  rw [Real.dist_eq] at hx ⊢
  have hN' := hN N le_rfl
  rw [Real.dist_eq] at hN'
  calc |F t-A| ≤ |F t-prefixSum (fun i => w t i*a i) N| + |prefixSum (fun i => w t i*a i) N-A| := abs_sub_le _ _ _
       _ ≤ 2*(ε/5) + (|prefixSum (fun i => w t i*a i) N - prefixSum a N| + |prefixSum a N-A|) :=
           add_le_add hFt (abs_sub_le _ _ _)
       _ < ε := by linarith


private theorem weighted_term (b : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    ((n:ℝ)+1) ^ (1-s) * (b (n+1)/((n:ℝ)+1)) = b (n+1) / ((n:ℝ)+1)^s := by
  have h : (0:ℝ) < (n:ℝ)+1 := by positivity
  rw [Real.rpow_sub h, Real.rpow_one]
  field_simp
  ring

private theorem absolute {b : ℕ → ℝ} (hb : ∀ n, |b n| ≤ 1) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => b (n+1) / ((n:ℝ)+1)^s) := by
  have h : Summable (fun n : ℕ => 1/((n:ℝ)+1)^s) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.mpr hs)
  apply Summable.of_norm_bounded _ h
  intro n
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)^s)]
  exact div_le_div_of_nonneg_right (hb _) (by positivity)

/-- The right-hand limit at one of the standard complex L-series of bounded real
coefficients is the ordered value at one, even if the series at one is conditional. -/
theorem tendsto_LSeries_of_ordered {b : ℕ → ℝ} {A : ℝ} (hb : ∀ n, |b n| ≤ 1)
    (hA : Tendsto (fun N : ℕ => ∑ n ∈ range N, b (n+1)/((n:ℝ)+1)) atTop (𝓝 A)) :
    Tendsto (fun s : ℝ => LSeries (fun n => (b n : ℂ)) (s : ℂ)) (𝓝[>] 1) (𝓝 (A : ℂ)) := by
  let a := fun n : ℕ => b (n+1)/((n:ℝ)+1)
  let w := fun (s : ℝ) (n : ℕ) => ((n:ℝ)+1)^(1-s)
  let F := fun s : ℝ => ∑' n : ℕ, b (n+1) / ((n:ℝ)+1)^s
  have hW (n : ℕ) : Tendsto (fun s => w s n) (𝓝[>] (1:ℝ)) (𝓝 1) := by
    have h : Continuous (fun s : ℝ => ((n:ℝ)+1)^(1-s)) := (Real.continuous_const_rpow (a := (n:ℝ)+1) (by positivity)).comp (continuous_const.sub continuous_id)
    simpa [w] using (h.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have hwm : ∀ᶠ s in 𝓝[>] (1:ℝ), Antitone (w s) ∧ (∀ n, 0 ≤ w s n) ∧ w s 0 ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1 < s := hs
    refine ⟨fun i j hij => Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      (by linarith), fun n => Real.rpow_nonneg (by positivity) _, ?_⟩
    simp [w]
  have hF : ∀ᶠ s in 𝓝[>] (1:ℝ), Tendsto (prefixSum (fun n => w s n*a n)) atTop (𝓝 (F s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsum := (absolute hb (show 1 < s from hs)).hasSum.tendsto_sum_nat
    simpa only [w,a,F,prefixSum,weighted_term] using hsum
  have htotal := tendsto_weighted a w hA hW hwm hF
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp htotal
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have habs : Summable (LSeries.term (fun n => (b n : ℂ)) (s : ℂ)) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by simpa [Real.norm_eq_abs] using hb n)
      (show 1 < s from hs)
  change (F s : ℂ) = ∑' n, LSeries.term (fun n => (b n : ℂ)) (s : ℂ) n
  rw [habs.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  dsimp only [F]
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero _), Complex.ofReal_div,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

end QuadraticMertens.Ordered

namespace QuadraticMertens.Character

private theorem limit_for_period (D : ℕ) (χ : DirichletCharacter ℂ D) (A : ℝ)
    (hχ : ∀ n : ℕ, χ (n : ZMod D) = (characterInt D n : ℂ))
    (hA : Tendsto (fun N : ℕ => ∑ n ∈ range N, (characterInt D (n+1) : ℝ)/((n:ℝ)+1)) atTop (𝓝 A)) :
    Tendsto (fun s : ℝ => LSeries (fun n : ℕ => χ (n : ZMod D)) (s : ℂ)) (𝓝[>] 1) (𝓝 (A : ℂ)) := by
  have hb (n : ℕ) : |(characterInt D n : ℝ)| ≤ 1 := by
    unfold characterInt
    split_ifs <;> norm_num
  simpa only [hχ,Complex.ofReal_intCast] using Ordered.tendsto_LSeries_of_ordered hb hA

theorem five_LSeries_limit :
    Tendsto (fun s : ℝ => LSeries (fun n : ℕ => chi5 (n : ZMod 5)) (s : ℂ))
      (𝓝[>] 1) (𝓝 (kappa5 : ℂ)) :=
  limit_for_period 5 chi5 kappa5 chi5_nat five_character_value

theorem thirteen_LSeries_limit :
    Tendsto (fun s : ℝ => LSeries (fun n : ℕ => chi13 (n : ZMod 13)) (s : ℂ))
      (𝓝[>] 1) (𝓝 (kappa13 : ℂ)) :=
  limit_for_period 13 chi13 kappa13 chi13_nat thirteen_character_value

end QuadraticMertens.Character
