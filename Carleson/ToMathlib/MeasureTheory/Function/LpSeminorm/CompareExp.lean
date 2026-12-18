module

public import Carleson.ToMathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/- This file upgrades Hölder's inequality to use enorm. -/

--Upstreaming status: ready

public section

open ENNReal

namespace MeasureTheory

section Bilinear

variable {α E F G : Type*} {m : MeasurableSpace α}
  [TopologicalSpace E] [ENormedAddCommMonoid E] [TopologicalSpace F] [ENormedAddCommMonoid F]
  [TopologicalSpace G] [ENormedAddCommMonoid G] {μ : Measure α}

open NNReal in
theorem MemLp.of_bilin' {p q r : ℝ≥0∞} {f : α → E} {g : α → F} (b : E → F → G) (c : ℝ≥0)
    (hf : MemLp f p μ) (hg : MemLp g q μ)
    (h : AEStronglyMeasurable (fun x ↦ b (f x) (g x)) μ)
    (hb : ∀ᵐ (x : α) ∂μ, ‖b (f x) (g x)‖ₑ ≤ c * ‖f x‖ₑ * ‖g x‖ₑ)
    [hpqr : HolderTriple p q r] :
    MemLp (fun x ↦ b (f x) (g x)) r μ := by
  rcases ne_or_eq r 0 with hr | rfl
  · rw [memLp_iff_eLpNorm_of_ne_zero hr]
    apply (eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm b c (fun _ _ ↦ h) hf.aestronglyMeasurable
      hg.aestronglyMeasurable hb (p := p) (q := q)).trans_lt
    finiteness [hf, hg]
  rcases HolderTriple.zero_iff.1 hpqr with rfl | rfl
  · refine (inhmgELpNorm_zero_mono_eNorm_ae h ?_).trans_lt hf
    filter_upwards [hb] with x hx hfx
    simpa [hfx] using hx
  · refine (inhmgELpNorm_zero_mono_eNorm_ae h ?_).trans_lt hg
    filter_upwards [hb] with x hx hgx
    simpa [hgx] using hx

end Bilinear

section Prod

variable {ι α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {f : ι → α → ℝ≥0∞}
  {p : ι → ℝ≥0∞} {s : Finset ι}

open Finset in
theorem eLpNorm_prod_le_ennreal {r : ℝ≥0∞} (hpr : ∑ i ∈ s, (p i)⁻¹ = r⁻¹) (hr : 0 < r) :
    eLpNorm (∏ i ∈ s, f i) r μ ≤ ∏ i ∈ s, eLpNorm (f i) (p i) μ := by
  induction s using cons_induction generalizing r with
  | empty =>
    simp [ENNReal.inv_eq_zero.mp hpr.symm, aestronglyMeasurable_one, eLpNormEssSup_le_of_ae_eNorm_bound]
  | cons i s hi ih =>
    simp only [sum_cons, prod_cons] at hpr ⊢
    have : HolderTriple (p i) (∑ j ∈ s, (p j)⁻¹)⁻¹ r := ⟨by simp [hpr]⟩
    grw [← ih (inv_inv _).symm (hr.trans_le (HolderTriple.le _ (p i) r))]
    exact eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos hr

end Prod

end MeasureTheory
