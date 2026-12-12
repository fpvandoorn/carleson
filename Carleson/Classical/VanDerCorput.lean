module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

/- This file formalizes section 11.4 (The proof of the van der Corput Lemma) from the paper. -/

noncomputable section

open scoped Real NNReal
open Complex MeasureTheory Set Bornology

lemma ContinuousOn.intervalIntegrable_Ioo_of_bound
    {a b : ℝ} {C : ℝ} {f : ℝ → ℂ} (hf : ContinuousOn f (Ioo a b))
    (hab : a ≤ b) (h'f : ∀ x ∈ Ioo a b, ‖f x‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine ⟨hf.aestronglyMeasurable measurableSet_Ioo, ?_⟩
  apply HasFiniteIntegral.restrict_of_bounded (by simp) (C := C)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] using h'f

lemma intervalIntegrable_continuous_mul_lipschitzOnWith
    {a b : ℝ} {K : ℝ≥0} {f g : ℝ → ℂ} (hab : a ≤ b) (hf : Continuous f)
    (hg : LipschitzOnWith K g (Set.Ioo a b)) :
    IntervalIntegrable (fun x ↦ f x * g x) volume a b := by
  rcases hab.eq_or_lt with rfl | h'ab
  · simp
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ f '' (Icc a b), ‖x‖ ≤ C :=
    IsBounded.exists_norm_le (isCompact_Icc.image_of_continuousOn hf.continuousOn).isBounded
  obtain ⟨D, hD⟩ : ∃ D, ∀ x ∈ Ioo a b, ‖g x‖ ≤ D := by
    let x₀ := (a + b) / 2
    have h₀ : x₀ ∈ Ioo a b := by simp only [x₀]; exact ⟨by linarith, by linarith⟩
    refine ⟨‖g x₀‖ + K * ((b - a) / 2), fun y hy ↦ ?_⟩
    calc ‖g y‖ = ‖g x₀ + (g y - g x₀)‖ := by congr; abel
    _ ≤ ‖g x₀‖ + ‖g y - g x₀‖ := norm_add_le _ _
    _ ≤ ‖g x₀‖ + K * ‖y - x₀‖ := by gcongr; apply hg.norm_sub_le hy h₀
    _ ≤ ‖g x₀‖ + K * ((b - a) / 2) := by
      gcongr
      rw [Real.Ioo_eq_ball] at hy
      simp only [Metric.mem_ball, dist_eq_norm] at hy
      exact hy.le
  apply (hf.continuousOn.fun_mul hg.continuousOn).intervalIntegrable_Ioo_of_bound hab
    (C := C * D) (fun x hx ↦ ?_)
  rw [norm_mul, mul_comm, mul_comm C]
  gcongr
  · apply (norm_nonneg _).trans (hD x hx)
  · apply hD x hx
  · apply hC
    apply mem_image_of_mem
    exact Ioo_subset_Icc_self hx

lemma van_der_Corput {a b : ℝ} (hab : a ≤ b) {n : ℤ} {φ : ℝ → ℂ} {B K : ℝ≥0}
    (h1 : LipschitzOnWith K φ (Ioo a b)) (h2 : ∀ x ∈ Ioo a b, ‖φ x‖ ≤ B) :
    ‖∫ x in a..b, exp (I * n * x) * φ x‖ ≤
     2 * π * (b - a) * (B + K * (b - a) / 2) * (1 + |n| * (b - a))⁻¹ := by
  wlog! n_nonneg : 0 ≤ n generalizing n φ
  · /- We could do calculations analogous to those below. Instead, we apply the nonnegative
    case to the complex conjugate. -/
    calc ‖∫ x in a..b, cexp (I * n * x) * φ x‖
      _ = ‖∫ x in a..b, cexp (I * ↑(-n) * x) * (starRingEnd ℂ ∘ φ) x‖ := by
        rw [← RCLike.norm_conj, ← intervalIntegral.intervalIntegral_conj]
        simp [← exp_conj]
      _ ≤ 2 * π * (b - a) * (B + K * (b - a) / 2) * (1 + |-n| * (b - a))⁻¹ := by
        apply this
        · simpa using Complex.isometry_conj.lipschitzWith.comp_lipschitzOnWith h1
        · simpa using h2
        · omega
      _ = _ := by rw [abs_neg]
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  /- Case distinction: if n * (b - a) < π (this includes n = 0), the trivial bound suffices.
  Otherwise π / n ≤ b - a, so the integrals below can be split at a + π / n and b - π / n. -/
  by_cases! h : n * (b - a) < π
  · have : 1 + |n| * (b - a) ≤ 2 * π := by
      push_cast [abs_of_nonneg n_nonneg]
      linarith [Real.two_le_pi]
    calc _
      _ = ‖∫ x in Ioo a b, exp (I * n * x) * φ x‖ := by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      _ ≤ B * volume.real (Ioo a b) := by
        refine norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun x hx ↦ ?_
        simpa [norm_exp] using h2 x hx
      _ = 2 * π * (b - a) * B * (2 * π)⁻¹ := by
        rw [Real.volume_real_Ioo_of_le hab]
        field_simp
      _ ≤ 2 * π * (b - a) * (B + K * (b - a) / 2) * (1 + |n| * (b - a))⁻¹ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  have n_pos : 0 < n := by exact_mod_cast pos_of_mul_pos_left (Real.pi_pos.trans_le h) hba
  have h' : π / n ≤ b - a := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have pi_div_n_pos : 0 < π / n := by positivity
  calc _
    _ = 1 / 2 * ‖(∫ x in a..b, exp (I * n * x) * φ x)
          - ∫ x in a..b, exp (I * n * (x + π / n)) * φ x‖ := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast n_pos.ne'
      have exp_shift (x : ℝ) : exp (I * n * (x + π / n)) = -exp (I * n * x) := by
        rw [mul_add, exp_add, show I * n * (π / n) = π * I by field_simp, exp_pi_mul_I, mul_neg_one]
      simp [exp_shift, intervalIntegral.integral_neg, ← two_mul]
    _ = 1 / 2 * ‖(∫ x in a..(a + π / n), exp (I * n * x) * φ x)
          + (∫ x in (a + π / n)..b, exp (I * n * x) * φ x)
          - ((∫ x in a..(b - π / n), exp (I * n * (x + π / n)) * φ x)
          + ∫ x in (b - π / n)..b, exp (I * n * (x + π / n)) * φ x)‖ := by
      rw [intervalIntegral.integral_add_adjacent_intervals,
        intervalIntegral.integral_add_adjacent_intervals]
      all_goals
        exact intervalIntegrable_continuous_mul_lipschitzOnWith (by linarith) (by fun_prop)
          (h1.mono (Ioo_subset_Ioo (by linarith) (by linarith)))
    _ = 1 / 2 * ‖(∫ x in a..(a + π / n), exp (I * n * x) * φ x)
          + (∫ x in (a + π / n)..b, exp (I * n * x) * (φ x - φ (x - π / n)))
          - ∫ x in (b - π / n)..b, exp (I * n * (x + π / n)) * φ x‖ := by
      have h_shift : ∫ x in (a + π / n)..b, exp (I * n * x) * φ (x - π / n) =
          ∫ x in a..(b - π / n), exp (I * n * (x + π / n)) * φ x := by
        simpa using intervalIntegral.integral_comp_sub_right
          (fun x ↦ exp (I * n * (x + π / n)) * φ x) (π / n) (a := a + π / n) (b := b)
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub, h_shift]
      · congr 2
        ring
      · exact intervalIntegrable_continuous_mul_lipschitzOnWith (by linarith) (by fun_prop)
          (h1.mono (Ioo_subset_Ioo (by linarith) le_rfl))
      · have : IntervalIntegrable (fun x ↦ exp (I * n * (x + π / n)) * φ x) volume a (b - π / n) :=
          intervalIntegrable_continuous_mul_lipschitzOnWith (by linarith) (by fun_prop)
            (h1.mono (Ioo_subset_Ioo le_rfl (by linarith)))
        simpa using this.comp_sub_right (π / n)
    _ ≤ 1 / 2 * (‖∫ x in a..(a + π / n), exp (I * n * x) * φ x‖
          + ‖∫ x in (a + π / n)..b, exp (I * n * x) * (φ x - φ (x - π / n))‖
          + ‖∫ x in (b - π / n)..b, exp (I * n * (x + π / n)) * φ x‖) := by
      grw [norm_sub_le, norm_add_le]
    _ ≤ 1 / 2 * (B * volume.real (Ioo a (a + π / n))
          + K * (π / n) * volume.real (Ioo (a + π / n) b)
          + B * volume.real (Ioo (b - π / n) b)) := by
      gcongr
      all_goals
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
        refine norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun x hx ↦ ?_
      · simpa [norm_exp] using h2 x (by grind)
      · have hy : x - π / n ∈ Ioo a b := by grind
        grw [norm_mul, h1.norm_sub_le (by grind) hy]
        simp [norm_exp, Real.norm_of_nonneg pi_div_n_pos.le]
      · simpa [norm_exp] using h2 x (by grind)
    _ = π / n * (B + K * (b - (a + π / n)) / 2) := by
      rw [Real.volume_real_Ioo_of_le, Real.volume_real_Ioo_of_le, Real.volume_real_Ioo_of_le]
      · ring
      all_goals linarith
    _ ≤ π / n * (B + K * (b - a) / 2) := by
      gcongr
      linarith
    _ ≤ 2 * π * (b - a) / (1 + |n| * (b - a)) * (B + K * (b - a) / 2) := by
      gcongr ?_ * _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast [abs_of_pos n_pos]
      nlinarith [Real.two_le_pi]
    _ = 2 * π * (b - a) * (B + K * (b - a) / 2) * (1 + |n| * (b - a))⁻¹ := by ring
