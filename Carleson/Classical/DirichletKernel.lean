/- This file contains definitions and lemmas regarding the Dirichlet kernel. -/
module

public import Carleson.Classical.Basic

@[expose] public section

open scoped Real
open Finset Complex MeasureTheory

noncomputable section

def dirichletKernel (N : ℕ) : ℝ → ℂ :=
  fun x ↦ ∑ n ∈ Icc (-Int.ofNat N) N, AddCircle.fourier n (x : AddCircle (2 * π))

def dirichletKernel' (N : ℕ) : ℝ → ℂ :=
  fun x ↦ (exp (I * N * x) / (1 - exp (-I * x)) + exp (-I * N * x) / (1 - exp (I * x)))

variable {N : ℕ}

@[fun_prop]
lemma continuous_dirichletKernel : Continuous (dirichletKernel N) := by
  change Continuous (fun x ↦ dirichletKernel N x)
  simp only [dirichletKernel]
  fun_prop

lemma dirichletKernel_periodic : Function.Periodic (dirichletKernel N) (2 * π) := by
  intro x
  simp only [dirichletKernel, Int.ofNat_eq_natCast, AddSubgroup.mem_zmultiples,
    QuotientAddGroup.mk_add_of_mem, AddCircle.fourier_apply, AddCircle.fourier_coe_apply', ofReal_mul, ofReal_ofNat]

lemma dirichletKernel'_periodic : Function.Periodic (dirichletKernel' N) (2 * π) := by
  intro x
  simp_rw [dirichletKernel']
  push_cast
  congr 2
  · rw [mul_add, exp_add]
    conv => rhs; rw [← mul_one (cexp _)]
    congr 1
    convert exp_int_mul_two_pi_mul_I N using 2
    norm_cast
    simp
    ring
  · congr 1
    rw [mul_add, exp_add]
    conv => rhs; rw [← mul_one (cexp _)]
    congr
    convert exp_int_mul_two_pi_mul_I (-1) using 2
    ring
  · rw [mul_add, exp_add]
    conv => rhs; rw [← mul_one (cexp _)]
    congr
    convert exp_int_mul_two_pi_mul_I (-(N : ℤ)) using 2
    simp
    ring
  · congr 1
    rw [mul_add, exp_add]
    conv => rhs; rw [← mul_one (cexp _)]
    congr
    convert exp_int_mul_two_pi_mul_I 1 using 2
    ring

@[fun_prop]
lemma dirichletKernel'_measurable : Measurable (dirichletKernel' N) := by
  apply Measurable.add <;> fun_prop

/-- Second part of Lemma 11.1.8 (Dirichlet kernel) from the paper. -/
lemma dirichletKernel_eq {x : ℝ} (h : cexp (I * x) ≠ 1) :
    dirichletKernel N x = dirichletKernel' N x := by
  have : (cexp (1 / 2 * I * x) - cexp (-1 / 2 * I * x)) * dirichletKernel N x
      = cexp ((N + 1 / 2) * I * x) - cexp (-(N + 1 / 2) * I * x) := by
    calc (cexp (1 / 2 * I * x) - cexp (-1 / 2 * I * x)) * dirichletKernel N x
      _ = ∑ n ∈ Icc (-(N : ℤ)) N, (cexp ((n + 1 / 2) * I * ↑x) - cexp ((n - 1 / 2) * I * ↑x)) := by
        rw [dirichletKernel, mul_sum]
        congr 1 with n
        simp [sub_mul, ← exp_add, ← exp_add]
        congr 2 <;>
        · ring_nf
          congr 1
          rw [mul_assoc, mul_assoc]
          congr
          rw_mod_cast [← mul_assoc, mul_comm, ← mul_assoc, inv_mul_cancel₀, one_mul]
          exact Real.pi_pos.ne.symm
      _ = ∑ n ∈ Icc (-(N : ℤ)) N, cexp ((n + 1 / 2) * I * ↑x)
          - ∑ n ∈ Icc (-(N : ℤ)) N, cexp ((n - 1 / 2) * I * ↑x) := by
        rw [sum_sub_distrib]
      _ = cexp ((N + 1 / 2) * I * x) - cexp (-(N + 1 / 2) * I * x) := by
        rw [← sum_Ico_add_eq_sum_Icc, ← sum_Ioc_add_eq_sum_Icc, add_sub_add_comm,
          ← zero_add (cexp ((N + 1 / 2) * I * ↑x) - cexp (-(N + 1 / 2) * I * ↑x))]
        · congr 2
          · rw [sub_eq_zero]
            conv => lhs; rw [← Int.add_sub_cancel (-(N : ℤ)) 1, sub_eq_add_neg,
              ← Int.add_sub_cancel (Nat.cast N) 1, sub_eq_add_neg, ← sum_Ico_add']
            congr 2 with n
            · rw [mem_Ico, mem_Ioc, Int.lt_iff_add_one_le, add_le_add_iff_right,
              ← mem_Icc, Int.lt_iff_add_one_le, ← mem_Icc]
              simp
            · simp only [Int.reduceNeg, Int.cast_add, Int.cast_neg, Int.cast_one, one_div, add_assoc,
                sub_eq_add_neg]
              norm_num
          · rw [neg_add_rev, add_comm, Int.cast_neg, sub_eq_add_neg]
            norm_cast
        all_goals simp
  have h' : (cexp (1 / 2 * I * x) - cexp (-1 / 2 * I * x)) ≠ 0 := by
    contrapose h
    rw [sub_eq_zero] at h
    calc cexp (I * ↑x)
      _ = cexp (1 / 2 * I * ↑x) * cexp (1 / 2 * I * ↑x) := by
        rw [← exp_add, mul_assoc, ← mul_add]
        ring_nf
      _ = cexp (1 / 2 * I * ↑x) * cexp (-1 / 2 * I * ↑x) := by congr 2
      _ = 1 := by
        rw [← exp_add]
        ring_nf
        exact exp_zero
  rw [dirichletKernel']
  apply mul_left_cancel₀ h'
  rw [this, mul_add, sub_eq_add_neg]
  congr
  · rw [mul_div]
    apply eq_div_of_mul_eq
    · contrapose h
      rwa [sub_eq_zero, neg_mul, exp_neg, eq_comm, inv_eq_one] at h
    ring_nf
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 2 <;> ring
  · rw [mul_div]
    apply eq_div_of_mul_eq (sub_ne_zero_of_ne h.symm)
    ring_nf
    rw [← exp_add, ← exp_add, ← exp_add, neg_add_eq_sub]
    congr 2 <;> ring

lemma dirichletKernel'_eq_zero {x : ℝ} (h : cexp (I * x) = 1) : dirichletKernel' N x = 0 := by
  simp [dirichletKernel', exp_neg, h]

/- "a.e." version of previous lemma. -/
lemma dirichletKernel_eq_ae : ∀ᵐ (x : ℝ), dirichletKernel N x = dirichletKernel' N x := by
  have : {x | ¬dirichletKernel N x = dirichletKernel' N x} ⊆ Set.range (fun (n : ℤ) ↦ n * (2 * π)) := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    contrapose hx
    apply dirichletKernel_eq ?_
    simpa [← ofReal_injective.ne_iff, Complex.exp_eq_one_iff, mul_comm I, ← mul_assoc, eq_comm] using hx
  rw [ae_iff]
  apply measure_mono_null this
  apply (Set.countable_range _).measure_zero

section TwoPiPos

local instance : Fact (0 < 2 * π) where
  out := Real.two_pi_pos

lemma norm_dirichletKernel_le {x : ℝ} : ‖dirichletKernel N x‖ ≤ 2 * N + 1 := by
  rw [dirichletKernel]
  calc ‖∑ n ∈ Icc (-(N : ℤ)) N, (AddCircle.fourier n) ↑x‖
    _ ≤ ∑ n ∈ Icc (-(N : ℤ)) N, ‖(AddCircle.fourier n) ↑x‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc (-(N : ℤ)) N, 1 := by
      apply sum_le_sum
      exact fun n _ ↦ le_trans (ContinuousMap.norm_coe_le_norm (AddCircle.fourier n) x) (AddCircle.fourier_norm n).le
    _ = 2 * N + 1 := by
      rw_mod_cast [sum_const, Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul, mul_one,
        Int.toNat_natCast]
      ring

end TwoPiPos

lemma norm_dirichletKernel'_le {x : ℝ} : ‖dirichletKernel' N x‖ ≤ 2 * N + 1 := by
  by_cases! h : cexp (I * x) ≠ 1
  · simp only [ne_eq, h, not_false_eq_true, ← dirichletKernel_eq]
    exact norm_dirichletKernel_le
  · rw [dirichletKernel'_eq_zero h, norm_zero]
    linarith

/-- First part of lemma 11.1.8 (Dirichlet kernel) from the blueprint. -/
lemma partialFourierSum_eq_conv_dirichletKernel {f : ℝ → ℂ} {x : ℝ}
    (h : IntervalIntegrable f volume 0 (2 * π)) :
    partialFourierSum N f x =
      (1 / (2 * π)) * ∫ (y : ℝ) in (0 : ℝ)..(2 * π), f y * dirichletKernel N (x - y) := by
  calc partialFourierSum N f x
    _ = ∑ n ∈ Icc (-(N : ℤ)) N, AddCircle.fourierCoeffOn Real.two_pi_pos f n * (AddCircle.fourier n) ↑x := by
      rw [partialFourierSum]
    _ = ∑ n ∈ Icc (-(N : ℤ)) N, (1 / (2 * π - 0)) • ((∫ (y : ℝ) in (0 : ℝ)..2 * π, (AddCircle.fourier (-n) ↑y • f y)) * (AddCircle.fourier n) ↑x) := by
      congr 1 with n
      rw [AddCircle.fourierCoeffOn_eq_integral, smul_mul_assoc]
    _ = (1 / (2 * π)) * ∑ n ∈ Icc (-(N : ℤ)) N, ((∫ (y : ℝ) in (0 : ℝ)..2 * π, (AddCircle.fourier (-n) ↑y • f y)) * (AddCircle.fourier n) ↑x) := by
      rw [show ∑ n ∈ Icc (-(N : ℤ)) ↑N, (1 / (2 * π - 0) : ℝ) • ((∫ (y : ℝ) in (0 : ℝ)..2 * π, (AddCircle.fourier (-n)) ↑y • f y) * (AddCircle.fourier n) ↑x) = (1 / (2 * π - 0) : ℝ) • ∑ n ∈ Icc (-(N : ℤ)) ↑N, ((∫ (y : ℝ) in (0 : ℝ)..2 * π, (AddCircle.fourier (-n)) ↑y • f y) * (AddCircle.fourier n) ↑x) from (Finset.smul_sum ..).symm]
      rw_mod_cast [real_smul, sub_zero]
    _ = (1 / (2 * π)) * ∑ n ∈ Icc (-(N : ℤ)) N, ((∫ (y : ℝ) in (0 : ℝ)..2 * π, (AddCircle.fourier (-n) ↑y • f y) * (AddCircle.fourier n) ↑x)) := by
      congr with n
      exact (intervalIntegral.integral_mul_const _ _).symm
    _ = (1 / (2 * π)) * ∫ (y : ℝ) in (0 : ℝ)..(2 * π), ∑ n ∈ Icc (-(N : ℤ)) N, (AddCircle.fourier (-n)) y • f y * (AddCircle.fourier n) x := by
      rw [← intervalIntegral.integral_finsetSum]
      exact fun _ _ ↦ IntervalIntegrable.mul_const
        (h.continuousOn_mul fourier_uniformContinuous.continuous.continuousOn) _
    _ = (1 / (2 * π)) * ∫ (y : ℝ) in (0 : ℝ)..(2 * π), f y * ∑ n ∈ Icc (-(N : ℤ)) N, (AddCircle.fourier (-n)) y * (AddCircle.fourier n) x := by
      congr with y
      rw [mul_sum]
      congr with n
      rw [smul_eq_mul]
      ring
    _ = (1 / (2 * π)) * ∫ (y : ℝ) in (0 : ℝ)..(2 * π), f y * dirichletKernel N (x - y) := by
      congr with y
      rw [dirichletKernel]
      congr with n
      rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, ←exp_add]
      congr
      simp
      field

lemma partialFourierSum_eq_conv_dirichletKernel' {f : ℝ → ℂ} {x : ℝ}
    (h : IntervalIntegrable f volume 0 (2 * π)) :
    partialFourierSum N f x =
      (1 / (2 * π)) * ∫ (y : ℝ) in (0 : ℝ)..(2 * π), f y * dirichletKernel' N (x - y) := by
  rw [partialFourierSum_eq_conv_dirichletKernel h]
  calc _
    _ = (1 / (2 * π)) * ∫ (y : ℝ) in (x - 2 * π)..(x - 0), f (x - y) * dirichletKernel N y := by
      congr 1
      rw [← intervalIntegral.integral_comp_sub_left]
      simp
    _ = (1 / (2 * π)) * ∫ (y : ℝ) in (x - 2 * π)..(x - 0), f (x - y) * dirichletKernel' N y := by
      congr 1
      apply intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict
        (ae_restrict_of_ae _))
      have : {a | ¬f (x - a) * dirichletKernel N a = f (x - a) * dirichletKernel' N a} ⊆ {a | ¬dirichletKernel N a = dirichletKernel' N a} := by
        simp_all
      apply measure_mono_null this dirichletKernel_eq_ae
    _ = (1 / (2 * π)) * ∫ (y : ℝ) in (0 : ℝ)..(2 * π), f y * dirichletKernel' N (x - y) := by
      congr 1
      rw [← intervalIntegral.integral_comp_sub_left]
      simp
