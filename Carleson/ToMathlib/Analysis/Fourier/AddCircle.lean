module

public import Carleson.ToMathlib.Topology.Instances.AddCircle.Defs

public section

set_option backward.isDefEq.respectTransparency.types false in
theorem fourier_comp_equivAddCircle {p q : ℝ} [hp : Fact (0 < p)] [hq : Fact (0 < q)]
  {x : AddCircle p} {n : ℤ} :
    AddCircle.fourier n (AddCircle.equivAddCircle p q hp.out.ne' hq.out.ne' x) = AddCircle.fourier n x := by
  simp only [AddCircle.fourier_apply, SetLike.coe_eq_coe]
  rw [AddCircle.toCircle_zsmul, AddCircle.toCircle_zsmul]
  congr 1
  rw [AddCircle.equivAddCircle_eq]
  have : ↑↑((AddCircle.equivIco p 0) x) = x := AddCircle.coe_equivIco
  nth_rw 2 [← this]
  rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk]
  congr 1
  field [hq.out.ne']

theorem fourierCoeff_comp_equivAddCircle {p q : ℝ} [hp : Fact (0 < p)] [hq : Fact (0 < q)]
  {f : AddCircle q → ℂ} {n : ℤ} :
    AddCircle.fourierCoeff (fun x ↦ f ((AddCircle.equivAddCircle p q hp.out.ne' hq.out.ne') x)) n
      = AddCircle.fourierCoeff f n := by
  unfold AddCircle.fourierCoeff
  simp only [smul_eq_mul]
  simp_rw [← @fourier_comp_equivAddCircle p q, ← Pi.mul_apply]
  apply AddCircle.measurePreserving_equivAddCircle.integral_comp
    (AddCircle.homeomorphAddCircle _ _ _ _).measurableEmbedding
