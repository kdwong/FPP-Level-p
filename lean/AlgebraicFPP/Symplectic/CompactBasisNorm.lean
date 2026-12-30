import AlgebraicFPP.CompactPair

/-! The dual Killing norm for an orthogonal imaginary basis of a compact Cartan. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.CompactWeightData

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] {P : CartanPair A g}
  (D : CompactWeightData P)
  {I : Type} [Fintype I] [DecidableEq I] (B : Basis I ℂ D.h)

local notation "L" => ℂ ⊗[ℝ] g
local notation "K" => killingForm ℂ (ℂ ⊗[ℝ] g)

private theorem killing_imaginary (i : I) (Y : P.kReal)
    (hy : (B i).val.val = Complex.I ⊗ₜ[ℝ] (Y : g)) :
    ∃ c : ℝ, 0 < c ∧ K (B i).val.val (B i).val.val = (c : ℂ) := by
  have hn : (Y : g) ≠ 0 := by
    intro h
    apply B.ne_zero i
    exact Subtype.ext (Subtype.ext (hy.trans (by rw [h,TensorProduct.tmul_zero] <;> rfl)))
  have hp := P.isCartan.2 Y.val hn
  change 0 < -killingForm ℝ g Y.val (P.theta Y.val) at hp
  rw [(mem_fixedLieSubalgebra _ _).mp Y.property] at hp
  refine ⟨_,hp,?_⟩
  have hK : K = (killingForm ℝ g).baseChange ℂ := LieModule.traceForm_baseChange ℝ g g ℂ
  rw [hy,hK,LinearMap.BilinForm.baseChange_tmul]
  simp [Complex.real_smul,Complex.I_mul_I]

private theorem conjugate_sum (e : D.h →ₗ[ℂ] (L))
    (h : ∀ i, complexificationConjugation g (e (B i)) = -e (B i)) (x : I → ℂ) :
    complexificationConjugation g (e (∑ i, x i • B i)) =
      e (∑ i, (-conj (x i)) • B i) := by
  simp only [map_sum, map_smul, complexificationConjugation_smul, h, neg_smul, smul_neg, map_neg]

/-- Suppose the basis is imaginary compact, its vectors are mutually
orthogonal for the ambient Killing form and they have the same length.
The Euclidean norm in the dual coordinates is a positive multiple of the
dual Killing norm, also in rank zero. -/
theorem hasKillingNorm_of_orthogonal_basis
    (him : ∀ i, ∃ Y : P.kReal, (B i).val.val = Complex.I ⊗ₜ[ℝ] (Y : g))
    (hort : ∀ i j k, K (B i).val.val (B j).val.val =
      if i = j then K (B k).val.val (B k).val.val else 0)
    (hnorm : ∀ μ : Dual ℂ D.h,
      D.weightForm μ μ = (∑ i, conj (μ (B i)) * μ (B i)).re) :
    D.HasKillingNorm := by
  let e : D.h →ₗ[ℂ] (L) :=
    { toFun := fun x ↦ x.val.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have he (i : I) : complexificationConjugation g (e (B i)) = -e (B i) := by
    obtain ⟨Y,hy⟩ := him i
    change complexificationConjugation g (B i).val.val = -(B i).val.val
    rw [hy,complexificationConjugation_tmul,Complex.conj_I,TensorProduct.neg_tmul]
  constructor
  · intro H
    refine ⟨∑ i, -conj (B.repr H i) • B i,?_⟩
    have hc := conjugate_sum D B e he (fun i ↦ B.repr H i)
    rw [B.sum_repr] at hc
    exact hc.symm
  obtain ⟨c,hc,hK⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i j,
      K (e (B i)) (e (B j)) = if i = j then (c : ℂ) else 0 := by
    cases isEmpty_or_nonempty I with
    | inl h => exact ⟨1,one_pos,fun i ↦ (h.false i).elim⟩
    | inr h =>
      obtain ⟨k⟩ := h
      obtain ⟨Y,hy⟩ := him k
      obtain ⟨c,hc,hk⟩ := killing_imaginary D B k Y hy
      exact ⟨c,hc,fun i j ↦ (hort i j k).trans (by rw [hk])⟩
  refine ⟨c,hc,?_⟩
  intro μ
  let x := fun i ↦ μ (B i) / (c : ℂ)
  let H := ∑ i, x i • B i
  have hc' := Complex.ofReal_ne_zero.mpr hc.ne'
  have hr (T : D.h) : μ T = K (e H) (e T) := by
    have heq : μ = (K (e H)).comp e := by
      apply B.ext
      intro j
      simp only [H,LinearMap.comp_apply,map_sum,map_smul,LinearMap.sum_apply,
        LinearMap.smul_apply,smul_eq_mul,hK]
      simp [x,div_mul_cancel₀ _ hc']
    exact LinearMap.congr_fun heq T
  refine ⟨H,hr,?_⟩
  change D.weightForm μ μ = -c * (K (e H) (complexificationConjugation g (e H))).re
  rw [hnorm,show complexificationConjugation g (e H) = _ from conjugate_sum D B e he x,
    ← hr,map_sum,Complex.re_sum,Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hr' (z : ℂ) : -c * z.re = (((-c : ℝ) : ℂ) * z).re := by
    simp [Complex.mul_re]
  rw [map_smul,smul_eq_mul,hr']
  apply congrArg Complex.re
  simp only [x,map_div₀,Complex.conj_ofReal,Complex.ofReal_neg]
  field_simp
  <;> ring

end ClassicalFPP.CompactWeightData
