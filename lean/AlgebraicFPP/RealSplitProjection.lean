import AlgebraicFPP.OrdinaryTangentSum
import ClassicalFPP.ParabolicConjugation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces

/-! Reality of the orthogonal projection to the split Cartan algebra. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta
local notation "σ" => complexificationConjugation g₀

private theorem conjugate_mem_cartan {x : g} (hx : x ∈ G.cartan) : (σ) x ∈ G.cartan := by
  rw [G.cartan_eq] at hx ⊢
  refine ⟨Q.conjugation_mem_levi hx.1, ?_⟩
  have hx' : ⁅(1 : ℂ) ⊗ₜ[ℝ] G.realSplit, x⁆ = 0 := hx.2
  have h := congrArg (σ) hx'
  rw [(σ).map_lie, complexificationConjugation_tmul, map_one, map_zero] at h
  exact h

private theorem imaginary_part_in_split (Z : G.splitSpace) :
    let V := complexificationPart Complex.imLm Z.val.val
    P.theta V = -V ∧ ∃ W : G.splitSpace, W.val.val = (1 : ℂ) ⊗ₜ[ℝ] V := by
  intro V
  let U := complexificationPart Complex.reLm Z.val.val
  have hd : Z.val.val = (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V :=
    complexification_eq_parts _
  have hθ : (θ) Z.val.val = -Z.val.val := by
    have h := Module.End.mem_eigenspace_iff.mp Z.property
    change G.thetaCartan Z.val = (-1 : ℂ) • Z.val at h
    rw [← G.theta_include, h, neg_one_smul]
    rfl
  have hv : P.theta V = -V := by
    have h := congrArg (complexificationPart Complex.imLm) hθ
    change complexificationPart Complex.imLm
      (P.theta.toLinearEquiv.toLinearMap.baseChange ℂ Z.val.val) = _ at h
    rw [complexificationPart_baseChange, map_neg] at h
    exact h
  have hV : (1 : ℂ) ⊗ₜ[ℝ] V ∈ G.cartan := by
    have he : (-Complex.I / 2 : ℂ) • (Z.val.val - (σ) Z.val.val) =
        (1 : ℂ) ⊗ₜ[ℝ] V := by
      rw [hd, map_add, complexificationConjugation_tmul, map_one,
        complexificationConjugation_tmul, Complex.conj_I, add_sub_add_left_eq_sub,
        ← TensorProduct.sub_tmul, TensorProduct.smul_tmul', smul_eq_mul]
      have hI : -Complex.I / 2 * (Complex.I - -Complex.I) = 1 := by
        linear_combination -Complex.I_sq
      rw [hI]
    rw [← he]
    exact G.cartan.smul_mem _ (G.cartan.sub_mem Z.val.property
      (conjugate_mem_cartan (G := G) Z.val.property))
  let H : G.cartan := ⟨(1 : ℂ) ⊗ₜ[ℝ] V, hV⟩
  refine ⟨hv, ⟨H, Module.End.mem_eigenspace_iff.mpr ?_⟩, rfl⟩
  change G.thetaCartan H = (-1 : ℂ) • H
  rw [neg_one_smul]
  apply Subtype.ext
  rw [G.theta_include]
  change (θ) ((1 : ℂ) ⊗ₜ[ℝ] V) = -((1 : ℂ) ⊗ₜ[ℝ] V)
  rw [complexificationLieEquiv_tmul, hv, TensorProduct.tmul_neg]

/-- The orthogonal projection of any real tangent vector onto the
split part of the common Cartan subalgebra is real. -/
theorem splitProjection_real (X : g₀) :
    ∃ Y : g₀, (J.splitProjection ((1 : ℂ) ⊗ₜ[ℝ] X)).val.val = (1 : ℂ) ⊗ₜ[ℝ] Y := by
  let Z := J.splitProjection ((1 : ℂ) ⊗ₜ[ℝ] X)
  let U := complexificationPart Complex.reLm Z.val.val
  let V := complexificationPart Complex.imLm Z.val.val
  have hdecomp : Z.val.val = (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V :=
    complexification_eq_parts _
  obtain ⟨hVθ, W, hW⟩ := imaginary_part_in_split (G := G) Z
  change P.theta V = -V at hVθ
  have hpair := J.splitProjection_orthogonal ((1 : ℂ) ⊗ₜ[ℝ] X) W
  change killingForm ℂ g ((1 : ℂ) ⊗ₜ[ℝ] X) W.val.val =
    killingForm ℂ g Z.val.val W.val.val at hpair
  change W.val.val = (1 : ℂ) ⊗ₜ[ℝ] V at hW
  rw [hW] at hpair
  have hK : killingForm ℂ g = (killingForm ℝ g₀).baseChange ℂ :=
    LieModule.traceForm_baseChange ℝ g₀ g₀ ℂ
  rw [hdecomp, hK, map_add, LinearMap.add_apply] at hpair
  have hVV := congrArg Complex.im hpair
  simp only [LinearMap.BilinForm.baseChange_tmul, Complex.real_smul, mul_one, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    mul_zero, zero_add, add_zero] at hVV
  have hV : V = 0 := by
    by_contra hne
    have hp := P.isCartan.2 V hne
    change 0 < -killingForm ℝ g₀ V (P.theta V) at hp
    change 0 = killingForm ℝ g₀ V V at hVV
    rw [hVθ, map_neg, neg_neg, ← hVV] at hp
    exact (lt_irrefl 0) hp
  refine ⟨U, ?_⟩
  change Z.val.val = _
  rw [hdecomp, hV, TensorProduct.tmul_zero, add_zero]

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
