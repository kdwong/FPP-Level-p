import AlgebraicFPP.UnitaryCentralAxis
import AlgebraicFPP.UnitaryPrincipalAngular

/-! Evaluation of an arbitrary central block grading on the full principal series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- Every block-constant diagonal acts on the entire principal
series by a scalar. Its value can be read on the angular line. -/
theorem scalar_on_block_diagonal {Z : Representations.{0} Q.leviPair}
    (hZ : Q.IsPrincipalSeries Z) (X : Q.levi) (b : Fin d.length → ℂ)
    (he : C.lie X.val = diagonal (fun i ↦ b (d.coordinateBlock i))) :
    ∃ s : ℂ, ∀ v, Z.action X v = s • v := by
  choose Y hY hB hC using Q.central_axis
  have h : X = ∑ k, b k • Y k := by
    apply Subtype.ext
    apply C.lie.injective
    change C.lie X.val = C.lie (Q.levi.incl (∑ k, b k • Y k))
    rw [he,map_sum,map_sum]
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply]
    have hg (k) : C.lie (Q.levi.incl (Y k)) = diagonal (d.centralAxis k) := hY k
    simp only [map_smul,hg,Matrix.smul_apply,smul_eq_mul]
    by_cases e : i = j
    · subst j
      simp [UnitaryBlockDatum.centralAxis]
    simp [diagonal_apply_ne _ e]
  refine ⟨∑ k, b k * Q.inducingDifferential ⟨(Y k).val,hB k⟩,?_⟩
  intro v
  rw [h,map_sum,LinearMap.sum_apply,Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul,LinearMap.smul_apply,Q.scalar_on_series Z hZ (Y k) (hB k) (hC k),mul_smul]

theorem principal_central_grade (hd : d.IsValid)
    {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z)
    (H : AlgebraicGroupLieAlgebra ℂ B) (b : Fin d.length → ℂ)
    (he : C.lie (Q.ambientPair.inclusion H) = diagonal (fun i ↦ b (d.coordinateBlock i))) :
    ∀ v, Z.action (Q.leviPair.inclusion H) v =
      d.angularTrace 0 (diagonal (fun i ↦ b (d.coordinateBlock i))) • v := by
  let X := Q.leviPair.inclusion H
  have hX : C.lie X.val = diagonal (fun i ↦ b (d.coordinateBlock i)) :=
    (congrArg C.lie (DFunLike.congr_fun Q.levi_inclusion.1 H)).trans he
  obtain ⟨t,ht⟩ := Q.scalar_on_block_diagonal hZ X b hX
  obtain ⟨v,hv,hw⟩ := Q.principal_angular_line hd Z hZ
  obtain ⟨a,c,h⟩ := (UnitarySection.compact_iff _).mp ((Q.compact_levi X).mp ⟨H,rfl⟩)
  have e : t = d.angularTrace 0 (diagonal (fun i ↦ b (d.coordinateBlock i))) := by
    apply smul_left_injective ℂ hv
    exact ((ht v).symm.trans (hw X a c h)).trans
      (congrArg (fun A ↦ d.angularTrace 0 A • v) hX)
  rw [← e]
  exact ht

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
