import SharedGK.Modules.Basic
import AlgebraicFPP.SubquotientOccurrence
import ClassicalFPP.SelectedCompactTypeHom

/-! Evaluation of compact types occurring in a subquotient. -/
noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open LieAlgebra CategoryTheory Representations
namespace ABPTV

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀}
    [R : P.pairCoordinates.Presentation]
    {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Evaluating a nonzero compact intertwiner remains nonzero when
the evaluation separates compact intertwining maps. The action of
the compact Lie algebra is retained on the original compact type. -/
theorem compact_evaluation_of_subquotient
    (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (X Y : GK.{0} R.pair) (h : X.IsSubquotient Y)
    (ε : Y.V →ₗ[ℂ] V)
    (hε : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] (c : RationalRepresentation A₀ U),
      letI := c
      letI := Representations.coaction (P := P.pairCoordinates) (R := R) Y
      ∀ (f : linearIntertwiners c (Representations.coaction (P := P.pairCoordinates) (R := R) Y)),
      (∀ v, ε (f v) = 0) → f.toLinearMap = 0)
    (τ : CompactType A₀)
    (hτ : τ.Occurs (Representations.coaction (P := P.pairCoordinates) (R := R) X)) :
    let T := P.compactTypePairLift hA τ
    ∃ f : T.V →ₗ[ℂ] Y.V, ε.comp f ≠ 0 ∧
      ∀ H : P.k, ∀ v, f (T.action H v) = Y.lieAction H.val (f v) := by
  intro T
  have ho := occurs_of_gk_subquotient R ha h τ hτ
  letI := τ.action
  letI := Representations.coaction (P := P.pairCoordinates) (R := R) Y
  obtain ⟨a,ha₀⟩ := ho
  let e := (BottomLayerCartan.compactLiftHomEquivOfPoints (P := P) τ hA Y).symm
  let f := e a
  have hf : f ≠ 0 := fun hz ↦ ha₀ (congrArg TauCeti.Comodule.Hom.toLinearMap
    (e.injective (hz.trans e.map_zero.symm)))
  refine ⟨GK.linear f,?_,fun H v ↦ GK.lie f H v⟩
  intro hz
  letI := T.coaction
  let b := P.compactRestrictionHomEquiv hA T Y
  have hb := hε T.V T.coaction (b f) (fun v ↦ LinearMap.congr_fun hz v)
  exact hf (b.injective ((TauCeti.Comodule.Hom.toLinearMap_injective hb).trans b.map_zero.symm))

end ABPTV
end ClassicalFPP
