import AlgebraicFPP.CompactQuotientRealization
import AlgebraicFPP.ConnectedCentralQuotient
import AlgebraicFPP.InflatedRealAdjoint
import ClassicalFPP.SectionSevenSpinTorus
import ClassicalFPP.ProductCoordinateTangentEquiv

/-! Compact data on the quotient by the full rotation. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.Inflation
open SectionSeven RationalComodule WithConv

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} (p : Inflation A B)

include p in
theorem connected_base (hc : ∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1) :
    ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1 := by
  intro x hx
  rcases hc (p.pullℂ x) (by rw [← map_mul,hx]) with h|h
  · exact .inl (p.injectiveℂ (h.trans (map_zero _).symm))
  · exact .inr (p.injectiveℂ (h.trans (map_one _).symm))

theorem weights_surjective (P : CartanPair A g) :
    Function.Surjective (p.weights (P := P)) := by
  intro D
  let _ := P.adjoint
  let _ := corestrictRationalComodule p.pullℂ.toCoalgHom P.adjoint
  let e := corestrictSubcomoduleOrderIso p.pullℂ.toCoalgHom p.injectiveℂ P.adjoint
  let D₀ : CompactWeightData P :=
    { h := D.h, isCartan := D.isCartan, positiveElement := D.positiveElement
      regular := D.regular, coroot := D.coroot, coroot_normalized := D.coroot_normalized
      coroot_bracket := D.coroot_bracket, weightForm := D.weightForm, symmetric := D.symmetric
      positive := D.positive, reflection_invariant := D.reflection_invariant
      noncompact := e.symm D.noncompact, noncompact_carrier := D.noncompact_carrier }
  refine ⟨D₀, ?_⟩
  have ht : (p.weights D₀).noncompact = D.noncompact := e.apply_symm_apply _
  cases D
  unfold weights inflatedCompactWeightData at *
  dsimp only [D₀] at *
  congr 1

theorem real_adjoint_base (K : CompactRealization B) (hr : (p.upstairs P).AdjointDefinedOverReal) :
    P.AdjointDefinedOverReal := by
  apply ((p.compact_image K).adjoint_real_iff (P := P)).mpr
  intro k x
  have h (v : ℂ ⊗[ℝ] g) :
      atPoint (K.complexPoints k).ofConv (p.upstairs P).adjoint v =
      atPoint ((p.compact_image K).complexPoints k).ofConv P.adjoint v := by
    have he : ((p.compact_image K).complexPoints k).ofConv =
        (K.complexPoints k).ofConv.comp p.pullℂ.toAlgHom :=
      (p.complex_point_pull (K.point k)).symm
    rw [he]
    change LinearMap.tensorComponent (K.complexPoints k).ofConv.toLinearMap
        (p.pullℂ.toCoalgHom.toLinearMap.lTensor _ (P.adjoint.coact v)) =
      LinearMap.tensorComponent ((K.complexPoints k).ofConv.comp p.pullℂ.toAlgHom).toLinearMap
        (P.adjoint.coact v)
    rw [LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  rw [← h, ← h]
  exact K.adjoint_real_iff.mp hr k x

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]

/-- The doubled torus and the normalization of all axes pass to the quotient. -/
def quotientTorus {I : Type} {D : CompactWeightData P} {b : Basis I ℂ D.h}
    (R : SpinTorus (p.weights D) b) : SpinTorus D b where
  restrict := R.restrict.comp p.pullℂ
  z := R.z.comp p.pullℂ.toAlgHom
  full_rotation i := congrArg (fun f ↦ f.comp p.pullℂ.toAlgHom) (R.full_rotation i)
  tangent i := by
    rw [coordinateTangentMap_comp, LieHom.comp_apply, R.tangent, map_smul, p.tangent_eq]
    apply congrArg ((2 : ℂ) • ·)
    apply P.injective_inclusion
    exact ((p.upstairs P).compactTangentEquiv_inclusion _).trans
      (P.compactTangentEquiv_inclusion _).symm

end ClassicalFPP.ABPTV.Inflation
