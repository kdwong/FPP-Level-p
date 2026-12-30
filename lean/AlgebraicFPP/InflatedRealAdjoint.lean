import AlgebraicFPP.AdjointReal
import AlgebraicFPP.CompactPointSurjection
import AlgebraicFPP.HCInflation

/-! Reality of the adjoint action on a compact covering. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.Inflation
open RationalComodule

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} (p : Inflation A B)

theorem real_adjoint (K : CompactRealization A) (L : CompactRealization B)
    (hP : P.AdjointDefinedOverReal) : (p.upstairs P).AdjointDefinedOverReal := by
  apply (L.adjoint_real_iff (P := p.upstairs P)).mpr
  intro k x
  let b := (L.point k).ofConv
  obtain ⟨a,ha⟩ := K.point_onto (toConv (b.comp p.pull.toAlgHom))
  have he : (L.complexPoints k).ofConv.comp p.pullℂ.toAlgHom = (K.complexPoints a).ofConv := by
    change (complexPoint B b).comp p.pullℂ.toAlgHom = complexPoint A (K.point a).ofConv
    rw [ha]
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro t
    rfl
  have h (v : ℂ ⊗[ℝ] g) :
      atPoint (L.complexPoints k).ofConv (p.upstairs P).adjoint v =
        atPoint (K.complexPoints a).ofConv P.adjoint v := by
    rw [← he]
    change LinearMap.tensorComponent (L.complexPoints k).ofConv.toLinearMap
        (p.pullℂ.toCoalgHom.toLinearMap.lTensor _ (P.adjoint.coact v)) =
      LinearMap.tensorComponent ((L.complexPoints k).ofConv.comp p.pullℂ.toAlgHom).toLinearMap
        (P.adjoint.coact v)
    rw [LinearMap.lTensor_def,LinearMap.tensorComponent_map,LinearMap.id_apply]
    rfl
  rw [h,h]
  exact K.adjoint_real_iff.mp hP a x

end ClassicalFPP.ABPTV.Inflation
