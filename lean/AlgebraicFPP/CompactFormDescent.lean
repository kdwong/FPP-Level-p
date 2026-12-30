import AlgebraicFPP.ReductiveLevis
import AlgebraicFPP.Inflation
import ClassicalFPP.RealPointHermitianAlgebraic

/-! Descent of Hermitian forms along a compact covering. The real
points of the covering group suffice whenever they separate its
regular functions. -/

noncomputable section
open Langlands.HarishChandra LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.ABPTV.Inflation
open RationalComodule

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} (p : Inflation A B)

theorem compact_points_separate (K : CompactRealization B) :
    SeparatingPointFamily fun k : K.K ↦ complexPoint A ((K.point k).ofConv.comp p.pull.toAlgHom) := by
  intro a b hab
  apply p.injectiveℂ
  apply K.separating
  intro k
  have hp : (complexPoint B (K.point k).ofConv).comp p.pullℂ.toAlgHom =
      complexPoint A ((K.point k).ofConv.comp p.pull.toAlgHom) := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro x
    rfl
  exact (AlgHom.congr_fun hp a).trans ((hab k).trans (AlgHom.congr_fun hp b).symm)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
/-- Invariance under the covering group implies invariance under the
quotient. The compact real points upstairs need only separate regular
functions. -/
theorem invariant_form_downstairs (K : CompactRealization B)
    (R : P.pairCoordinates.Presentation) (S : (p.upstairs P).pairCoordinates.Presentation)
    (X : HC.{0} R.pair)
    (H : InvariantHermitianForm S (p.inflate R S X)) :
    ∃ F : InvariantHermitianForm R X, F.toForm = H.toForm := by
  refine ⟨⟨H.toForm,H.property.1,?_,H.property.2.2⟩,rfl⟩
  intro k v w
  let ε := fun k : K.K ↦ toConv (complexPoint A ((K.point k).ofConv.comp p.pull.toAlgHom))
  have he (k : K.K) (v : X.obj.V) :
      atPoint (ε k).ofConv (inCoordinates R X).coaction v =
        actAtRealPoint S (p.inflate R S X) (K.point k).ofConv v :=
    (p.real_action R S X (K.point k).ofConv v).symm
  have hf := hermitian_at_complexPoints_of_fixedPoints
    (CoordinateConjugation.complexification A) (inCoordinates R X).coaction H.toForm ε
    (compact_points_separate p K) (fun _ ↦ complexificationConjugation_fixed_realPoint _)
    (by
      intro l x y
      rw [he, he]
      exact H.property.2.1 (K.point l).ofConv x y)
    (toConv (complexPoint A k)) v w
  rw [complexificationConjugation_fixed_realPoint] at hf
  exact hf

end ClassicalFPP.ABPTV.Inflation
