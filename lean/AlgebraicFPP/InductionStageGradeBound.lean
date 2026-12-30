import AlgebraicFPP.InductionStageCompact
import AlgebraicFPP.GradedEvaluationInjective
import AlgebraicFPP.GradeBoundTensor

/-! Necessary inequalities for compact occurrence in every derived degree. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
namespace InductionStage.NegativeGrading
open RationalComodule Representations RationalCoinduction TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {I : InductionStage P B}
  (a : I.NegativeGrading) (U : Representations.{0} I.parabolicPair)
  (s : ℂ) (hs : ∀ v, U.action a.grading v = s • v)

include hs in
/-- A cochain whose entire range of real grades lies strictly below
the scalar of the coefficient is zero. -/
theorem hom_grade_bound {V : Type} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ B V] {t : ℝ}
    (h : GradeBound (RationalComodule.lieAction (B := B) V a.tangent) t) :
    letI := (I.coinduction.obj U).coaction
    ∀ z : Hom ℂ B V (I.coinduction.obj U).V, z ≠ 0 → s.re ≤ t := by
  let Y := I.coinduction.obj U
  letI := Y.coaction
  intro z hz
  by_contra! ht
  apply hz
  have hk : ∀ y, y ∈ LinearMap.ker z.toLinearMap := by
    apply h
    intro w hw x hx
    apply a.vanishing_below U s hs (hw.trans_lt ht)
    exact (LinearMap.congr_fun (Y.differential a.tangent) (z x)).trans
      ((differential_natural a.tangent z x).trans ((congrArg z hx).trans (map_smul z w x)))
  apply Hom.toLinearMap_injective
  exact LinearMap.ext fun y ↦ LinearMap.mem_ker.mp (hk y)

include hs in
/-- A necessary inequality on the grades of any occurring compact
type, with the full exterior contribution to the compact cochains. -/
theorem induced_grade_bound (n : ℕ)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : TauCeti.Comodule ℂ A V) {r t : ℝ}
    (he : GradeBound (LieCochain.exteriorAction (I.compactGrade a.tangent) n) r)
    (hv : letI := corestrictRationalComodule I.compact.coordinate.toCoalgHom c
      GradeBound (RationalComodule.lieAction (B := B) V a.tangent) t)
    (ho : letI := c
      letI := (I.induced n U).coaction
      ∃ f : Hom ℂ A V (I.induced n U).V, f.toLinearMap ≠ 0) :
    s.re ≤ r + t := by
  letI := R.pair.finite
  let E := ⋀[ℂ]^n I.compactDirections
  letI := c
  letI := (I.induced n U).coaction
  letI := I.exteriorCompact n
  letI := corestrictRationalComodule I.compact.coordinate.toCoalgHom c
  letI := tensor ℂ B E V
  letI := (I.coinduction.obj U).coaction
  obtain ⟨f,hf⟩ := ho
  obtain ⟨g,hg⟩ := I.compact_embedding U n c
  have he' : GradeBound (RationalComodule.lieAction (B := B) E a.tangent) r := by
    rw [I.exteriorCompact_action]
    exact he
  apply a.hom_grade_bound U s hs (he'.compact_tensor hv) (g f)
  intro h
  have hf' : f = 0 := hg (h.trans (map_zero _).symm)
  exact hf (by rw [hf']; rfl)

end InductionStage.NegativeGrading

end ClassicalFPP
