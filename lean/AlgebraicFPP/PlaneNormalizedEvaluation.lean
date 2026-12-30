import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTorusWeights
import ClassicalFPP.SectionFourTrivialOrdinaryEvaluationSeparation

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

open WithConv ClassicalFPP.RationalComodule
variable {n : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]

open OrdinaryInduction
variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation] (N : NormalizedData P L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "ev₀" => N.parameterEvaluation hP χ Z

/-- The compact part of the inducing subgroup meets every component
modulo the circle centralizer if its image on the circle generators
contains the image of the entire compact Levi. -/
def MeetsPlaneComponents (T : Fin n → g) : Prop :=
  ∀ a : WithConv (A →ₐ[ℂ] ℂ), ∃ b : B →ₐ[ℂ] ℂ, ∀ i,
    atPoint a.ofConv P.adjoint (T i) =
      atPoint (b.comp N.parabolicData.compact.coordinate.toAlgHom) P.adjoint (T i)

/-- Each joint circle weight has nonzero value at the identity in the
compact realization of ordinary induction. -/
theorem parameter_nonzero (hχ : (χ.value : B) = 1)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (T : Fin n → g) (ht : MeetsPlaneComponents N T)
    (e : Basis (PlaneSigns n × (Fin n → ℕ)) ℂ ((N.parameterFunctor χ hP).obj Z).V)
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    (he : ∀ u i, ((N.parameterFunctor χ hP).obj Z).action (T i) (e u) = frequency d u i • e u)
    (u : PlaneSigns n × (Fin n → ℕ)) : ev₀ (e u) ≠ 0 := by
  intro hu
  apply e.ne_zero u
  apply N.parameterEvaluation_orbit_separating hP Z χ R.separates hspan
  intro a
  obtain ⟨b,hb⟩ := ht a
  let p := b.comp N.parabolicData.compact.coordinate.toAlgHom
  obtain ⟨c,hc⟩ := axis_proportional ((N.parameterFunctor χ hP).obj Z) T e hd he a (toConv p) hb u
  rw [hc,map_smul]
  have h : ev₀ (atPoint p ((N.parameterFunctor χ hP).obj Z).coaction (e u)) = 0 :=
    (N.parameterEvaluation_atPoint hP χ Z hχ b (e u)).symm.trans
      ((congrArg (atPoint b Z.coaction) hu).trans (map_zero _))
  exact (congrArg (fun v : Z.V ↦ c • v) h).trans (smul_zero c)

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
