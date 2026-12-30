import ClassicalFPP.OrdinaryLineLift
import AlgebraicFPP.CharacterBlockFunctional

/-! Passage from a rank-one functional to a Harish-Chandra morphism. -/
noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {X : HC.{0} R.pair}

namespace CharacterCoefficient
variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing l] [LieAlgebra ℂ l] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (Z : Representations.{0} L)
  (b : Z.V ≃ₗ[ℂ] ℂ) (χ : PairCharacter N.parabolicData.parabolicPair)
local notation "Q" => N.parabolicData.parabolic
local notation "S" => CategoryTheory.Functor.obj (N.parameterFunctor χ hP) Z
local notation "ev" => (N.parameterEvaluation hP χ Z)
variable (hS : ((((N.parameterFunctor χ hP).obj Z))).IsHarishChandra)

variable {M : Subgroup R.K}
  (hχ : (χ.value : B) = 1)
  {ι : Type} (p : ι → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
  (m : ι → R.K) (hm : ∀ i, m i ∈ M)
  (hr : ∀ i, R.point (m i) = (p i).comp N.parabolicData.compact.coordinate.toAlgHom)

include hχ hp hm hr in
theorem lift_evaluation_gk (η : R.K →* ℂ)
    (hz : ∀ i w, b (atPoint (p i) Z.coaction w) = η (m i) * b w)
    (φ : Module.Dual ℂ X.obj.V)
    (hc : ∀ k ∈ M, ∀ v, φ (X.obj.compactAction k v) = η k * φ v)
    (ha : ∀ (T : Q) v, φ (X.obj.lieAction T.val v) = N.lineExponent Z b χ T * φ v) :
    ∃ f : X.obj ⟶ (S), ∀ v, b ((ev) (GK.linear f v)) = φ v := by
  let V := inCoordinates R X
  have hk (i : ι) (v : X.obj.V) :
      φ (atPoint ((p i).comp N.parabolicData.compact.coordinate.toAlgHom) V.coaction v) =
        b (atPoint (p i) Z.coaction (b.symm (φ v))) := by
    rw [← hr,← R.action_apply,V.action_coaction,hz,b.apply_symm_apply]
    exact hc (m i) (hm i) v
  obtain ⟨f,hf⟩ := N.lift_line hP Z b χ p hp hχ V φ ha hk
  exact ⟨f,hf⟩

include hχ hp hm hr in
theorem lift_evaluation (η : R.K →* ℂ)
    (hz : ∀ i w, b (atPoint (p i) Z.coaction w) = η (m i) * b w)
    (φ : Module.Dual ℂ X.obj.V)
    (hc : ∀ k ∈ M, ∀ v, φ (X.obj.compactAction k v) = η k * φ v)
    (ha : ∀ (T : Q) v, φ (X.obj.lieAction T.val v) = N.lineExponent Z b χ T * φ v) :
    ∃ f : X ⟶ (⟨(S),Iff.mpr (GK.isHC_iff (S)) hS⟩ : HC.{0} R.pair), ∀ v, b ((ev) (GK.linear f.hom v)) = φ v := by
  obtain ⟨f,hf⟩ := lift_evaluation_gk (X := X) N hP Z b χ hχ p hp m hm hr η hz φ hc ha
  exact ⟨ObjectProperty.homMk f,hf⟩

variable (F : CharacterCoefficient R X)
  (hz : ∀ i w, b (atPoint (p i) Z.coaction w) = F.character (m i) * b w)

include hχ hp hm hr hz in
/-- The lifted map has the prescribed value on the character vector
and on every vector with constant normalized coefficient on the block. -/
theorem block_lift {C : Type} [CommRing C] [HopfAlgebra ℂ C]
    (κ : (C →ₐ[ℂ] ℂ) → R.K)
    (H : F.HasBlockFunctional M (Q) (N.lineExponent Z b χ) κ) :
    ∃ f : X ⟶ (⟨(S),Iff.mpr (GK.isHC_iff (S)) hS⟩ : HC.{0} R.pair), b ((ev) (GK.linear f.hom F.vector)) = 1 ∧
      ∀ v, (∀ a, F.value (X.obj.compactAction (κ a) v) = F.character (κ a) * F.value v) →
        b ((ev) (GK.linear f.hom v)) = F.value v := by
  obtain ⟨φ,h1,hc,ha,hv⟩ := H
  obtain ⟨f,hf⟩ := lift_evaluation N hP Z b χ hS hχ p hp m hm hr F.character hz φ hc ha
  exact ⟨f,(hf _).trans h1,fun v h ↦ (hf v).trans (hv v h)⟩

end CharacterCoefficient
end ClassicalFPP.ABPTV
