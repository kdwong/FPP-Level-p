import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryCharacterDescent
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.SplitAdjointParabolic

/-! Evaluation on the ordinary parabolic of a local root. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneInduction
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)
    (H : F₀.parabolicData.parabolic)
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D

include hr in
theorem positive (X : g) (z : ℂ) (hz : 0 < z.re) (he : ⁅H.val,X⁆ = z • X)
    (v : (J₀).V) : ev₀ ((J₀).action X v) = 0 := by
  have ht : X ∈ positiveAdjointSpace H.val :=
    Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz
      (End.mem_eigenspace_iff.mpr he))
  rw [← hr,F₀.parabolicData.radical_range] at ht
  obtain ⟨Y,hy,rfl⟩ := ht
  change F₀.parabolicData.projection Y = 0 at hy
  change ev₀ ((J₀).action Y.val v) = _
  rw [F₀.parameterEvaluation_action,F₀.character_zero_on_radical H hr _ Y hy,
    F₀.character_zero_on_radical H hr χ.differential Y hy,hy,map_zero]
  simp
  rfl

theorem zero (h : F₀.parabolicData.parabolic = nonnegativeAdjointSubalgebra H.val)
    (X : g) (he : ⁅H.val,X⁆ = 0) : X ∈ F₀.parabolicData.parabolic := by
  rw [h]
  apply Submodule.mem_iSup_of_mem ⟨0,le_rfl⟩
  apply End.mem_eigenspace_iff.mpr
  change ⁅H.val,X⁆ = ((0:ℝ):ℂ) • X
  rw [he,Complex.ofReal_zero,zero_smul]

theorem preserve (h : F₀.parabolicData.parabolic = nonnegativeAdjointSubalgebra H.val)
    (X : g) (he : ⁅H.val,X⁆ = 0) (v : (J₀).V) (hv : ev₀ v = 0) :
    ev₀ ((J₀).action X v) = 0 := by
  let Y : F₀.parabolicData.parabolic := ⟨X,zero F₀ H h X he⟩
  change ev₀ ((J₀).action Y.val v) = _
  rw [F₀.parameterEvaluation_action,hv,map_zero,smul_zero,zero_add]

theorem density (t : ℂ) (ht : ∀ X ∈ LinearMap.range F₀.parabolicData.radicalEmbedding,
    ⁅H.val,X⁆ = t • X) :
    F₀.halfDensity.differential H =
      1/2 * t * (finrank ℂ F₀.parabolicData.radical.V : ℂ) := by
  have e : F₀.parabolicData.radical.action H = t • LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply F₀.parabolicData.radical_injective
    rw [F₀.parabolicData.radical_action,ht _ ⟨v,rfl⟩,LinearMap.smul_apply,
      LinearMap.id_apply,map_smul]
  rw [F₀.halfTrace,e,map_smul,LinearMap.trace_id,smul_eq_mul,mul_assoc]

#print axioms positive
#print axioms density
end PlaneInduction
end ClassicalFPP.SectionSeven
