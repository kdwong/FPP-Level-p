import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOtherFactors
import AlgebraicFPP.PlaneEvaluationRotation
import AlgebraicFPP.PlaneCompactChange
import ClassicalFPP.OrdinaryInductionAffineAction

/-! The rotation and lifting identities on a translated evaluation. -/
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
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneRotation
open PlaneInduction
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)

local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D



variable {ι : Type} (T : ι → AlgebraicGroupLieAlgebra ℂ B)
    (𝔞 : Submodule ℂ g) (𝔰 : Submodule ℂ m)
local notation "r₀" => fun i ↦ F₀.parabolicData.ambientPair.inclusion (T i)
local notation "T₀" => fun i ↦ (J₀).action ((r₀) i)
local notation "T₁" => fun i ↦ D.action (L₀.inclusion (T i))
local notation "S₀" => ((J₀).action '' (𝔞 : Set g))
local notation "S₁" => (D.action '' (𝔰 : Set m))

structure Compatible : Prop where
  comm : ∀ i j, ⁅(r₀) i,(r₀) j⁆ = 0
  signs : ∀ k : A →ₐ[ℂ] ℂ, ∃ a : ι → ℤˣ, ∀ i,
    atPoint k A₀.adjoint ((r₀) i) = ((a i).val:ℂ) • (r₀) i
  lift : ∀ k : A →ₐ[ℂ] ℂ, ∀ Y ∈ 𝔰, ∃ Z ∈ 𝔞, ∃ U : F₀.parabolicData.parabolic,
    atPoint k A₀.adjoint Z = U.val ∧ F₀.parabolicData.projection U = Y

variable (C : Compatible F₀ T 𝔞 𝔰) (hχ : (χ.value:B) = 1)

include C hχ in
theorem translated (k : A →ₐ[ℂ] ℂ) :
    Evaluates (T₀) (S₀) (T₁) (S₁) ((ev₀).comp (atPoint k (J₀).coaction)) := by
  constructor
  · obtain ⟨a,ha⟩ := C.signs k
    refine ⟨a,fun i w ↦ ?_⟩
    change (ev₀) (atPoint k (J₀).coaction ((J₀).action ((r₀) i) w)) = _
    rw [(J₀).atPoint_action,ha i,map_smul,LinearMap.smul_apply,map_smul,
      ← PlaneInduction.rotation F₀ hb χ D hχ (T i)]
    rfl
  rintro _ ⟨Y,hY,rfl⟩
  obtain ⟨Z,hZ,U,he,he'⟩ := C.lift k Y hY
  refine ⟨_,⟨Z,hZ,rfl⟩,-(F₀.halfDensity.differential U + χ.differential U),fun w ↦ ?_⟩
  simp only [LinearMap.comp_apply,(J₀).atPoint_action,he]
  rw [F₀.parameterEvaluation_action,he',neg_smul,add_assoc,add_neg_cancel,add_zero]

theorem finite_rotations : LocallyFinite (T₀) := by
  have h : (T₀) = fun i ↦ rowAction (J₀).coaction (tangentFunctional A
      (F₀.parabolicData.compact.tangent (T i))) := by
    funext i
    have he : (r₀) i = A₀.inclusion (F₀.parabolicData.compact.tangent (T i)) :=
      DFunLike.congr_fun F₀.parabolicData.compact.inclusion_eq (T i)
    rw [he]
    exact (J₀).differential _
  rw [h]
  exact orbit _ _

include C hχ in
theorem factors {ξ : ι → ℂ} (hF : F₀.MeetsCompact)
    (hD : D.IsIrreducible)
    (hS : SeparatePlanes L₀ 𝔰 (fun i ↦ L₀.inclusion (T i)))
    (hξ : ∃ f ∈ joint (T₁) ξ, f ≠ 0) :
    Factors (T₀) (S₀) (T₁) (S₁) ξ := by
  refine ⟨finite_rotations F₀ hb χ D T,?_,total_of_irreducible D _ _ hD hS,hξ,?_⟩
  · intro i j
    have hh := congrArg (J₀).action (C.comm i j)
    rw [LieHom.map_lie,Ring.lie_def,map_zero,sub_eq_zero] at hh
    exact fun w ↦ LinearMap.congr_fun hh w
  intro v hv
  by_contra! hn
  apply hv
  apply F₀.parameterEvaluation_separating_compact_translates hb D hF.1 (MonoidHom.id _)
    (fun a b hab ↦ hP.separates a b (fun p ↦ hab (WithConv.toConv p))) χ
  exact fun k ↦ hn _ (translated F₀ hb χ D T 𝔞 𝔰 C hχ k.ofConv)

#print axioms factors
end PlaneRotation
end ClassicalFPP.SectionSeven
