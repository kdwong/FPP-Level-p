import AlgebraicFPP.Symplectic.UnitaryPairChange
import AlgebraicFPP.Symplectic.TrivialPairCharacter
import AlgebraicFPP.Symplectic.CompactExhaustion
import AlgebraicFPP.UnitaryCoverInputs
import ClassicalFPP.UnitaryBlockCharacters

/-! The compact weights, tangent spaces and labelled infinitesimal
characters of a unitary packet under a change of matrix coordinates. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 860000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [RP : P.Presentation]
    {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [RQ : Q.Presentation]
    {p q : ℕ} {F : UnitarySignatureContext P p q} {G : UnitarySignatureContext Q p q}
    (C : UnitaryMatrixCoordinates F) (D : UnitaryMatrixCoordinates G)

local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B
local notation "φ" => C.compact.coordinateChange D.compact
local notation "j₀" => D.lie.trans C.lie.symm

open SectionFour

local notation "L₀" => C.matrixCover D
local notation "χ₀" => PairCharacter.trivialOn Q
local notation "T₀" => F.onCover (L₀) (χ₀)

def changed : UnitaryMatrixCoordinates (T₀) :=
  ⟨D.compact,D.lie,D.inclusion,D.adjoint,D.compactConjugation,D.lieConjugation⟩

theorem changed_types (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral) :
    (T₀).compactType μ hμ = C.compact.changeType D.compact (F.compactType μ hμ) := by
  change (C.compact.changeType D.compact (F.compactType μ hμ)).translated 1 = _
  exact CompactType.translated_one _

theorem changed_compact (hc : C.HasStandardCompactTypes) :
    (C.changed D).HasStandardCompactTypes := by
  apply hasCompactTypes_of_rows
  intro μ hμ
  rw [changed_types]
  exact C.compact.change_highest D.compact (hc.1 μ hμ)

theorem changed_tangent (ht : C.HasStandardTangentRepresentations) :
    (C.changed D).HasStandardTangentRepresentations := by
  obtain ⟨a,b,ha,hb⟩ := ht
  have he (k : WithConv ((B₀) →ₐ[ℂ] ℂ)) (u) (v : Fin (p*q) → ℂ) :
      atPoint k.ofConv ((T₀).tangent u) v =
        atPoint (k.ofConv.comp (φ).toBialgHom.toAlgHom) (F.tangent u) v :=
    pairCoordinate_corestrict_atPoint (φ).toBialgHom (F.tangent u) k.ofConv v
  refine ⟨a,b,?_,?_⟩
  · intro k v
    rw [he]
    have hx := ha (toConv (k.ofConv.comp (φ).toBialgHom.toAlgHom)) v
    rw [C.compact.change_points] at hx
    exact hx
  · intro k v
    rw [he]
    have hx := hb (toConv (k.ofConv.comp (φ).toBialgHom.toAlgHom)) v
    rw [C.compact.change_points] at hx
    exact hx

theorem changed_matrixAction (X : Representations.{0} P) :
    (C.changed D).matrixAction ((L₀).shifted (χ₀) X) = C.matrixAction X := by
  apply LieHom.ext
  intro Z
  apply LinearMap.ext
  intro v
  change (pairCharacterTwist (χ₀) ((L₀).pull X)).action (D.lie.symm Z) v =
    X.action (C.lie.symm Z) v
  rw [PairCharacter.trivialOn_action]
  change X.action (C.lie.symm (D.lie (D.lie.symm Z))) v = _
  rw [LieEquiv.apply_symm_apply]

theorem changed_character {X : Representations.{0} P} {Λ : Fin (p+q) → ℝ}
    (hx : C.HasMatrixInfinitesimalCharacter X Λ) :
    (C.changed D).HasMatrixInfinitesimalCharacter ((L₀).shifted (χ₀) X) Λ := by
  unfold HasMatrixInfinitesimalCharacter
  rw [changed_matrixAction]
  exact hx

theorem changed_inputs (pts : SectionFive.CompactRealization G.conjugation)
    (hi : F.UnitaryInputs) : (T₀).UnitaryInputs :=
  F.inputs_on_cover (L₀) (χ₀) pts (PairCharacter.trivialOn_unitary _) hi

end ClassicalFPP.UnitaryMatrixCoordinates
