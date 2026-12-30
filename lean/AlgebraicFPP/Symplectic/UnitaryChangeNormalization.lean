import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.UnitaryChangeBlock

/-! The radical determinant and trace have the same normalization in
each realization of the compact algebraic group. -/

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


namespace BlockInductionCoordinates

variable {C} {d : UnitaryBlockDatum p q} {S T : Type}
    [CommRing S] [HopfAlgebra ℂ S] [CommRing T] [HopfAlgebra ℂ T]
    (U : C.BlockInductionCoordinates d S T)

local notation "e₁" => restrictEquiv (j₀) U.parabolic
local notation "e₂" => restrictEquiv (j₀) U.levi
local notation "e₃" => restrictEquiv (j₀) U.radical
local notation "e₄" => restrictEquiv (j₀) U.borel
local notation "σ₀" => U.restriction.comp (φ).symm.toBialgHom
local notation "U₁" => U.changeBlock D
local notation "i₀" => U.ambientPair.inLie_identifies (j₀)
local notation "i₁" => U.parabolicPair.inLie_identifies (e₁)
local notation "i₂" => U.leviPair.inLie_identifies (e₂)
local notation "i₃" => U.splitLeviPair.inLie_identifies (e₂)
local notation "i₄" => U.borelPair.inLie_identifies (e₄)
local notation "hS" => U.ambientPairPresentation.separates
local notation "hT" => U.splitLeviPairPresentation.separates

theorem change_determinant :
    (U₁).determinantCharacter = U.determinantCharacter := by
  apply hS
  intro k
  let e : (U₁).radical ≃ₗ[ℂ] U.radical := (e₃).toLinearEquiv
  have he (v : (U₁).radical) :
      e (atPoint k (U₁).radicalCoaction v) = atPoint k U.radicalCoaction (e v) :=
    atPoint_transport U.radicalCoaction e k v
  have hc : e.conj (atPoint k (U₁).radicalCoaction) = atPoint k U.radicalCoaction := by
    apply LinearMap.ext
    intro v
    change e (atPoint k (U₁).radicalCoaction (e.symm v)) = _
    rw [he,e.apply_symm_apply]
  have h₁ : (atPoint k (U₁).radicalCoaction).det = k (U₁).determinantCharacter :=
    det_atPoint k (U₁).radicalCoaction
  have h₂ : (atPoint k U.radicalCoaction).det = k U.determinantCharacter :=
    det_atPoint k U.radicalCoaction
  exact h₁.symm.trans ((LinearMap.det_conj _ e).symm.trans
    ((congrArg (fun x : Module.End ℂ U.radical ↦ x.det) hc).trans h₂))

theorem change_projection (x : (U₁).parabolic) :
    (e₂) ((U₁).projection x) = U.projection ((e₁) x) :=
  changeProjection_apply (j₀) U.projection x

theorem change_trace (x : (U₁).parabolic) :
    LinearMap.trace ℂ (U₁).radical ((U₁).radicalAction x) =
      LinearMap.trace ℂ U.radical (U.radicalAction ((e₁) x)) :=
  changeRadical_trace (j₀) U.radicalAction x

theorem change_normalized {Z : Representations.{0} U.leviPair}
    {W : Representations.{0} U.parabolicPair} (hw : U.IsNormalizedInflation Z W) :
    (U₁).IsNormalizedInflation ((i₂).pull (hS) Z) ((i₁).pull (hS) W) := by
  obtain ⟨a,ha,hc⟩ := hw
  refine ⟨a,?_,?_⟩
  · intro x v
    let v₀ : Z.V := v
    change W.action ((e₁) x) (a v₀) =
      a (Z.action ((e₂) ((U₁).projection x)) v₀ +
        LinearMap.trace ℂ (U₁).radical ((U₁).radicalAction x) • v₀)
    exact (ha ((e₁) x) v₀).trans (congrArg a (congrArg₂ (fun z w : Z.V ↦ z + w)
      (congrArg (fun y ↦ Z.action y v₀) (U.change_projection D x).symm)
      (congrArg (fun t : ℂ ↦ t • v₀) (U.change_trace D x).symm)))
  · rw [(i₁).coact_fixed,(i₂).coact_fixed,U.change_determinant D]
    exact hc

end BlockInductionCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates
