import AlgebraicFPP.Symplectic.UnitaryChangeSpaces
import AlgebraicFPP.Symplectic.UnitaryCompactChange

/-! Both induction stages in the new matrix coordinates. The compact
coordinate rings of the intermediate groups, the order of the blocks
and the split basis remain unchanged. -/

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

theorem restriction_square : U.restriction = (σ₀).comp (φ).toBialgHom :=
  DFunLike.ext _ _ fun z ↦ congrArg U.restriction ((φ).symm_apply_apply z).symm

theorem projection_matrix (x : U.parabolic.comap (j₀).toLieHom) (i k : Fin (p+q)) :
    D.lie (changeProjection (j₀) U.projection x : h) i k =
      if d.coordinateBlock i = d.coordinateBlock k then D.lie (x : h) i k else 0 := by
  have hx : (j₀) (changeProjection (j₀) U.projection x : h) = (U.projection ((e₁) x) : g) :=
    congrArg Subtype.val (changeProjection_apply (j₀) U.projection x)
  rw [← C.change_lie D,hx,U.projection_entries,← C.change_lie D]
  rfl

def changeBlock : D.BlockInductionCoordinates d S T where
  order := U.order
  splitBasis := U.splitBasis
  orthonormal := U.orthonormal
  hermitian := U.hermitian
  support := U.support
  parabolic := U.parabolic.comap (j₀).toLieHom
  levi := U.levi.comap (j₀).toLieHom
  radical := U.radical.comap (j₀).toLieHom
  borel := U.borel.comap (j₀).toLieHom
  parabolic_entries x := by
    have hx := U.parabolic_entries ((j₀) x)
    rw [C.change_lie D] at hx
    exact hx
  levi_entries x := by
    have hx := U.levi_entries ((j₀) x)
    rw [C.change_lie D] at hx
    exact hx
  radical_entries x := by
    have hx := U.radical_entries ((j₀) x)
    rw [C.change_lie D] at hx
    exact hx
  borel_entries x := by
    have hx := U.borel_entries ((j₀) x)
    rw [C.change_lie D] at hx
    exact hx
  levi_le := fun {x} hx ↦ U.levi_le (show (j₀) x ∈ U.levi from hx)
  borel_le := fun {x} hx ↦ U.borel_le (show (j₀) x ∈ U.borel from hx)
  projection := changeProjection (j₀) U.projection
  projection_entries := U.projection_matrix D
  restriction := σ₀
  restriction_surjective := U.restriction_surjective.comp (φ).symm.surjective
  restriction_kernel := change_kernel (φ) U.restriction (σ₀) (fun _ ↦ rfl)
    U.restriction_kernel (C.change_blockIdeal D d)
  cartanRestriction := U.cartanRestriction
  cartanRestriction_surjective := U.cartanRestriction_surjective
  cartanRestriction_kernel := change_kernel (φ) (U.cartanRestriction.comp U.restriction)
    (U.cartanRestriction.comp (σ₀)) (fun _ ↦ rfl) U.cartanRestriction_kernel
    (C.change_splitIdeal D d U.splitBasis)
  ambientPair := U.ambientPair.inLie (j₀)
  parabolicPair := U.parabolicPair.inLie (e₁)
  leviPair := U.leviPair.inLie (e₂)
  splitLeviPair := U.splitLeviPair.inLie (e₂)
  borelPair := U.borelPair.inLie (e₄)
  ambientPairPresentation := U.ambientPair.inLie_presentation (j₀)
  parabolicPairPresentation := U.parabolicPair.inLie_presentation (e₁)
  leviPairPresentation := U.leviPair.inLie_presentation (e₂)
  splitLeviPairPresentation := U.splitLeviPair.inLie_presentation (e₂)
  borelPairPresentation := U.borelPair.inLie_presentation (e₄)
  ambient_restriction := U.ambient_restriction.change (C.identifies D) (σ₀) (U.restriction_square D)
  parabolic_inclusion := U.parabolic_inclusion.change (j := j₀) (e₁)
    (U.parabolic.comap (j₀).toLieHom).incl (fun _ ↦ rfl)
  levi_inclusion := U.levi_inclusion.change (j := j₀) (e₂)
    (U.levi.comap (j₀).toLieHom).incl (fun _ ↦ rfl)
  split_restriction := U.split_restriction.change (U.leviPair.inLie_identifies (e₂))
    U.cartanRestriction rfl
  borel_inclusion := U.borel_inclusion.change (j := e₂) (e₄) _ (fun _ ↦ rfl)
  radical_finite := Module.Finite.equiv (e₃).symm.toLinearEquiv
  radicalCoaction := transport U.radicalCoaction (e₃).toLinearEquiv
  radical_adjoint := change_subspace (P := U.ambientPair) (j := j₀) U.radicalCoaction
    (e₃).toLinearEquiv U.radical.incl.toLinearMap
    (U.radical.comap (j₀).toLieHom).incl.toLinearMap (fun _ ↦ rfl) U.radical_adjoint
  radicalAction := changeRadical (j₀) U.radicalAction
  radical_bracket := changeRadical_bracket (j₀) U.radicalAction U.radical_bracket

end BlockInductionCoordinates
end ClassicalFPP.UnitaryMatrixCoordinates
