import ClassicalFPP.SectionFourTrivialPrescribedWallFrobenius
import ClassicalFPP.PointRepresentation

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups Representation TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2500
set_option maxHeartbeats 1600000

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (g : Lemma47SplitBlock R j b → ℝ)
    (hg : ∀ j, 0 < g j) (hi : Function.Injective g) (S : Finset (Fin b))

local notation "x" => @lemma47SplitAxis n (Fin m) J I e g

variable
    (s : ComplementaryWallSequence (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)
      (S.map (plateauTrivialLineAxis e)))
    (href : ∀ u v : Fin n ⊕ Fin n,
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g) u <
        OrdinaryInduction.splitDiagonalWeights (R := ℝ)
          (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g) v)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)))

variable (k : Fin ((complementaryWallTimes (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)
    (S.map (plateauTrivialLineAxis e))).card)) (target : Bool)

local notation "y" => s.descendingWall k

/-- Relative reciprocity in a given compact presentation of a rational
source. The lift has the specified evaluation in the original inducing
coefficient. -/
theorem exists_prescribedWall_relativePointLift (t : J → ℂ) (v : ℂ)
    {U : Type} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ (B y) U)
    (σ : Representation ℂ (WithConv ((B y) →ₐ[ℂ] ℂ)) U) (hc : pointRepresentation c = σ)
    (f : U →ₗ[ℂ] Z.V)
    (hf : ∀ q : (B x) →ₐ[ℂ] ℂ, ∀ u,
      f (σ (toConv (q.comp (prescribedWallOriginalCompactRestriction
        e g hg hi S s href Z k target).toAlgHom)) u) = atPoint q Z.coaction (f u)) :
    let V := prescribedWallRelativeStandardModule e g hg hi S s href Z k target t v
    ∃ F : σ.IntertwiningMap (pointRepresentation V.coaction),
      (prescribedWallRelativeEvaluation e g hg hi S s href Z k target t v).comp F.toLinearMap = f := by
  intro V
  let H := WithConv ((B y) →ₐ[ℂ] ℂ)
  have hAction (p : H) (u : U) : pointRepresentation c p u = σ p u :=
    congrArg (fun rep : Representation ℂ H U ↦ rep p u) hc
  obtain ⟨L, hL⟩ := exists_prescribedWall_relativeLift e g hg hi S s href Z k target t v c f
    (fun q u ↦ (congrArg f (hAction (toConv (q.comp (prescribedWallOriginalCompactRestriction
      e g hg hi S s href Z k target).toAlgHom)) u)).trans (hf q u))
  let L₀ := (pointHomEquiv (lemma47WallCompactAlgebraicPointsSeparate y) c V.coaction) L
  refine ⟨⟨L₀.toLinearMap, fun p ↦ LinearMap.ext fun u ↦ ?_⟩, hL⟩
  exact (congrArg L₀ (hAction p u)).symm.trans (L₀.isIntertwining _ _ p u)

end ClassicalFPP.SectionFour
