import ClassicalFPP.SectionFourSymplecticLeviLevels

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {B : Type*} [Fintype B] [DecidableEq B]
  {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]

/-- The distinct positive-level unitary groups are the complete actual
centralizer of the original signed symplectic rotation. -/
def symplecticPositiveBlockGroupsEquiv (ε : ∀ b, I b → ℝ)
    (hε : ∀ b i, ε b i * ε b i = 1)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (∀ b, unitarySignatureGroup (Matrix.diagonal (ε b))) ≃*
      signedWeightedSymplecticCentralizerGroup (fun i : Sigma I ↦ ε i.1 i.2)
        (fun i : Sigma I ↦ c i.1) :=
  (unitaryBlockGroupEquiv (fun b ↦ Matrix.diagonal (ε b)) c hc).trans
    ((MulEquiv.subgroupCongr (congrArg
      (fun D ↦ unitaryWeightedGroup D (fun i : Sigma I ↦ c i.1))
      (Matrix.blockDiagonal'_diagonal ε))).trans
      (signedWeightedUnitarySymplecticEquiv _ (fun i ↦ hε i.1 i.2) _ (fun i ↦ hpos i.1)))

theorem symplecticPositiveBlockGroupsEquiv_matrix (ε : ∀ b, I b → ℝ)
    (hε : ∀ b i, ε b i * ε b i = 1)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (g : ∀ b, unitarySignatureGroup (Matrix.diagonal (ε b))) :
    (symplecticPositiveBlockGroupsEquiv ε hε c hc hpos g).val.val =
      signedComplexRealification (fun i : Sigma I ↦ ε i.1 i.2) (fun i ↦ hε i.1 i.2)
        (Matrix.blockDiagonal' (fun b ↦ ((g b).val : Matrix (I b) (I b) ℂ))) := by
  rfl

/-- The corresponding complete identification inside the original real
symplectic Lie algebra, with its original defining matrices. -/
def symplecticPositiveBlockLieEquiv (ε : ∀ b, I b → ℝ)
    (hε : ∀ b i, ε b i * ε b i = 1)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (∀ b, unitarySignatureLie (Matrix.diagonal (ε b))) ≃ₗ⁅ℝ⁆
      signedWeightedSymplecticLeviLie (fun i : Sigma I ↦ ε i.1 i.2)
        (fun i : Sigma I ↦ c i.1) :=
  (unitaryBlockFactorsEquiv (fun b ↦ Matrix.diagonal (ε b)) c hc).trans
    ((LieEquiv.ofEq _ _ (congrArg
      (fun D ↦ (unitaryWeightedCentralizer D (fun i : Sigma I ↦ c i.1) :
        Set (Matrix (Sigma I) (Sigma I) ℂ)))
      (Matrix.blockDiagonal'_diagonal ε))).trans
      (signedWeightedUnitarySymplecticLieEquiv _ (fun i ↦ hε i.1 i.2) _ (fun i ↦ hpos i.1)))

theorem symplecticPositiveBlockLieEquiv_matrix (ε : ∀ b, I b → ℝ)
    (hε : ∀ b i, ε b i * ε b i = 1)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (X : ∀ b, unitarySignatureLie (Matrix.diagonal (ε b))) :
    (symplecticPositiveBlockLieEquiv ε hε c hc hpos X).val.val =
      signedComplexRealification (fun i : Sigma I ↦ ε i.1 i.2) (fun i ↦ hε i.1 i.2)
        (Matrix.blockDiagonal' (fun b ↦ (X b).val)) := by
  rfl

end ClassicalFPP.SectionFour
