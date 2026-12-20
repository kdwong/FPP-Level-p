import ClassicalFPP.SectionFourSymplecticZeroCentralizer

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local irreducible] zeroSymplecticCentralizerGroupEquiv
  zeroSymplecticCentralizerLieEquiv symplecticPositiveBlockGroupsEquiv
  symplecticPositiveBlockLieEquiv

variable {Z B : Type*} [Fintype Z] [DecidableEq Z] [Fintype B] [DecidableEq B]
  {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]

/-- The actual original compact rotation with its zero axes and its
separate positive signed blocks, in the standard symplectic order. -/
def fullSymplecticLeviRotation (ε : ∀ b, I b → ℝ) (c : B → ℝ) :=
  symplecticZeroExtendedRotation (Z := Z) (fun i : Sigma I ↦ ε i.1 i.2 * c i.1)

/-- The complete original real symplectic Levi: the zero symplectic
factor and every positive-level unitary factor, with no omitted zero space. -/
def fullSymplecticLeviGroupEquiv (ε : ∀ b, I b → ℝ)
    (hε : ∀ b i, ε b i * ε b i = 1)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (Matrix.symplecticGroup Z ℝ × ∀ b, unitarySignatureGroup (Matrix.diagonal (ε b))) ≃*
      symplecticMatrixCentralizerGroup (fullSymplecticLeviRotation (Z := Z) ε c) :=
  (MulEquiv.prodCongr (MulEquiv.refl _) (symplecticPositiveBlockGroupsEquiv ε hε c hc hpos)).trans
    (zeroSymplecticCentralizerGroupEquiv (Z := Z)
      (fun i : Sigma I ↦ ε i.1 i.2) (fun i : Sigma I ↦ c i.1)
      (fun i ↦ hε i.1 i.2) (fun i ↦ hpos i.1))

theorem fullSymplecticLeviGroupEquiv_matrix (ε : ∀ b, I b → ℝ)
    (hε : ∀ b i, ε b i * ε b i = 1)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (g : Matrix.symplecticGroup Z ℝ × ∀ b, unitarySignatureGroup (Matrix.diagonal (ε b))) :
    zeroSymplecticReindex (fullSymplecticLeviGroupEquiv ε hε c hc hpos g).val.val =
      Matrix.fromBlocks g.1.val 0 0
        (signedComplexRealification (fun i : Sigma I ↦ ε i.1 i.2) (fun i ↦ hε i.1 i.2)
          (Matrix.blockDiagonal' (fun b ↦ ((g.2 b).val : Matrix (I b) (I b) ℂ)))) := by
  have h : fullSymplecticLeviGroupEquiv ε hε c hc hpos g =
    zeroSymplecticCentralizerGroupEquiv (Z := Z)
    (fun i : Sigma I ↦ ε i.1 i.2) (fun i : Sigma I ↦ c i.1)
    (fun i ↦ hε i.1 i.2) (fun i ↦ hpos i.1)
    (g.1, symplecticPositiveBlockGroupsEquiv ε hε c hc hpos g.2) := rfl
  exact (congrArg (fun a : symplecticMatrixCentralizerGroup
      (fullSymplecticLeviRotation (Z := Z) ε c) ↦ zeroSymplecticReindex a.val.val) h).trans
    ((zeroSymplecticCentralizerGroupEquiv_matrix (Z := Z)
      (fun i : Sigma I ↦ ε i.1 i.2) (fun i : Sigma I ↦ c i.1)
      (fun i ↦ hε i.1 i.2) (fun i ↦ hpos i.1)
      (g.1, symplecticPositiveBlockGroupsEquiv ε hε c hc hpos g.2)).trans
        (congrArg (fun A : Matrix (Sigma I ⊕ Sigma I) (Sigma I ⊕ Sigma I) ℝ ↦
          Matrix.fromBlocks g.1.val 0 0 A)
          (symplecticPositiveBlockGroupsEquiv_matrix ε hε c hc hpos g.2)))

private def fullSymplecticPositiveLieProduct (ε : ∀ b, I b → ℝ)
    (hε : ∀ b i, ε b i * ε b i = 1)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (LieAlgebra.Symplectic.sp Z ℝ × ∀ b, unitarySignatureLie (Matrix.diagonal (ε b))) ≃ₗ⁅ℝ⁆
      (LieAlgebra.Symplectic.sp Z ℝ × signedWeightedSymplecticLeviLie
        (fun i : Sigma I ↦ ε i.1 i.2) (fun i : Sigma I ↦ c i.1)) where
  __ := (LinearEquiv.refl ℝ (LieAlgebra.Symplectic.sp Z ℝ)).prodCongr
    (symplecticPositiveBlockLieEquiv ε hε c hc hpos).toLinearEquiv
  map_lie' {X Y} := Prod.ext rfl ((symplecticPositiveBlockLieEquiv ε hε c hc hpos).map_lie X.2 Y.2)

/-- The complete Levi Lie algebra lies in the ORIGINAL real symplectic
Lie algebra and retains all original defining matrices. -/
def fullSymplecticLeviLieEquiv (ε : ∀ b, I b → ℝ)
    (hε : ∀ b i, ε b i * ε b i = 1)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (LieAlgebra.Symplectic.sp Z ℝ × ∀ b, unitarySignatureLie (Matrix.diagonal (ε b))) ≃ₗ⁅ℝ⁆
      originalSymplecticLieCentralizer (fullSymplecticLeviRotation (Z := Z) ε c) :=
  (fullSymplecticPositiveLieProduct ε hε c hc hpos).trans
    (zeroSymplecticCentralizerLieEquiv (Z := Z)
      (fun i : Sigma I ↦ ε i.1 i.2) (fun i : Sigma I ↦ c i.1)
      (fun i ↦ hε i.1 i.2) (fun i ↦ hpos i.1))

theorem fullSymplecticLeviLieEquiv_matrix (ε : ∀ b, I b → ℝ)
    (hε : ∀ b i, ε b i * ε b i = 1)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (X : LieAlgebra.Symplectic.sp Z ℝ × ∀ b, unitarySignatureLie (Matrix.diagonal (ε b))) :
    zeroSymplecticReindex (fullSymplecticLeviLieEquiv ε hε c hc hpos X).val.val =
      Matrix.fromBlocks X.1.val 0 0
        (signedComplexRealification (fun i : Sigma I ↦ ε i.1 i.2) (fun i ↦ hε i.1 i.2)
          (Matrix.blockDiagonal' (fun b ↦ (X.2 b).val))) := by
  have h : fullSymplecticLeviLieEquiv ε hε c hc hpos X =
    zeroSymplecticCentralizerLieEquiv (Z := Z)
    (fun i : Sigma I ↦ ε i.1 i.2) (fun i : Sigma I ↦ c i.1)
    (fun i ↦ hε i.1 i.2) (fun i ↦ hpos i.1)
    (X.1, symplecticPositiveBlockLieEquiv ε hε c hc hpos X.2) := rfl
  exact (congrArg (fun a : originalSymplecticLieCentralizer
      (fullSymplecticLeviRotation (Z := Z) ε c) ↦ zeroSymplecticReindex a.val.val) h).trans
    ((zeroSymplecticCentralizerLieEquiv_matrix (Z := Z)
      (fun i : Sigma I ↦ ε i.1 i.2) (fun i : Sigma I ↦ c i.1)
      (fun i ↦ hε i.1 i.2) (fun i ↦ hpos i.1)
      (X.1, symplecticPositiveBlockLieEquiv ε hε c hc hpos X.2)).trans
        (congrArg (fun A : Matrix (Sigma I ⊕ Sigma I) (Sigma I ⊕ Sigma I) ℝ ↦
          Matrix.fromBlocks X.1.val 0 0 A)
          (symplecticPositiveBlockLieEquiv_matrix ε hε c hc hpos X.2)))

end ClassicalFPP.SectionFour
