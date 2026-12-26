import ClassicalFPP.SectionSixResidualRoots

/-! The literal residual highest weight and positive-root annihilation. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace ClassicalFPP.SectionSix

abbrev gradingCentralizerEigenspace
    {𝔤 V : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
    (H : 𝔤) (z : ℂ) :=
  gradingEigenspace (V := V) (gradingCentralizer H) H z (fun _ hX ↦ hX)

theorem lieModule_irreducible_comp_surjective
    {L₁ L₂ V : Type*} [LieRing L₁] [LieAlgebra ℂ L₁] [LieRing L₂] [LieAlgebra ℂ L₂]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L₂ V] [LieModule ℂ L₂ V]
    [LieModule.IsIrreducible ℂ L₂ V] (f : L₁ →ₗ⁅ℂ⁆ L₂) (hf : Function.Surjective f) :
    letI := LieRingModule.compLieHom V f
    letI := LieModule.compLieHom V f
    LieModule.IsIrreducible ℂ L₁ V := by
  letI := LieRingModule.compLieHom V f
  letI := LieModule.compLieHom V f
  letI : Nontrivial V := LieModule.nontrivial_of_isIrreducible ℂ L₂ V
  apply LieModule.IsIrreducible.mk
  intro N hN
  let M : LieSubmodule ℂ L₂ V :=
    { N.toSubmodule with
      lie_mem := by
        intro X v hv
        obtain ⟨Y, rfl⟩ := hf X
        exact N.lie_mem (x := Y) hv }
  have hM : M ≠ ⊥ := by
    intro he
    exact hN (LieSubmodule.toSubmodule_injective
      (congrArg (fun A : LieSubmodule ℂ L₂ V ↦ A.toSubmodule) he))
  exact LieSubmodule.toSubmodule_injective
    (congrArg (fun A : LieSubmodule ℂ L₂ V ↦ A.toSubmodule)
      ((eq_bot_or_eq_top M).resolve_left hM))

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]
  (opp : J → J) (ho : Function.Involutive opp)
  (g : J → ℝ) (hg : ∀ i, g (opp i) = -g i)

local notation "Z" => OrthogonalZeroIndex g
local notation "L[" σ "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix σ)
local notation "LZ" => skewAdjointMatricesLieSubalgebra
  (orthogonalPairingMatrix (orthogonalZeroOpposite opp g hg))
local notation "G" => orthogonalRealGradingElement opp ho g hg
local notation "R" => orthogonalResidualLevi opp ho g hg

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [vRing : LieRingModule L[opp] V] [vModule : LieModule ℂ L[opp] V]

local notation "E[" z "]" => gradingCentralizerEigenspace (V := V) G z

def orthogonalResidualAction (z : ℂ) : LZ →ₗ⁅ℂ⁆ Module.End ℂ E[z] :=
  (LieModule.toEnd ℂ R E[z]).comp (orthogonalResidualLieEquiv opp ho g hg).symm.toLieHom

theorem orthogonalResidualAction_apply (z : ℂ) (X : LZ) (w : E[z]) :
    (orthogonalResidualAction opp ho g hg z X w : V) =
      ⁅orthogonalResidualInclusion opp ho g hg X, (w : V)⁆ := rfl

theorem orthogonalResidualAction_rootVector (z : ℂ) (i j : Z) (w : E[z]) :
    (orthogonalResidualAction opp ho g hg z
      (orthogonalPairingRootVector (orthogonalZeroOpposite opp g hg)
        (orthogonalZeroOpposite_involutive opp ho g hg) i j) w : V) =
      ⁅orthogonalPairingRootVector opp ho i.val j.val, (w : V)⁆ := by
  rw [orthogonalResidualAction_apply, orthogonalResidualInclusion_rootVector]

theorem orthogonalResidualAction_positive_annihilation (z : ℂ)
    (h : J → ℝ) (v : V) (hvG : v ∈ (LieModule.toEnd ℂ L[opp] V G).eigenspace z)
    (hpos : ∀ i j, h j < h i → ⁅orthogonalPairingRootVector opp ho i j, v⁆ = 0) :
    ∀ i j : Z, h j.val < h i.val →
      orthogonalResidualAction opp ho g hg z
        (orthogonalPairingRootVector (orthogonalZeroOpposite opp g hg)
          (orthogonalZeroOpposite_involutive opp ho g hg) i j) (⟨v, hvG⟩ : E[z]) = 0 := by
  intro i j hij
  apply Subtype.ext
  rw [orthogonalResidualAction_rootVector]
  exact hpos i.val j.val hij

theorem orthogonalResidualAction_diagonal_eigenline (z : ℂ)
    (v : V) (hvG : v ∈ (LieModule.toEnd ℂ L[opp] V G).eigenspace z)
    (hdiag : ∀ (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i),
      ∃ c : ℂ, ⁅orthogonalPairingDiagonal opp ho a ha, v⁆ = c • v)
    (a : Z → ℂ) (ha : ∀ i, a (orthogonalZeroOpposite opp g hg i) = -a i) :
    ∃ c : ℂ, orthogonalResidualAction opp ho g hg z
      (orthogonalPairingDiagonal (orthogonalZeroOpposite opp g hg)
        (orthogonalZeroOpposite_involutive opp ho g hg) a ha) (⟨v, hvG⟩ : E[z]) =
      c • (⟨v, hvG⟩ : E[z]) := by
  obtain ⟨c, hc⟩ := hdiag (zeroExtendDiagonal g a) (zeroExtendDiagonal_antisymmetric opp g hg a ha)
  refine ⟨c, ?_⟩
  apply Subtype.ext
  rw [orthogonalResidualAction_apply, orthogonalResidualInclusion_diagonal]
  exact hc

theorem orthogonalResidualAction_coordinate_weight (z : ℂ)
    (v : V) (hvG : v ∈ (LieModule.toEnd ℂ L[opp] V G).eigenspace z)
    (wt : J → ℂ) (hcoord : ∀ i, ⁅orthogonalPairingRootVector opp ho i i, v⁆ = wt i • v) :
    ∀ i : Z, orthogonalResidualAction opp ho g hg z
      (orthogonalPairingRootVector (orthogonalZeroOpposite opp g hg)
        (orthogonalZeroOpposite_involutive opp ho g hg) i i) (⟨v, hvG⟩ : E[z]) =
      wt i.val • (⟨v, hvG⟩ : E[z]) := by
  intro i
  apply Subtype.ext
  rw [orthogonalResidualAction_rootVector]
  exact hcoord i.val

theorem orthogonalResidualOrder_antisymmetric
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) :
    ∀ i : Z, h (orthogonalZeroOpposite opp g hg i).val = -h i.val := fun i ↦ hh i.val

theorem orthogonalResidualOrder_injective (h : J → ℝ) (hh : Function.Injective h) :
    Function.Injective (fun i : Z ↦ h i.val) := hh.comp Subtype.coe_injective

theorem orthogonalResidualSpace_irreducible [LieModule.IsIrreducible ℂ L[opp] V]
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) (hinj : Function.Injective h)
    (hmono : ∀ i j, h i < h j → g i ≤ g j)
    (hiso : ∀ i j, g i ≠ 0 → g i = g j → i = j)
    (v : V) (hv : v ≠ 0)
    (hdiag : ∀ (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i),
      ∃ c : ℂ, ⁅orthogonalPairingDiagonal opp ho a ha, v⁆ = c • v)
    (hpos : ∀ i j, h j < h i → ⁅orthogonalPairingRootVector opp ho i j, v⁆ = 0)
    (z : ℂ) (hvG : ⁅G, v⁆ = z • v) :
    letI := LieRingModule.compLieHom E[z] (orthogonalResidualLieEquiv opp ho g hg).symm.toLieHom
    letI := LieModule.compLieHom E[z] (orthogonalResidualLieEquiv opp ho g hg).symm.toLieHom
    LieModule.IsIrreducible ℂ LZ E[z] := by
  letI : LieModule.IsIrreducible ℂ R E[z] :=
    orthogonal_highest_eigenspace_residual_irreducible opp ho g hg h hh hinj hmono hiso
      v hv hdiag hpos z hvG
  exact lieModule_irreducible_comp_surjective (orthogonalResidualLieEquiv opp ho g hg).symm.toLieHom
    (orthogonalResidualLieEquiv opp ho g hg).symm.surjective

end ClassicalFPP.SectionSix
