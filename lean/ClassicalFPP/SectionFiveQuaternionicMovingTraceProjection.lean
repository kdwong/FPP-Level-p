import ClassicalFPP.SectionFiveQuaternionicMovingBlockTrace
import ClassicalFPP.SectionFiveQuaternionicOrdinaryProjection
import ClassicalFPP.DiagonalAdjointTrace

/-! The actual moving functional agrees with the original parabolic line-trace differential. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 75000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi quaternionicResidualOrdinaryRadical

variable {s : ℕ} (m : ℕ) (I : Finset (Fin s))
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "K" => A ⊕ A
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε (signaturePlaneSign_square _ _)
local notation "Q" => quaternionicOrdinaryCanonicalLieEquiv s m
local notation "Φ" => (E).trans (Q)
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "u" => quaternionicResidualOrdinaryRadical s m d
local notation "π" => quaternionicResidualOrdinaryLeviProjection s m d

private theorem fineLevi_le_parabolic : L ≤ q := by
  unfold quaternionicResidualOrdinaryLevi
  exact adjointCentralizer_le_nonnegative H

/-- Every nonzero adjoint weight of the original fine split element
is annihilated by the actual moving trace. -/
theorem quaternionicMovingBlockTrace_zero_of_adjoint_weight
    (X : g) (r : ℝ) (hr : r ≠ 0) (hX : ⁅H, X⁆ = (r : ℂ) • X) :
    quaternionicMovingBlockTrace m I X = 0 := by
  have hH : ((Φ) H).val = Matrix.diagonal (fun i ↦
      (quaternionicOrdinaryCanonicalSplitEigenvalues s m d i : ℂ)) := by
    change ((Q) (quaternionicSymplecticComplexificationMap ε H)).val = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
    exact quaternionicOrdinaryCanonicalLieEquiv_split s m d
  have he : ⁅(Φ) H, (Φ) X⁆ = (r : ℂ) • (Φ) X :=
    ((Φ).map_lie H X).symm.trans ((congrArg (Φ) hX).trans ((Φ).map_smul _ _))
  have hm := congrArg (fun Y : LieAlgebra.Symplectic.sp A ℂ ↦ Y.val) he
  change ((Φ) H).val * ((Φ) X).val - ((Φ) X).val * ((Φ) H).val =
    (r : ℂ) • ((Φ) X).val at hm
  rw [hH] at hm
  unfold quaternionicMovingBlockTrace quaternionicMovingBlockProjection
  change Matrix.trace (Matrix.diagonal _ * ((Φ) X).val) = 0
  exact matrix_diagonal_trace_zero_of_nonzero_adjoint_weight _ _ _ (r : ℂ)
    (Complex.ofReal_ne_zero.mpr hr) hm

/-- The original positive radical is annihilated by the moving
functional, by its already established adjoint eigenspace decomposition. -/
theorem quaternionicMovingBlockTrace_radical_zero (X : g) (hX : X ∈ u) :
    quaternionicMovingBlockTrace m I X = 0 := by
  have hu : (u).toSubmodule ≤ (quaternionicMovingBlockTrace m I).ker := by
    rw [quaternionicResidualOrdinaryRadical_eigenspaces]
    refine iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    intro Y hY
    exact quaternionicMovingBlockTrace_zero_of_adjoint_weight m I Y r (ne_of_gt hr)
      (Module.End.mem_eigenspace_iff.mp hY)
  exact hu hX

/-- Evaluation on the actual ordinary parabolic agrees with the sum of
the original line traces after its prescribed Levi projection. -/
theorem quaternionicMovingBlockTrace_parabolic (X : q) :
    quaternionicMovingBlockTrace m I X.val =
      ∑ i ∈ I, quaternionicResidualRegularFibreTrace s m i ((π) X) := by
  have hsplit : ∃ (Z : L) (W : u), X.val = Z.val + W.val :=
    quaternionicResidualOrdinary_exists_split s m d X
  obtain ⟨Z, W, hX⟩ := hsplit
  let Zq : q := ⟨Z.val, fineLevi_le_parabolic m Z.property⟩
  let Wq : q := ⟨W.val, quaternionicResidualOrdinaryRadical_le_parabolic s m d W.property⟩
  have hs : X = Zq + Wq := Subtype.ext hX
  have hZ : (π) Zq = Z := quaternionicResidualOrdinaryLeviProjection_left s m d Z
  have hW : (π) Wq = 0 := (quaternionicResidualOrdinaryLeviProjection_kernel s m d Wq).mpr W.property
  have hp : (π) X = Z := by
    exact (congrArg (π) hs).trans (((π).map_add Zq Wq).trans
      ((congrArg₂ (fun a b : L ↦ a + b) hZ hW).trans (add_zero Z)))
  calc
    _ = quaternionicMovingBlockTrace m I Z.val + quaternionicMovingBlockTrace m I W.val :=
      (congrArg (quaternionicMovingBlockTrace m I) hX).trans
        ((quaternionicMovingBlockTrace m I).map_add _ _)
    _ = quaternionicMovingBlockTrace m I Z.val :=
      (congrArg (fun z : ℂ ↦ quaternionicMovingBlockTrace m I Z.val + z)
        (quaternionicMovingBlockTrace_radical_zero m I W.val W.property)).trans (add_zero _)
    _ = ∑ i ∈ I, quaternionicResidualRegularFibreTrace s m i Z :=
      quaternionicMovingBlockTrace_original m I Z
    _ = _ := congrArg (fun Y : L ↦ ∑ i ∈ I, quaternionicResidualRegularFibreTrace s m i Y) hp.symm

end ClassicalFPP.SectionFive
