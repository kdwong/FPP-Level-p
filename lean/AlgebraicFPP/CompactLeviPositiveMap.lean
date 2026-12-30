import AlgebraicFPP.CompactPositiveElement
import ClassicalFPP.CompactLeviPositiveEigenspaces

/-! Positive compact root spaces under a homomorphism of Levi algebras. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.BottomLayerCartan

variable {A g B A₁ g₁ : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁} (U : BottomLayerCartan D Q)

local notation "L" => Q.l.comap P.k.incl

/-- A Lie homomorphism which takes the chosen compact Cartan element
to a dominant element preserves the positive root subalgebra. -/
theorem positive_map_of_dominant
    (hD : D₁.HasKillingNorm) (ρ : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ P₁.k)
    (H : D₁.h) (hρ : ρ (U.tangent D.positiveElement) = H.val)
    (hH : ∀ α : D₁.h.root, 0 < (α.val H).re → 0 < (α.val D₁.positiveElement).re)
    (Y : AlgebraicGroupLieAlgebra ℂ B)
    (hy : Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl) :
    ρ Y ∈ positiveRootSubalgebra D₁.h D₁.positiveElement := by
  let e := U.compactLeviLieEquiv
  let f := ρ.comp e.symm.toLieHom
  have hf : f (U.compactCartanIntoLevi D.positiveElement) = H.val := by
    change ρ (e.symm _) = _
    rw [← U.compactLeviLieEquiv_tangent]
    exact (congrArg ρ (e.symm_apply_apply _)).trans hρ
  have hle : ((positiveRootSubalgebra D.h D.positiveElement).comap (L).incl).toSubmodule ≤
      (positiveRootSubalgebra D₁.h D₁.positiveElement).toSubmodule.comap f.toLinearMap := by
    refine U.compactLeviPositive_le_eigenspaces.trans (iSup₂_le fun z hz X hx ↦ ?_)
    have he : ⁅U.compactCartanIntoLevi D.positiveElement,X⁆ = z • X :=
      Module.End.mem_eigenspace_iff.mp hx
    change f X ∈ (positiveRootSubalgebra D₁.h D₁.positiveElement).toSubmodule
    apply D₁.positive_eigenspace_of_dominant hD H hH z hz
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H.val,f X⁆ = z • f X
    rw [← hf,← LieHom.map_lie,he,map_smul]
  have hm : e Y ∈ (positiveRootSubalgebra D.h D.positiveElement).comap (L).incl := by
    obtain ⟨y,hy,hey⟩ := hy
    have hi : Function.Injective P.k.incl := Subtype.val_injective
    have he : (e Y : P.k) = y :=
      hi ((U.compactLeviLieEquiv_ambient Y).trans hey.symm)
    change (e Y : P.k) ∈ positiveRootSubalgebra D.h D.positiveElement
    rwa [he]
  have h := hle hm
  change ρ (e.symm (e Y)) ∈ positiveRootSubalgebra D₁.h D₁.positiveElement at h
  rwa [e.symm_apply_apply] at h

end ClassicalFPP.BottomLayerCartan
