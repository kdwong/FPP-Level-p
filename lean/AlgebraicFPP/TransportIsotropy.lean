import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CoordinateCompact
import ClassicalFPP.CartanNoncompactCoaction
import ClassicalFPP.RationalFirstLevel

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule RationalComodule SectionTen TauCeti.Comodule
open scoped Classical

namespace CompactWeightData
variable {A g h : Type} [CommRing A] [HopfAlgebra ℝ A] 
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g} {Q : CartanPair A h}
  [rP : P.pairCoordinates.Presentation] [rQ : Q.pairCoordinates.Presentation]
  {j : (ℂ ⊗[ℝ] h) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g)}
  (i : Identifies P.pairCoordinates Q.pairCoordinates (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)) j)
  (D : CompactWeightData Q) (W : CompactWeightData P)

local notation "K" => ℂ ⊗[ℝ] A

include i

/-- The noncompact summands correspond, since each is the Killing
orthogonal complement of the compact Lie algebra. -/
theorem noncompact_iff (x : ℂ ⊗[ℝ] h) : j x ∈ P.p ↔ x ∈ Q.p := by
  rw [P.mem_noncompact_iff_killingForm_compact_zero, Q.mem_noncompact_iff_killingForm_compact_zero]
  have h (T : Q.k) :
      killingForm ℂ (ℂ ⊗[ℝ] g) (j x) (i.compactLie T).val =
        killingForm ℂ (ℂ ⊗[ℝ] h) x T.val :=
    killingForm_of_equiv_apply j x T.val
  constructor
  · exact fun a T ↦ (h T).symm.trans (a _)
  · intro a T
    obtain ⟨Y,rfl⟩ := i.compactLie.surjective T
    exact (h Y).trans (a _)

theorem noncompact_map :
    letI := Q.adjoint
    letI := P.adjoint
    ∃ e : D.noncompact ≃ₗ[ℂ] W.noncompact,
      ∀ x, (e x).val = j x.val := by
  letI := Q.adjoint
  letI := P.adjoint
  have hm (x : ℂ ⊗[ℝ] h) : j x ∈ W.noncompact.toSubmodule ↔ x ∈ D.noncompact.toSubmodule := by
    rw [W.noncompact_carrier,D.noncompact_carrier]
    exact noncompact_iff i x
  let f : D.noncompact →ₗ[ℂ] W.noncompact :=
    (j.toLinearEquiv.toLinearMap.comp D.noncompact.toSubmodule.subtype).codRestrict
      W.noncompact.toSubmodule fun x ↦ (hm x.val).mpr x.property
  have hb : Function.Bijective f := by
    constructor
    · exact fun x y h ↦ Subtype.ext (j.injective (congrArg Subtype.val h))
    · intro y
      refine ⟨⟨j.symm y.val,(hm _).mp ?_⟩,Subtype.ext (j.apply_symm_apply _)⟩
      rw [LieEquiv.apply_symm_apply]
      exact y.property
  exact ⟨LinearEquiv.ofBijective f hb,fun _ ↦ rfl⟩

end CompactWeightData
end ClassicalFPP
