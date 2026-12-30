import AlgebraicFPP.CompactTypeInclusion
import AlgebraicFPP.Symplectic.UnitaryCommutant

/-! Lowest compact multiplicity in the ordinary unitary packet. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}

namespace UnitaryMatrixCoordinates

/-- On the ordinary unitary group the lowest compact type of the
selected module has multiplicity one. This follows from the multiplicity
in the sum of Langlands images by restriction to the selected summand. -/
theorem TemperedInduction.lowest_once {d : UnitaryBlockDatum p q}
    (T : C.TemperedInduction d) (std : C.IsStandard) (hd : d.IsValid) :
    (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce (F.representation d).coaction := by
  have hX : C.PacketMember d (F.representation d) :=
    oriented_member std (fun _ ↦ false) hd
  obtain ⟨_,ho,_⟩ := (std.2.2 d hd).1
  exact Representations.occursOnce_of_inclusion (T.inclusion _ hX) (T.injective hX)
    _ ho (T.multiplicity (fun _ ↦ false) hd)

end UnitaryMatrixCoordinates

end ClassicalFPP
