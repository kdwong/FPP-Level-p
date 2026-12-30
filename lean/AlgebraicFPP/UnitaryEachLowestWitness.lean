import AlgebraicFPP.UnitaryPacketLowestTypes
import AlgebraicFPP.UnitaryStandardTheorems
import ClassicalFPP.SectionFourActualUnitaryPredicateTransport

/-! The directional witness for any lowest compact type of the same simple module. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}
open Representations UnitarySection

/-- A lowest type of an actual simple constituent selects an orientation
of the datum. The isomorphism is chosen with this lowest type prescribed. -/
theorem PacketMember.with_lowest (hX : C.PacketMember d X)
    (std : C.IsStandard) (hd : d.IsValid) (μ : UnitaryWeight p q)
    (hl : F.IsLowestOnModule X μ) :
    ∃ s : Fin d.length → Bool, μ = (d.orient s).lowestWeight ∧
      Nonempty (F.representation (d.orient s) ≅ X) := by
  have hcost := hX.minimum_cost std hd μ hl
  obtain ⟨hμ,ho,_⟩ := hl
  obtain ⟨s,rfl⟩ := (hX.2.1.minimum_type std.1 hd μ hμ ho hcost.le).1
  obtain ⟨e⟩ := hX.2.1.iso_of_occurrence std hd hX.1 s ho
  exact ⟨s,rfl,⟨e.symm⟩⟩

/-- Theorem 3.1 (U1) for every choice of lowest type on the given module,
with its given form. The block contents, sizes and exponents are unchanged
by the orientation selected by the lowest type. -/
theorem PacketMember.witness_for_each_lowest (hX : C.PacketMember d X)
    (std : C.IsStandard) (hd : d.IsValid) (hc : d.IsFundamental)
    {ℓ h : ℝ} (hg : d.HasGap ℓ h)
    (H : X.InvariantHermitianForm F.conjugation) (hn : H.toForm.Nondegenerate)
    (μ : UnitaryWeight p q) (hl : F.IsLowestOnModule X μ)
    (hp : F.PositiveOnModule X H μ) :
    ∃ ε i j, F.DirectionalWitnessOnModule X H μ ε i j := by
  obtain ⟨s,rfl,⟨e⟩⟩ := hX.with_lowest std hd μ hl
  have hs := d.orient_valid hd s
  have hp' := (F.positiveOnModule_pullback_pairIso_iff e H _).mpr hp
  obtain ⟨ε,i,j,hw⟩ := fundamental_of_standard std (d.orient s) (H.pullback e.hom)
    ℓ h hs hc (invariantForm_pullback_pairIso_nondegenerate e H hn)
    (std.2.2 _ hs).1 hp' hg
  exact ⟨ε,i,j,(F.directionalWitnessOnModule_pullback_pairIso_iff e H _ ε i j).mp hw⟩

end UnitaryMatrixCoordinates

end ClassicalFPP
