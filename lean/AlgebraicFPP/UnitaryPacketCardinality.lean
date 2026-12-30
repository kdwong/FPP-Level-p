import AlgebraicFPP.UnitaryMinimumPacket

/-! Counting the isomorphism classes of subquotients of minimum compact norm. -/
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

/-- Isomorphism of simple subquotients in the packet. -/
def packetIsomorphism (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q) :
    Setoid {X : Representations.{0} P // C.PacketMember d X} where
  r X Y := Nonempty (X.val ≅ Y.val)
  iseqv := ⟨fun X ↦ ⟨Iso.refl X.val⟩,fun h ↦ h.map Iso.symm,
    fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

theorem wall_packet (std : C.IsStandard) (hd : d.IsValid) (t : d.Wall → Bool) :
    C.PacketMember d (F.wallModule d t) := by
  let s := d.wallExtension t
  have hs := d.orient_valid hd s
  exact ⟨F.irreducible _ hs,oriented_in_series d s std hs,s,hs,(std.2.2 _ hs).1⟩

/-- The signs on precisely the zero-exponent parallelograms
parametrize the isomorphism classes attaining the minimum. -/
def packetEquiv (std : C.IsStandard) (hd : d.IsValid) :
    (d.Wall → Bool) ≃ Quotient (C.packetIsomorphism d) := by
  let f (t : d.Wall → Bool) : {X : Representations.{0} P // C.PacketMember d X} :=
    ⟨F.wallModule d t,wall_packet std hd t⟩
  refine Equiv.ofBijective (fun t ↦ Quotient.mk (C.packetIsomorphism d) (f t)) ⟨?_,?_⟩
  · intro s t he
    by_contra h
    exact wallModule_distinct std hd s t h (Quotient.exact he)
  intro x
  induction x using Quotient.inductionOn with
  | _ y =>
    obtain ⟨t,⟨e⟩⟩ := y.property.iso_wallModule std hd
    exact ⟨t,Quotient.sound (show Nonempty ((f t).val ≅ y.val) from ⟨e.symm⟩)⟩

theorem card_packet (std : C.IsStandard) (hd : d.IsValid) :
    Nat.card (Quotient (C.packetIsomorphism d)) = 2 ^ Fintype.card d.Wall := by
  rw [Nat.card_congr (packetEquiv std hd).symm,Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_bool]

end UnitaryMatrixCoordinates

end ClassicalFPP
