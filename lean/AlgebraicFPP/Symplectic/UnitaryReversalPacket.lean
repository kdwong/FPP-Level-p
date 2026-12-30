import AlgebraicFPP.Symplectic.UnitaryTemperedPacket

/-! Parallelogram reversal via the joint character of the tempered reflections. -/

noncomputable section
open CategoryTheory ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}


namespace UnitaryMatrixCoordinates.TemperedPacket
open UnitaryBlockDatum

variable {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    (R : C.TemperedPacket d) (std : C.IsStandard) (hd : d.IsValid)

include R std hd

/-- Joint equality of the signs implies equality of the selected
irreducible modules even if several blocks change orientation. -/
theorem iso_of_agreement (s : Fin d.length → Bool) (hs : (d.orient s).IsValid)
    (agree : ∀ k : d.Wall, s k.val = false) :
    Nonempty (F.representation d ≅ F.representation (d.orient s)) := by
  have hX : C.PacketMember d (F.representation d) := oriented_member (d := d) std (fun _ ↦ false) hd
  have hY := oriented_member (d := d) std s hs
  apply R.separates _ hX _ hY
  intro k
  refine ⟨_,R.scalar hX (fun _ ↦ false) hd (std.2.2 _ hd).1 k,?_⟩
  rw [R.scalar hY s hs (std.2.2 _ hs).1 k]
  simp [orient,agree k]

theorem positive (k : Fin d.length) (hx : ∀ i, 0 < (d.block k).exponent i) :
    Nonempty (F.representation d ≅ F.representation (d.reversed k)) := by
  have hs := unitaryDatum_reversed_isValid d k hd
  rw [← orient_one] at hs ⊢
  apply R.iso_of_agreement std hd _ hs
  rintro ⟨j,hj,⟨i,hi⟩⟩
  have hne : j ≠ k := by
    intro he
    subst j
    exact (hx i).ne' hi
  simp [hne]

theorem singular (k : Fin d.length) (hk : (d.block k).IsParallelogram)
    (hx : ∃ i, (d.block k).exponent i = 0) : ¬F.IsLowest d (d.reversed k).lowestWeight := by
  intro hl
  have hX : C.PacketMember d (F.representation d) := oriented_member (d := d) std (fun _ ↦ false) hd
  have hs := unitaryDatum_reversed_isValid d k hd
  rw [← orient_one] at hs hl
  have he := R.eigenvalue_eq hX (fun _ ↦ false) _ hd hs (std.2.2 _ hd).1 hl ⟨k,hk,hx⟩
  apply WallReflection.reversed (d.block k) hk
  simpa [orient] using he

end UnitaryMatrixCoordinates.TemperedPacket
end ClassicalFPP
