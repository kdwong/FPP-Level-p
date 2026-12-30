import AlgebraicFPP.Symplectic.UnitaryInducingOrientations
import AlgebraicFPP.Symplectic.UnitaryWallReflection
import AlgebraicFPP.Symplectic.SimpleEigenvalue
import ClassicalFPP.SectionFourActualUnitaryWitness

/-! Tempered summands in the unitary block principal series. -/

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

open UnitaryBlockDatum Matrix

/-- The sign generators of the tempered R-group are indexed by balanced
odd angular blocks containing a zero split exponent. -/
abbrev UnitaryBlockDatum.Wall (d : UnitaryBlockDatum p q) :=
  {k : Fin d.length // (d.block k).IsParallelogram ∧ ∃ i, (d.block k).exponent i = 0}

namespace UnitaryMatrixCoordinates

/-- An irreducible subquotient having a lowest type of the prescribed
block sizes, angular parameters and exponents, with arbitrary orientations. -/
def PacketMember (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q)
    (X : Representations.{0} P) : Prop :=
  X.IsIrreducible ∧ C.InInducedSeries d X ∧
    ∃ s, (d.orient s).IsValid ∧ F.IsLowestOnModule X (d.orient s).lowestWeight

/-- The joint tempered character determines the selected constituent.
The action of each generator on a determinant line is given by the
localized rank-one operator. These are the R-group and lowest-type
inputs of Wong, Definition 4.7 and Example 4.9. No comparison between
two orientations or value at the singular point is assumed. -/
structure TemperedPacket (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q) where
  reflection : d.Wall → WallReflection
  action : ∀ X, C.PacketMember d X → d.Wall → (X ⟶ X)
  angular : ∀ X (hX : C.PacketMember d X) s, (d.orient s).IsValid →
    F.IsLowestOnModule X (d.orient s).lowestWeight → ∀ k : d.Wall,
    let R := reflection k
    let v := R.vector ((d.orient s).block k.val).shape
    ∃ f : (Fin R.n → ℂ) →ₗ[ℂ] X.V, f v ≠ 0 ∧
      Representations.linearMap (action X hX k) (f v) = f (R.A 0 *ᵥ v)
  separates : ∀ X (hX : C.PacketMember d X) Y (hY : C.PacketMember d Y),
    (∀ k, ∃ c : ℂ, action X hX k = c • 𝟙 X ∧ action Y hY k = c • 𝟙 Y) →
      Nonempty (X ≅ Y)

variable {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}

theorem oriented_member (std : C.IsStandard) (s : Fin d.length → Bool)
    (hd : (d.orient s).IsValid) : C.PacketMember d (F.representation (d.orient s)) :=
  ⟨F.irreducible _ hd,oriented_in_series d s std hd,s,hd,(std.2.2 _ hd).1⟩

namespace TemperedPacket
variable (R : C.TemperedPacket d) {X : Representations.{0} P}

/-- The scalar on the entire simple object is fixed by one angular line. -/
theorem scalar (hX : C.PacketMember d X) (s : Fin d.length → Bool)
    (hs : (d.orient s).IsValid) (hl : F.IsLowestOnModule X (d.orient s).lowestWeight)
    (k : d.Wall) :
    R.action X hX k = WallReflection.eigenvalue ((d.orient s).block k.val).shape • 𝟙 X := by
  obtain ⟨f,hf,he⟩ := R.angular X hX s hs hl k
  refine Representations.scalar_of_eigenvector hX.1 _ _ _ hf ?_
  rw [he,(R.reflection k).angular,map_smul]

include R in
/-- Every two lowest types of the indicated forms in one constituent
have the same sign at each singular block. -/
theorem eigenvalue_eq (hX : C.PacketMember d X) (s t : Fin d.length → Bool)
    (hs : (d.orient s).IsValid) (ht : (d.orient t).IsValid)
    (hl : F.IsLowestOnModule X (d.orient s).lowestWeight)
    (hm : F.IsLowestOnModule X (d.orient t).lowestWeight) (k : d.Wall) :
    WallReflection.eigenvalue ((d.orient s).block k.val).shape =
      WallReflection.eigenvalue ((d.orient t).block k.val).shape := by
  letI : Nontrivial X.V := hX.1.1
  obtain ⟨v,hv⟩ := exists_ne (0 : X.V)
  have e := (R.scalar hX s hs hl k).symm.trans (R.scalar hX t ht hm k)
  have eq := congrArg (fun f : X ⟶ X ↦ Representations.linearMap f v) e
  exact smul_left_injective ℂ hv eq

end TemperedPacket
end UnitaryMatrixCoordinates
end ClassicalFPP
