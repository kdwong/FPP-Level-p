import AlgebraicFPP.Symplectic.UnitaryTemperedPacket
import AlgebraicFPP.Symplectic.JointCommutant
import AlgebraicFPP.Symplectic.SimpleSummand

/-! The commuting endomorphisms on the sum of Langlands images. -/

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

namespace UnitaryMatrixCoordinates

/-- The normalized sign changes act on the common sum of the images.
Generation of the commutant is the commuting-algebra theorem of
Knapp and Stein. The simple summands and their compact multiplicities
are specified independently of the signs of the angular lines. -/
structure TemperedInduction (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q) where
  image : Representations.{0} P
  inclusion : ∀ X, C.PacketMember d X → (X ⟶ image)
  projection : ∀ X, C.PacketMember d X → (image ⟶ X)
  retract : ∀ X hX, inclusion X hX ≫ projection X hX = 𝟙 X
  operator : d.Wall → (image ⟶ image)
  generated : Representations.GeneratesCommutant operator
  multiplicity : ∀ s (hs : (d.orient s).IsValid),
    let τ := F.compactType (d.orient s).lowestWeight hs.2.2.2.2.2.2
    letI := τ.action
    letI := image.coaction
    Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) image.V) = 1
  reflection : d.Wall → WallReflection
  angular : ∀ s (hs : (d.orient s).IsValid) (k : d.Wall),
    let τ := F.compactType (d.orient s).lowestWeight hs.2.2.2.2.2.2
    let R := reflection k
    let v := R.vector ((d.orient s).block k.val).shape
    ∃ f : (Fin R.n → ℂ) →ₗ[ℂ] image.V, f v ≠ 0 ∧ f v ∈ τ.isotypic image.coaction ∧
      Representations.linearMap (operator k) (f v) = f (R.A 0 *ᵥ v)

namespace TemperedInduction
open Representations
variable {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q} (T : C.TemperedInduction d)
    {X : Representations.{0} P} (hX : C.PacketMember d X)

theorem projection_inclusion (x : X.V) :
    linearMap (T.projection X hX) (linearMap (T.inclusion X hX) x) = x :=
  LinearMap.congr_fun (congrArg linearMap (T.retract X hX)) x

theorem injective : Function.Injective (linearMap (T.inclusion X hX)) :=
  Function.LeftInverse.injective (g := linearMap (T.projection X hX)) (T.projection_inclusion hX)

/-- The compact line lies in each summand containing its compact type. -/
theorem line_in_summand (s : Fin d.length → Bool) (hs : (d.orient s).IsValid)
    (hl : F.IsLowestOnModule X (d.orient s).lowestWeight) (k : d.Wall) :
    let R := T.reflection k
    let v := R.vector ((d.orient s).block k.val).shape
    ∃ (f : (Fin R.n → ℂ) →ₗ[ℂ] T.image.V) (x : X.V), x ≠ 0 ∧
      linearMap (T.inclusion X hX) x = f v ∧ linearMap (T.operator k) (f v) = f (R.A 0 *ᵥ v) := by
  obtain ⟨_,ho,_⟩ := hl
  obtain ⟨f,hf,hm,he⟩ := T.angular s hs k
  obtain ⟨x,hx⟩ := isotypic_le_inclusion _ (T.injective hX) _ ho (T.multiplicity s hs) hm
  refine ⟨f,x,?_,hx,he⟩
  intro eq
  exact hf (hx.symm.trans (by rw [eq,map_zero]))

/-- An angular eigenvalue is the scalar on the entire simple summand. -/
theorem character (s : Fin d.length → Bool) (hs : (d.orient s).IsValid)
    (hl : F.IsLowestOnModule X (d.orient s).lowestWeight) (k : d.Wall) (y : X.V) :
    linearMap (T.operator k) (linearMap (T.inclusion X hX) y) =
      WallReflection.eigenvalue ((d.orient s).block k.val).shape • linearMap (T.inclusion X hX) y := by
  obtain ⟨f,x,hx,hv,he⟩ := T.line_in_summand hX s hs hl k
  refine eigen_on_simple_submodule hX.1 _ _ _ x hx ?_ y
  rw [hv,he,(T.reflection k).angular,map_smul]

end TemperedInduction
end UnitaryMatrixCoordinates
end ClassicalFPP
