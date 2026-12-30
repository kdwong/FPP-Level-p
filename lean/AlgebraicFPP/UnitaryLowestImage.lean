import AlgebraicFPP.UnitaryLowestProjection
import AlgebraicFPP.UnitaryBlockConnected
import AlgebraicFPP.Symplectic.ConnectedSimpleQuotient

/-! Selection of an irreducible image without fixing a tempered summand in advance. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

open Langlands.HarishChandra
variable {Q : C.BlockInductionCoordinates d B D}
  {hd : d.IsValid} {Z : Representations.{0} Q.leviPair}

/-- One of the summands detects a given nonzero lowest line.
Its irreducible image still detects that line. -/
theorem LowestLineImages.simple_map
    (S : Q.LowestLineImages hd Z) {v : Z.V} (hv : Q.LowestCompactLine hd Z v) :
    ∃ (Y : Representations.{0} Q.leviPair) (f : Z.V →ₗ[ℂ] Y.V),
      Y.IsIrreducible ∧ (∀ x z, f (Z.action x z) = Y.action x (f z)) ∧ f v ≠ 0 := by
  have he : ∃ i, linearMap (S.projection i) v ≠ 0 := by
    by_contra! h
    apply hv.1
    exact (S.decomposition v).symm.trans (Finset.sum_eq_zero fun i _ ↦ by rw [h,map_zero])
  obtain ⟨i,hi⟩ := he
  let p₀ := linearMap (S.projection i)
  let i₀ := linearMap (S.inclusion i)
  have hl : Function.LeftInverse p₀ i₀ := fun w ↦
    LinearMap.congr_fun (congrArg linearMap (S.retract i)) w
  have hm := hv.project p₀ (GK.lie (S.projection i)) i₀ (GK.lie (S.inclusion i))
    hl.injective hi
  refine ⟨S.image i,(linearMap (S.map i)).comp p₀,S.simple i,?_,S.retains i _ hm⟩
  intro x z
  exact (congrArg (linearMap (S.map i)) (GK.lie (S.projection i) x z)).trans
    (GK.lie (S.map i) x _)

/-- Every nonzero vector in a simple module of a connected pair
generates its underlying Lie module. -/
theorem generates_of_connected_simple
    (Y : Representations.{0} Q.leviPair) (hY : Y.IsIrreducible)
    (v : Y.V) (hv : v ≠ 0) (T : Submodule ℂ Y.V)
    (hs : ∀ X y, y ∈ T → Y.action X y ∈ T) (ht : v ∈ T) : T = ⊤ := by
  let H := Q.leviPairPresentation
  letI := H.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
    FiniteDimensional.of_injective Q.leviPair.inclusion.toLinearMap H.injective
  letI : LieRingModule Q.levi Y.V := LieRingModule.compLieHom Y.V Y.action
  letI : LieModule ℂ Q.levi Y.V := LieModule.compLieHom Y.V Y.action
  letI : LieModule.IsIrreducible ℂ Q.levi Y.V :=
    Y.lieIrreducible_of_connected H.separates Q.connected hY
  let U : LieSubmodule ℂ Q.levi Y.V := { T with lie_mem := fun {x y} h ↦ hs x y h }
  rcases IsSimpleOrder.eq_bot_or_eq_top U with h|h
  · have h₀ : T = ⊥ := congrArg LieSubmodule.toSubmodule h
    exact (hv (by simpa [h₀] using ht)).elim
  exact congrArg LieSubmodule.toSubmodule h

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
