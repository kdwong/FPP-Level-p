import AlgebraicFPP.MatrixAdjointPositions
import AlgebraicFPP.UnitaryBorelRootSum
import AlgebraicFPP.UnitaryBorelSpan

/-! The adjoint trace of the actual block Borel in the unitary Levi. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct ComplexConjugate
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

local notation "J" => LieSubalgebra.inclusion Q.borel_le
local notation "q₀" => LieHom.range (J)
local notation "I" => Fin (p+q)

/-- Membership in the real split Borel in the coordinates of the
complexified Levi algebra. -/
theorem split_borel_support (x : g) :
    x ∈ Q.borel ↔ ∀ i j, ¬ d.splitUpper (Q.order i) (Q.order j) →
      Q.splitCoordinates x i j = 0 := by
  rw [Q.borel_entries,Q.split_levi_iff]
  constructor
  · rintro ⟨h₁,h₂⟩ i j hij
    by_cases he : (Q.order i).1 = (Q.order j).1
    · exact h₂ i j (lt_of_not_ge fun h ↦ hij ⟨he,h⟩)
    exact h₁ i j he
  intro h
  exact ⟨fun i j hij ↦ h i j (fun he ↦ hij he.1),
    fun i j hij ↦ h i j (fun he ↦ (not_le.mpr hij) he.2)⟩

/-- The trace of the adjoint action on the Borel is twice the sum
of the half-sums of positive roots of its individual blocks. -/
theorem borel_ad_trace [FiniteDimensional ℂ g] (X : q₀) :
    LinearMap.trace ℂ (q₀) (LieAlgebra.ad ℂ (q₀) X) =
      ∑ i, 2 * (d.splitRho (Q.order i) : ℂ) * Q.splitCoordinates X.val.val i i := by
  let j := (Q.splitCoordinates.toLieHom.comp Q.levi.incl).comp (q₀).incl
  have hi : Function.Injective j :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (Q.splitCoordinates.injective h))
  refine (CompactMultiplicity.trace_ad_of_positions j hi
    (fun i k ↦ d.splitUpper (Q.order i) (Q.order k)) ?_ ?_ X).trans
      (d.split_upper_trace Q.order (fun i ↦ Q.splitCoordinates X.val.val i i))
  · intro Y i k hik
    obtain ⟨y,hy⟩ := Y.property
    have he : Y.val.val ∈ Q.borel :=
      (show y.val = Y.val.val from congrArg Subtype.val hy) ▸ y.property
    exact (Q.split_borel_support Y.val.val).mp he i k hik
  intro i k hik
  let Y := Q.splitCoordinates.symm (Matrix.single i k 1)
  have he : Q.splitCoordinates Y = Matrix.single i k 1 := Q.splitCoordinates.apply_symm_apply _
  have hY : Y ∈ Q.borel := by
    apply (Q.split_borel_support Y).mpr
    intro a b hab
    rw [he,Matrix.single_apply,if_neg]
    rintro ⟨rfl,rfl⟩
    exact hab hik
  let y : Q.borel := ⟨Y,hY⟩
  exact ⟨⟨(J) y,y,rfl⟩,he⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
