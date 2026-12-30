import AlgebraicFPP.UnitarySingularParabolic
import AlgebraicFPP.UnitarySingularCorner
import AlgebraicFPP.UnitaryAngularFunctional
import AlgebraicFPP.UnitaryBorelAdjointTrace

/-! A Borel-stable subspace at the wall of the principal series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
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

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant

variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open UnitarySingular

/-- At a zero split exponent, evaluation on the Borel makes the
upper space for the adjacent projection stable under the Borel. -/
theorem adjacent_stability (hb : (d.block k).topSize = (d.block k).bottomSize)
    (i : Fin (r)) (hi : i.val + 1 = (r)) (hz : (d.block k).exponent i = 0)
    (s : ℂ) (hs : s*s = 1) (ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V)
    (f : V →ₗ[ℂ] ℂ) (hf : Q.BorelEvaluation ρ f) :
    let U := upperSpace (ρ (Q.definiteUnit k s s i i)) f ((d.leviContent k : ℂ) + 1/2)
    ∀ x ∈ (LieSubalgebra.inclusion Q.borel_le).range.toSubmodule,
      ∀ u ∈ U, ρ x u ∈ U := by
  let S := adjacent d Q.order k hb i hi
  let T := corner d Q.order k hb i hi s hs
  let j := Q.splitCoordinates.toLieHom.comp Q.levi.incl
  have hj : Function.Injective j := fun _ _ e ↦ Subtype.ext (Q.splitCoordinates.injective e)
  have he (x : Q.levi) (hx : S.Upper (j x)) (v : V) :
      f (ρ x v) = (∑ y, diagonalParameter d Q.order y * j x y y) * f v :=
    hf x ⟨x.val,(Q.split_borel_support x.val).mpr hx⟩ rfl v
  have hL (Y : M) (hY : S.Supported Y) : ∃ y, j y = Y := by
    refine ⟨⟨Q.splitCoordinates.symm Y,?_⟩,Q.splitCoordinates.apply_symm_apply Y⟩
    rw [Q.split_levi_iff,Q.splitCoordinates.apply_symm_apply]
    exact fun x y h ↦ hY x y (fun e ↦ h e.1)
  intro U x hx
  obtain ⟨b,rfl⟩ := hx
  have hu : S.Upper (j (LieSubalgebra.inclusion Q.borel_le b)) :=
    (Q.split_borel_support b.val).mp b.property
  have ht := T.stable j hj ρ (Q.definiteUnit k s s i i)
    (Q.split_definiteUnit k s s i i) (diagonalParameter d Q.order) f he hL _ hu.supported
  rw [adjacent_weight d Q.order k hb i hi hz] at ht
  exact ht

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
