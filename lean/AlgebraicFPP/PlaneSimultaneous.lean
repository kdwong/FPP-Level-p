import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpecialFactor

/-! The connected simultaneous_lift rotation subgroup in the compact group. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 146000
set_option maxRecDepth 2600

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven.PlaneEnd
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {Q : Matrix J J ℂ}

namespace PairedFrame
variable (P : PairedFrame Q (Fin n × Bool))

open RationalComodule PlaneRotation CompactFactor ABPTV
variable {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) (J → ℂ))
local notation "A₁" => ℂ ⊗[ℝ] A₀
local notation "𝔞" => AlgebraicGroupLieAlgebra ℂ (A₁)


open SectionSeven.Axes
local notation "ι" => Fin n × Bool
local notation "T₀" => DiagonalLaurentCoordinate (Fin n)

local notation "S" => (P.paired c : Set (𝔞))
local notation "C" => ℂ ⊗[ℝ] coordinate (A := A₀) (S)
local notation "π₁" => CompactFactor.restrict (A := A₀) (S)
local notation "𝔠" => AlgebraicGroupLieAlgebra ℂ (C)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀))]

inductive Simultaneous : Prop where
  | of_group {B : Type} [CommRing B] [HopfAlgebra ℝ B] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
      [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B))]
      (H : CompactRealization B) (hc : ∀ x : ℂ ⊗[ℝ] B, x*x=x → x=0 ∨ x=1)
      (π : (A₁) →ₐc[ℂ] (ℂ ⊗[ℝ] B)) (hπ : Function.Surjective π)
      (a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) ((ι) → ℂ)) (ha : Special a)
      (range : ∀ Y : Matrix (ι) (ι) ℂ, (∃ D, deriv a D = Y) ↔ Yᵀ = -Y)
      (t : ∀ D, deriv c (coordinateTangentMap π D) = P.spread (deriv a D))
      (e : ∀ p, array c (pointPullback π p) = P.along (array a p)) : Simultaneous

theorem of_subgroup {B : Type} [CommRing B] [HopfAlgebra ℝ B] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
    (H : CompactRealization B) (hc : ∀ x : ℂ ⊗[ℝ] B, x*x=x → x=0 ∨ x=1)
    (π : (A₁) →ₐc[ℂ] (ℂ ⊗[ℝ] B)) (hπ : Function.Surjective π)
    (hm : ∀ D, coordinateTangentMap π D ∈ P.paired c)
    (hl : ∀ D ∈ P.paired c, ∃ E, coordinateTangentMap π E = D)
    (hi : Function.Injective (deriv c))
    (ho : ∀ Y : Matrix (ι) (ι) ℂ, Yᵀ = -Y → ∃ D, deriv c D = P.spread Y)
    (s : (A₁) →ₐc[ℂ] T₀)
    (ht : ∀ i, deriv c (coordinateTangentMap s (diagonalLaurentTangent i)) =
      P.spread (Complex.I • skewUnit (i,true) (i,false)))
    (hfac : ∃ r : (ℂ ⊗[ℝ] B) →ₐc[ℂ] T₀, r.comp π = s) : P.Simultaneous c := by
  have hj := SectionFour.coordinateTangentMap_injective_of_surjective π hπ
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)) :=
    FiniteDimensional.of_injective (coordinateTangentMap π).toLinearMap hj
  obtain ⟨r,rfl⟩ := hfac
  have hL (Y : Matrix (ι) (ι) ℂ) (hY : Yᵀ = -Y) :
      ∃ D, deriv c (coordinateTangentMap π D) = P.spread Y := by
    obtain ⟨D,hD⟩ := ho Y hY
    obtain ⟨E,hE⟩ := hl D ⟨Y,hY,hD⟩
    exact ⟨E,(congrArg (deriv c) hE).trans hD⟩
  obtain ⟨a,ha,t,e⟩ := P.special_factor c π H.algebraicPoints hc
    H.linearlyReductive hi hj hm hL r ht
  refine .of_group H hc π hπ a ha ?_ t e
  intro Y
  constructor
  · rintro ⟨D,rfl⟩
    obtain ⟨M,hM,h⟩ := hm D
    rw [P.spread_faithful ((t D).symm.trans h),hM]
  intro hY
  obtain ⟨D,hD⟩ := hL Y hY
  exact ⟨D,P.spread_faithful ((t D).symm.trans hD)⟩

theorem simultaneous_lift (K : CompactRealization A₀)
    (hi : Function.Injective (deriv c)) (hk : ∀ D, (deriv c D)ᵀ = -deriv c D)
    (ho : ∀ Y : Matrix (ι) (ι) ℂ, Yᵀ = -Y → ∃ D, deriv c D = P.spread Y)
    (hr : ∀ D ∈ P.paired c, (CoordinateConjugation.complexification A₀).tangent D ∈ P.paired c)
    (s : (A₁) →ₐc[ℂ] T₀)
    (ht : ∀ i, deriv c (coordinateTangentMap s (diagonalLaurentTangent i)) =
      P.spread (Complex.I • skewUnit (i,true) (i,false))) :
    P.Simultaneous c := by
  have hs (i : Fin n) : coordinateTangentMap s (diagonalLaurentTangent i) ∈ P.paired c := by
    refine ⟨_,?_,ht i⟩
    rw [transpose_smul,skewUnit_transpose,smul_neg]
  letI := CompactFactor.finite_type (A := A₀) (S)
  exact P.of_subgroup c (CompactFactor.compact K (S)) (generated_connected (A := A₀) (S))
    (π₁) (CompactFactor.restrict_surjective (A := A₀) (S))
    (P.generated_mem c K.algebraicPoints hk)
    (fun D hD ↦ generated_lift (A := A₀) (P.paired c) (S) (fun _ h ↦ h) D hD (hr _ hD))
    hi ho s ht (generated_torus (P.paired c) hr s hs)

#print axioms simultaneous_lift
end PairedFrame
end ClassicalFPP.OrdinaryGrading
