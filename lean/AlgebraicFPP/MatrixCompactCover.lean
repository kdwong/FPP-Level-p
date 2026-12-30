import AlgebraicFPP.MatrixCompactQuotient
import AlgebraicFPP.UnitaryCompactConnected
import AlgebraicFPP.ConnectedRealDifferential

/-! Realization of a unitary covering by the two defining compact representations. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open TauCeti.Comodule TauCeti.GeneralLinear Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  {p q : ℕ} {g h : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {F : UnitarySignatureContext P p q}
open SectionSeven
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ B

/-- A matrix-valued map is a rational differential when it is the
differential of a rational representation in some ordered basis. -/
def RationalMatrixDifferential {n : ℕ} (X : 𝔨 → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (r : TauCeti.Comodule ℂ B V)
    (b : Module.Basis (Fin n) ℂ V),
    letI := r
    ∀ t, LinearMap.toMatrix b b (lieAction (B := B) V t) = X t

theorem unitary_matrix_cover (D : UnitaryMatrixCoordinates F)
    (hb : ∀ x : B, x*x = x → x = 0 ∨ x = 1) (γ : PairConjugation Q)
    (f : h ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (hc : ∀ z, f (γ.lie z) = -(unitarySignatureMatrix p q * (f z).conjTranspose *
      unitarySignatureMatrix p q))
    (hs : ∀ (X : Matrix (Fin p) (Fin p) ℂ) (Y : Matrix (Fin q) (Fin q) ℂ),
      ∃ t, f (Q.inclusion t) = unitaryBlockDiagonal X Y)
    (x : 𝔨 → Matrix (Fin p) (Fin p) ℂ) (y : 𝔨 → Matrix (Fin q) (Fin q) ℂ)
    (he : ∀ t, f (Q.inclusion t) = unitaryBlockDiagonal (x t) (y t))
    (hx : RationalMatrixDifferential x) (hy : RationalMatrixDifferential y) :
    ∃ L : PairCover F.conjugation γ, ∀ z, D.lie (L.lie z) = f z := by
  obtain ⟨U,iU,mU,r,b,hb'⟩ := hx
  obtain ⟨V,iV,mV,s,c,hc'⟩ := hy
  letI := r
  letI := s
  let a := matrixQuotient (B := B) D.compact b c
  have ht (t : 𝔨) : D.lie (P.inclusion (coordinateTangentMap a t)) = f (Q.inclusion t) := by
    rw [he,← hb' t,← hc' t]
    exact matrixQuotient_tangent b c D t
  have ha : Function.Surjective (coordinateTangentMap a) := by
    intro d
    obtain ⟨t,h⟩ := hs
      (fun i j ↦ tangentFunctional (ℂ ⊗[ℝ] A) d (D.compact.topEntry i j))
      (fun i j ↦ tangentFunctional (ℂ ⊗[ℝ] A) d (D.compact.bottomEntry i j))
    exact ⟨t,R.injective (D.lie.injective ((ht t).trans (h.trans (D.inclusion d).symm)))⟩
  haveI : FiniteDimensional ℂ g := FiniteDimensional.of_injective D.lie.toLinearMap D.lie.injective
  haveI : FiniteDimensional ℂ h := FiniteDimensional.of_injective f.toLinearMap f.injective
  let j := f.trans D.lie.symm
  have hj (z : h) : D.lie (j z) = f z := D.lie.apply_symm_apply _
  obtain ⟨L,_,hl⟩ := cover_of_differential (unitary_connected D.compact R.separates)
    hb a ha j F.conjugation γ
    (fun z ↦ D.lie.injective (by
      change D.lie (j (γ.lie z)) = D.lie (F.conjugation.lie (j z))
      rw [hj,hc,D.lieConjugation,hj]))
    (fun t ↦ D.lie.injective ((hj _).trans (ht t).symm))
  exact ⟨L,fun z ↦ by rw [hl,hj]⟩

end ClassicalFPP.CompactFactor
