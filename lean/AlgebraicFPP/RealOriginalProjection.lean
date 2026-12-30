import SharedGK.Modules.Basic
import AlgebraicFPP.RealMatrixCover
import AlgebraicFPP.RealLinearTransport
import AlgebraicFPP.RealCompactCoordinates
import AlgebraicFPP.CompactAdjointOrbit
import AlgebraicFPP.LinearCoordinatesTheorem

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra ClassicalLinearRealGroup SectionNine
variable {G A g : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)] {H : ClassicalLinearRealGroup G}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Matrix SectionSix SectionNine.TypeBD
variable {m : ℕ} {odd : Bool}
local notation "J₁" => Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)
local notation "s" => TypeBD.opposite (n := m+1) (odd := odd)

/-- For the real special linear form the full matrix coroots supply
the primitive rotations on the original maximal compact subgroup.
The lift realizes both the rotations and the defining columns. -/
theorem exists_real_linear_pair
    (e : 𝔤₀ ≃ₗ⁅ℝ⁆ g)
    (θ : g ≃ₗ⁅ℝ⁆ g) (hθ : IsCartanInvolution θ)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)))
    (ht : ∀ X i j, M.φ (complexificationLieEquiv θ X) i j = -M.φ X (s j) (s i))
    (hr : ∀ X, complexificationLieEquiv θ X = X →
      M.φ (complexificationConjugation g X) = -(M.φ X)ᴴ) :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    letI := P.complex_isKilling
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℝ B)
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)) (Q : CartanPair B 𝔤₀) (_ : CompactRealization B)
      (D : CompactWeightData Q) (C : TypeBD.Matrices D (m+1) odd)
      (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) (J₁ → ℂ)),
      Q.AdjointDefinedOverReal ∧ (∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1) ∧
      D.HasKillingNorm ∧ Nonempty (CompactTorusMap D C.axes 1) ∧
      (∀ X : Q.k, C.phi (complexificationConjugation 𝔤₀ X.val) = -(C.phi X.val)ᴴ) ∧
      letI := d
      ∀ X, (C.phi (Q.inclusion X)).toLin' = lieAction (J₁ → ℂ) X := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  letI := HasCompactPair.finite_type (G := H) h
  obtain ⟨K,_,_,hk⟩ := HasCompactPair.realization (G := H) h
  letI := ambientPresentation P K.linearlyReductive
  obtain ⟨S,hθS,hrS⟩ := real_linear_coordinates (H := H) e θ hθ M ht hr P
  obtain ⟨D,C,hD,hC⟩ := TypeBD.compact_weights P S hθS hrS K.algebraicPoints hk
  obtain ⟨R⟩ := real_matrix_torus (H := H) h C
  have hrs : ∀ X : P.k, C.phi (complexificationConjugation 𝔤₀ X.val) = -(C.phi X.val)ᴴ := by
    rw [hC]
    exact hrS
  obtain ⟨B,b,b',ft,L,p,d,hb,hP,hT,hd⟩ :=
    C.linear_cover K hk (HasCompactPair.adjoint_real (G := H) h) hrs R
  exact ⟨B,b,b',ft,p.upstairs P,L,p.weights D,C.onCover p,d,hP,hb,hD,hT,hrs,hd⟩

end ClassicalFPP.ABPTV.InvariantDifferentials
