import SharedGK.Modules.Basic
import ClassicalFPP.CartanEigenspaces
import AlgebraicFPP.SpecialLinearCover
import AlgebraicFPP.CartanLieIsomorphism
import AlgebraicFPP.FirstLevelOnOriginalPair
import AlgebraicFPP.CompactAdjointOrbit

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

/-- A real Lie algebra identification suffices to exhibit a connected
linear realization of a type A pair carrying its natural columns. -/
theorem exists_typeA_pair (e : 𝔤₀ ≃ₗ⁅ℝ⁆ g) (θ : g ≃ₗ⁅ℝ⁆ g) (hθ : IsCartanInvolution θ)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) J)
    (hr : ∀ x, complexificationLieEquiv θ x = x →
      M.φ (complexificationConjugation g x) = -(M.φ x).conjTranspose) :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, H.HasCompactPair P →
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℝ B)
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)) (Q : CartanPair B g) (_ : CompactRealization B)
      (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) (J → ℂ)),
      Q.theta = θ ∧ Q.AdjointDefinedOverReal ∧
      (∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1) ∧
      letI := d
      ∀ X, (M.φ (Q.inclusion X)).toLin' = lieAction (J → ℂ) X := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  letI := HasCompactPair.finite_type (G := H) h
  obtain ⟨K,_,_,hk⟩ := HasCompactPair.realization (G := H) h
  obtain ⟨f,hf⟩ := CartanPair.exists_intertwining_equiv e.symm θ P.theta hθ P.isCartan
  let Q := CartanPair.inRealCoordinates f P
  have hQ : Q.theta = θ := CartanPair.inRealCoordinates_theta f P θ hf
  have hrQ := CartanPair.inRealCoordinates_real f P (HasCompactPair.adjoint_real (G := H) h)
  obtain ⟨B,b,b',b'',L,p,d,hk',hQ',hd⟩ := exists_linear_cover Q K M hk hrQ
    (fun X ↦ hr X.val (by
      rw [← hQ]
      exact (SectionSix.cartan_compact_iff_complexTheta_fixed Q X.val).mp X.property))
  exact ⟨B,b,b',b'',p.upstairs Q,L,d,hQ,hQ',hk',hd⟩

end ClassicalFPP.ABPTV.InvariantDifferentials
