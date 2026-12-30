import AlgebraicFPP.OrthogonalDataFromShortRows
import SharedGK.Modules.Basic
import AlgebraicFPP.OrthogonalAngularData
import AlgebraicFPP.ClassicalGoodRange
import AlgebraicFPP.RealLinearTheorem
import AlgebraicFPP.RealOriginalProjection
import AlgebraicFPP.RealizedCompactOrbits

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

open Rows TypeC TypeBD.Matrices
/-- The real special linear form of rank at least two. The spectral
comparison concerns the actual connected restriction and the full
orthogonal pair on the defining columns. -/
theorem theorem11_real
    (e : 𝔤₀ ≃ₗ⁅ℝ⁆ g)
    (θ : g ≃ₗ⁅ℝ⁆ g) (hθ : IsCartanInvolution θ)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)))
    (ht : ∀ X i j, M.φ (complexificationLieEquiv θ X) i j = -M.φ X (s j) (s i))
    (hr : ∀ X, complexificationLieEquiv θ X = X →
      M.φ (complexificationConjugation g X) = -(M.φ X)ᴴ)
    (hn : 2 ≤ m+1 ∨ odd = true)
    (hi : ClassicalGoodRange) (hs : OrthogonalAngularData) :
    Theorem11 G H := by
  letI := H.simple
  intro A₃ a₁ a₂ P W₀
  letI := P.complex_isKilling
  intro J₀ k hW
  obtain ⟨B₁,b₁,b₂,b₃,Q,K,D,C,d,hQ,hk,hD,⟨U⟩,hr',hd⟩ :=
    exists_real_linear_pair (H := H) e θ hθ M ht hr k
  let N := 2*(m+1) + odd.toNat
  have hN : N = 2*(m+1) + odd.toNat := rfl
  obtain ⟨A₁,l,W,_,_,_,_,_,_,S,R,σ,T,ι,Γ,hdet,hb,⟨a⟩,⟨K'⟩,hΓ,hι,hr₀,hp,hv⟩ :=
    hs hn hN Q K hQ hk D C d hD U hr' hd
  let F := orthogonalDataOfShort R K.linearlyReductive ι T hdet C hD U hN
    (by omega) hb hQ a Γ K' hΓ hι hr₀ hp
  let L : MatrixRealization (ℂ ⊗[ℝ] 𝔤₀) (Fin odd.toNat ⊕ Fin (m+1) ⊕ Fin (m+1)) :=
    ⟨C.phi,C.injective,C.units⟩
  have h := theorem11_of_linear_coordinates H (LieEquiv.refl : AlgebraicGroupLieAlgebra ℝ G ≃ₗ⁅ℝ⁆ AlgebraicGroupLieAlgebra ℝ G) Q K hQ hk L d hd D C.fullCartan hD
    (C.firstLevel_of_spectral_transfer R K.linearlyReductive hD hn hN K hQ hk T U
      (Q.orbits_of_realization K hQ) (hi Q K hQ hk) F hv)
  exact h A₃ P W₀ J₀ k hW

end ClassicalFPP.ABPTV.InvariantDifferentials
