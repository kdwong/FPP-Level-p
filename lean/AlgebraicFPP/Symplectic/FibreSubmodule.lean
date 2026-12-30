import AlgebraicFPP.Symplectic.FibreCharacter
import AlgebraicFPP.Symplectic.FibreUniqueness

/-! Restriction of two specified representatives of the infinitesimal characters. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped Matrix TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B : Type} {g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

variable {A₁ B₁ : Type} {g₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₁)] [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation] (Q₁ : ProperThetaStableParabolic P₁ B₁) [Q₁.ambientPair.Presentation]


namespace Fibre.Selection

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {w : I → ℝ} {u : J → ℝ}
    (a : Selection w u) (D : Realization Q.l w) (E : Realization Q₁.l u)

local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "j₁" => LieSubalgebra.inclusion Q₁.cartan_le_levi
local notation "H" => (j) Q.C.positiveElement
local notation "K" => (j₁) Q₁.C.positiveElement

theorem quotient_coordinates (b : Basis I ℂ Q.C.h) (c : Basis J ℂ Q₁.C.h)
    (hb : ∀ i, D.matrix ((j) (b i)) = single i i 1)
    (hc : ∀ i, E.matrix ((j₁) (c i)) = single i i 1)
    (hd : (D.matrix (H)).IsDiag)
    (hr : Function.Injective (D.height (H)))
    (hr₁ : Function.Injective (fun i ↦ (c.repr Q₁.C.positiveElement i).re))
    (X : Representations.{0} Q.leviPair) (ψ : Dual ℂ Q.C.h)
    (hX : Q.HasLeviInfinitesimalCharacter X ψ)
    (Y : Representations.{0} Q₁.leviPair)
    (hn : Nontrivial Y.V) (ξ : Dual ℂ Q₁.C.h) (hY : Q₁.HasLeviInfinitesimalCharacter Y ξ)
    (hd₁ : ∀ Z : Q₁.C.h, (E.matrix ((j₁) Z)).IsDiag)
    (T : X.V →ₗ[ℂ] Y.V) (hT : Function.Surjective T)
    (hL : ∀ x v, T (X.action (a.inclusion D E x) v) = Y.action x (T v)) :
    ∃ σ : Equiv.Perm J, (∀ k, u (σ k) = u k) ∧
      ∀ k, c.dualBasis.repr ξ k = b.dualBasis.repr ψ (a.axis (σ k)) := by
  obtain ⟨η,σ,hη,hw,hc'⟩ :=
    a.quotient_character Q Q₁ D E b c hb hc hd hr hr₁ X ψ hX Y T hT hL
  obtain ⟨τ,hu,he⟩ := same_fibre_permutation u
    (fun k ↦ c.dualBasis.repr η k) (fun k ↦ c.dualBasis.repr ξ k)
    (fun _ _ _ eqv ↦ E.coordinate_permutation (Q := Q₁) eqv hd₁ c hc Y hn η ξ hη hY)
  exact ⟨τ.trans σ,fun k ↦ (hw (τ k)).trans (hu k),fun k ↦ (he k).symm.trans (hc' (τ k))⟩

end Fibre.Selection
end ClassicalFPP.PolarRestriction
