import AlgebraicFPP.Symplectic.FibreReordered
import AlgebraicFPP.Symplectic.FibreCartanMaps
import AlgebraicFPP.Symplectic.FibrePositive
import AlgebraicFPP.Symplectic.FactorCharacter

/-! Restriction of a Levi infinitesimal character to a union of its
general linear factors. Positive systems may order a block differently. -/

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

/-- An equivariant projection for the Lie algebra of the selected factors suffices.
The permutation in the conclusion preserves every weight space of the
grading, including repeated coordinates. -/
theorem quotient_character (b : Basis I ℂ Q.C.h) (c : Basis J ℂ Q₁.C.h)
    (hb : ∀ i, D.matrix ((j) (b i)) = single i i 1)
    (hc : ∀ i, E.matrix ((j₁) (c i)) = single i i 1)
    (hd : (D.matrix (H)).IsDiag)
    (hr : Function.Injective (D.height (H)))
    (hr₁ : Function.Injective (fun i ↦ (c.repr Q₁.C.positiveElement i).re))
    (X : Representations.{0} Q.leviPair) (ψ : Dual ℂ Q.C.h)
    (hX : Q.HasLeviInfinitesimalCharacter X ψ)
    (Y : Representations.{0} Q₁.leviPair)
    (T : X.V →ₗ[ℂ] Y.V) (hT : Function.Surjective T)
    (hL : ∀ x v, T (X.action (a.inclusion D E x) v) = Y.action x (T v)) :
    ∃ (η : Dual ℂ Q₁.C.h) (σ : Equiv.Perm J),
      Q₁.HasLeviInfinitesimalCharacter Y η ∧ (∀ k, u (σ k) = u k) ∧
      ∀ k, c.dualBasis.repr η k = b.dualBasis.repr ψ (a.axis (σ k)) := by
  obtain ⟨σ,θ,hθ,hw,hs,ho⟩ := E.ordered_basis (j₁) c hc Q₁.C.positiveElement
    (D.height (H) ∘ a.axis) hr₁ (hr.comp a.inj)
  let E' := E.precompose θ
  let c' := c.reindex σ
  have hi : Function.Injective (j) := LieSubalgebra.inclusion_injective Q.cartan_le_levi
  have hi₁ : Function.Injective (j₁) := LieSubalgebra.inclusion_injective Q₁.cartan_le_levi
  obtain ⟨l,hl,hlb⟩ := a.cartan_inclusion D E' (j) (j₁) hi b c' hb hs
  obtain ⟨r,hρ⟩ := a.cartan_projection D E' (j) (j₁) hi₁ b c' hb hs
  have he : (E'.matrix (K)).IsDiag := by
    rw [E'.cartan_matrix (j₁) c' hs]
    intro x y h
    exact Matrix.diagonal_apply_ne _ h
  have h₁ := a.positive_inclusion Q Q₁ D E' r hρ hd he ho
  have h₂ := a.positive_projection Q Q₁ D E' l hl hd he ho
  refine ⟨ψ.comp l.toLinearMap,σ,?_,hw,?_⟩
  · refine factor_character Q Q₁ (a.product D E') l r hl hρ h₁ h₂
      X ψ hX Y T hT (a.inclusion D E) hL θ hθ ?_
    apply LieHom.ext
    intro x
    apply D.inj
    change D.matrix (a.product D E' (x,0)) = D.matrix (a.extension D E (θ x))
    rw [product_matrix,extension_matrix] <;> rfl
  · intro k
    have h := hlb (σ k)
    rw [show c' (σ k) = c k from by simp [c',Basis.reindex_apply]] at h
    rw [Basis.dualBasis_repr,Basis.dualBasis_repr]
    exact congrArg ψ h

end Fibre.Selection
end ClassicalFPP.PolarRestriction
