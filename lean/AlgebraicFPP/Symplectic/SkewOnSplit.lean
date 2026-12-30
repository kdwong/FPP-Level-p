import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SkewDirections
import AlgebraicFPP.Symplectic.ClosedFibreForm

/-! Skewness on the whole Levi from compact invariance and opposite real exponents. -/

noncomputable section
open TauCeti.Comodule WithConv
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CompactMultiplicity
open RationalComodule

variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates B g} [P.Presentation] (Γ : PairConjugation P)
    (Z : Representations.{0} P) (χ ψ : PairCharacter P)

theorem skew_of_split {T : Type} (r : T → g)
    (hs : ∀ U : Submodule ℂ g, (∀ D, P.inclusion D ∈ U) → (∀ t, r t ∈ U) → ∀ X, X ∈ U)
    (hΓ : ∀ t, Γ.lie (r t) = r t)
    (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1)
    (hc : HasCompactFibreForm Γ.coordinate Z) (v : T → ℂ)
    (hp : ∀ t w, (pairCharacterTwist χ Z).action (r t) w = v t • w)
    (hn : ∀ t w, (pairCharacterTwist ψ Z).action (r t) w = -star (v t) • w) :
    ∃ b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ, b.IsSymm ∧ (∀ z ≠ 0, 0 < (b z z).re) ∧
      ∀ Y : g, ∀ z w, b ((pairCharacterTwist ψ Z).action (Γ.lie Y) z) w +
        b z ((pairCharacterTwist χ Z).action Y w) = 0 := by
  obtain ⟨b,hb,hpos,hi⟩ := hc
  refine ⟨b,hb,hpos,fun Y ↦ hs (skewDirections Γ Z χ ψ b)
    (compact_mem_skewDirections Γ Z χ ψ b hχ hψ hi) ?_ Y⟩
  intro t z w
  change b ((pairCharacterTwist ψ Z).action (Γ.lie (r t)) z) w +
    b z ((pairCharacterTwist χ Z).action (r t) w) = 0
  rw [hΓ,hn,hp]
  simp only [neg_smul, map_neg, LinearMap.neg_apply, map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
  change -(star (star (v t)) * b z w) + v t * b z w = 0
  rw [star_star, neg_add_cancel]

end ClassicalFPP.CompactMultiplicity
