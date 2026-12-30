import ClassicalFPP.SectionSixCompactSubquotient
import ClassicalFPP.SectionThreeRealization
import ClassicalFPP.ProductRationalOccurrences

/-! The domain in a fixed compact realization of an algebraic joint module. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g₀ K V : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g₀] [LieAlgebra ℝ g₀]
  [Group K] [AddCommGroup V] [Module ℂ V]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g₀)} [P.Presentation]
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
  (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)

include hsep in
/-- A selected pair subquotient containing the lowest type inherits a
quotient map on a stable domain of the fixed compact representation.
The whole lowest isotypic space maps injectively. -/
theorem pair_quotient_domain
    (δ : CompactType A) (ρ : Representation ℂ K V) [IsSemisimpleRepresentation ρ]
    (S J : Representations.{0} P)
    (E : ρ.Equiv ((pointRepresentation S.coaction).comp κ))
    (π : (ℂ ⊗[ℝ] g₀) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hπ : ∀ X v, E (π X v) = S.action X (E v))
    (hm : Module.finrank ℂ (IntertwiningMap ((pointRepresentation δ.action).comp κ) ρ) = 1)
    (hs : Representations.IsSubquotient J S) (ho : δ.Occurs J.coaction) :
    Nonempty (QuotientDomain ((pointRepresentation δ.action).comp κ) ρ
      ((pointRepresentation J.coaction).comp κ) π J.action) := by
  obtain ⟨M, i, q, hi, hq⟩ := hs
  let _ := M.coaction
  let _ := S.coaction
  let _ := J.coaction
  let : IsIrreducible ((pointRepresentation δ.action).comp κ) :=
    restriction_irreducible κ hsep δ.action δ.simple
  let ξ := (pointRepresentation M.coaction).comp κ
  let i₀ := restrictionHomEquiv κ hsep M.coaction S.coaction
    (Representations.toComoduleHom (Representations.morphism_intertwines i))
  let iK := E.symm.toIntertwiningMap.comp i₀
  let qK := restrictionHomEquiv κ hsep M.coaction J.coaction
    (Representations.toComoduleHom (Representations.morphism_intertwines q))
  have hiK : Function.Injective iK :=
    fun _ _ h ↦ hi (E.toLinearEquiv.symm.injective h)
  have hiLie (X : ℂ ⊗[ℝ] g₀) (v : M.V) : iK (M.action X v) = π X (iK v) := by
    let L := Representations.linearMap i
    have h₁ := E.toLinearEquiv.apply_symm_apply (L (M.action X v))
    have h₂ := (Representations.morphism_intertwines i).1 X v
    have h₃ := congrArg (S.action X) (E.toLinearEquiv.apply_symm_apply (L v))
    exact E.toLinearEquiv.injective ((h₁.trans h₂).trans
      (h₃.symm.trans (hπ X (E.toLinearEquiv.symm (L v))).symm))
  exact quotientDomain_of_maps _ ρ ξ _ iK hiK qK hq π M.action J.action hiLie
    (Representations.morphism_intertwines q).1 hm
    ((compactType_occurs_iff_point_occurs κ hsep δ J.coaction).mp ho)

end ClassicalFPP.SectionSix
