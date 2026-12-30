import ClassicalFPP.CompactMultiplicityOneQuotients
import ClassicalFPP.PairTensor

/-! Descent of invariance under a Lie algebra automorphism fixing the compact part. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory Representations
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {θ : g ≃ₗ⁅ℂ⁆ g} {X Y : Representations.{0} P}

/-- An isomorphism to the original module from the module whose
infinitesimal action is precomposed with θ. -/
def TwistInvariant (X : Representations.{0} P) (θ : g ≃ₗ⁅ℂ⁆ g) : Prop :=
  ∃ T : X.V ≃ₗ[ℂ] X.V, X.coact.comp T.toLinearMap =
      (T.toLinearMap.rTensor B).comp X.coact ∧
    ∀ x v, T (X.action (θ x) v) = X.action x (T v)

/-- Covariance of the twisted action. -/
def TwistCovariance (X : Representations.{0} P) (θ : g ≃ₗ⁅ℂ⁆ g) : Prop :=
  ∀ (p : B →ₐ[ℂ] ℂ) x v, atPoint p X.coaction (X.action (θ x) v) =
    X.action (θ (atPoint p P.adjoint x)) (atPoint p X.coaction v)

theorem TwistInvariant.covariance (h : TwistInvariant X θ) : TwistCovariance X θ := by
  obtain ⟨T, hK, hT⟩ := h
  intro p x v
  have h (w : X.V) : T (atPoint p X.coaction w) = atPoint p X.coaction (T w) :=
    (atPoint_natural (c := X.coaction) (d := X.coaction) p T.toLinearMap hK.symm w).symm
  apply T.injective
  rw [h, hT, hT, h, X.atPoint_action]

theorem TwistCovariance.submodule (h : TwistCovariance Y θ)
    (i : X ⟶ Y) (hi : Function.Injective (linearMap i)) : TwistCovariance X θ := by
  intro p x v
  have he (w : X.V) :
      linearMap i (atPoint p X.coaction w) = atPoint p Y.coaction (linearMap i w) :=
    (atPoint_natural (c := X.coaction) (d := Y.coaction) p (linearMap i) (morphism_intertwines i).2.symm w).symm
  have hl (z : g) (w : X.V) : linearMap i (X.action z w) = Y.action z (linearMap i w) :=
    (morphism_intertwines i).1 z w
  apply hi
  rw [he, hl, hl, he, h]

theorem TwistCovariance.quotient (h : TwistCovariance X θ)
    (p : X ⟶ Y) (hp : Function.Surjective (linearMap p)) : TwistCovariance Y θ := by
  intro k x y
  obtain ⟨v, rfl⟩ := hp y
  have he (w : X.V) :
      linearMap p (atPoint k X.coaction w) = atPoint k Y.coaction (linearMap p w) :=
    (atPoint_natural (c := X.coaction) (d := Y.coaction) k (linearMap p) (morphism_intertwines p).2.symm w).symm
  have hl (z : g) (w : X.V) : linearMap p (X.action z w) = Y.action z (linearMap p w) :=
    (morphism_intertwines p).1 z w
  rw [← hl, ← he, ← he, ← hl, h]

/-- The twist has exactly the original compact coaction. -/
def twistedPair (hB : AlgebraicPointsSeparate B)
    (hθ : ∀ d, θ (P.inclusion d) = P.inclusion d) (h : TwistCovariance X θ) :
    Representations.{0} P :=
  Representations.ofCoefficients (X.V) (X.action.comp θ.toLieHom)
    (X.coaction) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro d
      change X.action (θ (P.inclusion d)) = _
      rw [hθ, X.differential]
    · let _ := P.adjoint
      let _ := X.coaction
      let _ := TauCeti.Comodule.tensor ℂ B g X.V
      let F := TensorProduct.lift (X.action.comp θ.toLieHom).toLinearMap
      refine ⟨⟨F, ?_⟩, rfl⟩
      apply colinear_of_algebraicPoints hB
      intro p z
      have he : F.comp (atPoint p (TauCeti.Comodule.tensor ℂ B g X.V)) =
          (atPoint p X.coaction).comp F := by
        apply TensorProduct.ext'
        intro x v
        simp only [LinearMap.comp_apply, atPoint_tensor p P.adjoint X.coaction,
          F, TensorProduct.lift.tmul]
        exact (h p x v).symm
      exact LinearMap.congr_fun he z

theorem twistedPair_coaction (hB : AlgebraicPointsSeparate B)
    (hθ : ∀ d, θ (P.inclusion d) = P.inclusion d) (h : TwistCovariance X θ) :
    (twistedPair hB hθ h).coaction = X.coaction :=
  by unfold twistedPair; rw [coaction_ofCoefficients]

theorem twistedPair_irreducible (hB : AlgebraicPointsSeparate B)
    (hθ : ∀ d, θ (P.inclusion d) = P.inclusion d) (h : TwistCovariance X θ)
    (hX : X.IsIrreducible) : (twistedPair hB hθ h).IsIrreducible := by
  change JointlySimple (twistedPair hB hθ h).coaction (X.action.comp θ.toLieHom)
  rw [twistedPair_coaction]
  refine ⟨hX.1, fun N hn ↦ hX.2 N ?_⟩
  intro x v hv
  obtain ⟨y, rfl⟩ := θ.surjective x
  exact hn y v hv

end ClassicalFPP.SectionSix
