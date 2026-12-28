import ClassicalFPP.BernsteinCompactIncoming
import ClassicalFPP.BernsteinTensorCoinvariants
import ClassicalFPP.BernsteinFiniteHom

noncomputable section

set_option maxHeartbeats 700000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite
open ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairHecke

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor

universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (hfull : Function.Surjective P.inclusion)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (X : Representations.{u} Q) (Y : Representations.{u} P) [FiniteDimensional ℂ Y.V]

local instance incomingEvaluationRestrictedFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "F" => Functor.obj (linearCoyoneda ℂ _) (op T)
local notation "TX" => tensorRight (finiteDualModule hB (restrictCompact r T)) hB
local notation "CQ" => coinvariantFunctor Q
local notation "c" => compactCoinvariantHomIso hC hfull D hD i₀ h₀ T
local notation "τ" => bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T
local notation "E" => Iso.trans (Iso.symm (τ)) (Functor.isoWhiskerLeft (Ind) (c))
local notation "Yr" => restrictCompact r Y
local notation "β" => bernsteinFiniteHomEquiv D hD hDfin S hS hSfin r hP hQ Y
local notation "ε" => LinearEquiv.symm ((β) (Yr)) (𝟙 (Yr))

/-- Evaluation of the actual incoming compact comparison against a finite
ordinary Bernstein test factors through its original inducing-coefficient map. -/
theorem bernsteinCompactIncoming_postcomp_finite
    (p : (Ind).obj X ⟶ Y) (ξ : ((TX) ⋙ (CQ)).obj X) :
    ((E).hom.app X ξ) ≫ p =
      ((E).hom.app (Yr) (((TX) ⋙ (CQ)).map ((β) X p) ξ)) ≫ (ε) := by
  let b := (β) X p
  have hε : (β) (Yr) (ε) = 𝟙 (Yr) := LinearEquiv.apply_symm_apply _ _
  have hb := bernsteinFiniteHomEquiv_precomp D hD hDfin S hS hSfin r hP hQ Y (Yr) b (ε)
  have hb' : (β) X ((Ind).map b ≫ (ε)) = b :=
    hb.trans ((congrArg (fun f ↦ b ≫ f) hε).trans (Category.comp_id b))
  have hp : (Ind).map b ≫ (ε) = p := ((β) X).injective hb'
  have hn := congrArg (fun f ↦ f ξ) ((E).hom.naturality b)
  change (E).hom.app (Yr) (((TX) ⋙ (CQ)).map b ξ) =
    ((E).hom.app X ξ) ≫ (Ind).map b at hn
  exact (congrArg (fun f ↦ ((E).hom.app X ξ) ≫ f) hp.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (fun f ↦ f ≫ (ε)) hn.symm))

end ClassicalFPP.PairHecke
