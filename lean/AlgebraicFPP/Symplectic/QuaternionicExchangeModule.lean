import ClassicalFPP.SectionFourProposition45Auxiliary
import AlgebraicFPP.Symplectic.QuaternionicExchangeLevi
import AlgebraicFPP.Symplectic.QuaternionicExchangeTypes
import AlgebraicFPP.Symplectic.QuaternionicExchangeLowest
import AlgebraicFPP.Symplectic.CoordinateSubquotient
import AlgebraicFPP.Symplectic.QuaternionicLowerRecovery

/-! The selected module when the full two rows are exchanged. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
local notation "B[" r "," t "]" => originalQuaternionicCompactCartanBasis r t
local notation "W[" r "," t "]" => Module.Dual ℂ (originalQuaternionicCompactCartan r t)
open WithConv ClassicalFPP.RationalComodule
private local instance (r t : ℕ) : CommRing K[r,t] := inferInstance
private local instance (r t : ℕ) : HopfAlgebra ℝ K[r,t] := inferInstance

variable {p q r t : ℕ}

open ClassicalFPP.SectionTen

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "G[" r "," t "]" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))
local notation "A[" r "," t "]" => ℂ ⊗[ℝ] K[r,t]
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q} {b : Bool}

namespace AxisIsomorphism
open LowerAxes (siteAt)

variable (d : AxisIsomorphism e) (he : RowAxes b e) (hs : Function.Surjective e)
local notation "bij" => (show Function.Bijective e from ⟨he.injective,hs⟩)
local notation "φ" => d.coordinate.toBialgHom.toCoalgHom
local notation "changeType" => corestrictCompactType (φ) d.coordinate.injective

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q) (γ : Weight r) (η : Weight t) (hγ : Antitone γ) (hη : Antitone η)
  (k₀ : Fin r ⊕ Fin t)

local notation "R" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "U" => quaternionicContentProperParabolic γ η hγ hη k₀
local notation "C₀" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "C₁" => quaternionicContentBottomLayerCartan γ η hγ hη k₀
local notation "c₀" => quaternionicContentCoordinates α β
local notation "c₁" => quaternionicContentCoordinates γ η
local notation "ω₀" => originalQuaternionicRowWeight p q α β
local notation "ω₁" => originalQuaternionicRowWeight r t γ η
local notation "T[" r "," t "]" => quaternionicFullCartan (signaturePlaneSign (Fin r) (Fin t))
  (signaturePlaneSign_square _ _)


theorem shifted (hsites : siteAt γ η = siteAt α β ∘ e) :
    Restricts e ((ω₀) + 2 • (D[p,q]).rho) ((ω₁) + 2 • (D[r,t]).rho) := by
  intro i
  have eval {u v : ℕ} (a : Weight u) (b : Weight v) (k : Fin u ⊕ Fin v) :
      (originalQuaternionicRowWeight u v a b + 2 • (D[u,v]).rho) (B[u,v] k) =
        (siteAt a b k : ℂ) :=
    (LinearMap.congr_fun (originalQuaternionicRowWeight_add_two_rho u v a b) _).trans
      (congrFun (originalQuaternionicCoordinateWeight_coordinates u v
        (fun j ↦ (quaternionicSiteCoordinates a b j : ℂ))) k)
  exact (eval α β (e i)).trans
    ((congrArg (fun a : ℕ ↦ (a : ℂ)) (congrFun hsites i).symm).trans (eval γ η i).symm)

include d he hs hγ hη k₀ in
/-- The exchanged module has the same invariant form, the transported
lowest type and the permuted fine parameter. The inducing module is the
pullback along the isomorphism of the two content Levis. -/
theorem exchange
    (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
    (μ : CompactType K[p,q]) (δ : CompactType K[r,t])
    (h23 : ABPTV.Theorem23Statement (P[p,q]))
    (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
    (hlow : (D[p,q]).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
    (hμ : (D[p,q]).IsHighestWeight μ (ω₀))
    (hδ : (D[r,t]).IsHighestWeight δ (ω₁))
    (base : Restricts e (ω₀) (ω₁))
    {S : Set ℝ} (hS : IsLowerSet S) (hsel : ∀ i, (c₀) i ∈ S ↔ i ∈ Set.range e)
    (hw : ∀ i, Sum.elim γ η i = Sum.elim α β (e i))
    (hsites : siteAt γ η = siteAt α β ∘ e)
    (hc : (c₁) = (c₀) ∘ e)
    (Z : ABPTV.CorrespondingLeviDatum (C₀) X (ω₀) (originalQuaternionicContentWeight p q α β))
    {f : CartanData}
    (hr : ∀ i, ((originalQuaternionicFullWeightBasis p q).repr (Z.parameter + (R).rhoU) i).im = 0)
    (rows : f.Rows (c₀))
    (spec : f.Spectrum (c₀)
      (fun i ↦ ((originalQuaternionicFullWeightBasis p q).repr (Z.parameter + (R).rhoU) i).re)) :
    ∃ J : Representations.{0} (P[r,t]).pairCoordinates,
      HasQuaternionicParameter (p := r) (q := t) J ((f.restrict S).orient b) ∧
      ZeroFactor X μ (ω₀) h23 e J := by
  proof_checkpoint "row exchange: pair"
  let H := ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X
  let L := d.content α β hα hβ i₀ γ η hγ hη k₀ he hs hc
  let J := d.full.pull (C₁).ambientPoints H
  let Y : HC.{0} (quaternionicSymplecticPresentation r t).pair :=
    ⟨J,J.isHC_iff.mpr (d.full.harishChandra (C₁).ambientPoints (X := H)
      (X.obj.isHC_iff.mp X.property))⟩
  have hY : J.IsIrreducible := d.full.irreducible (C₁).ambientPoints hX
  proof_checkpoint "row exchange: positions"
  have factor := d.whole he hs (C₁) (C₁).ambientPoints X μ (ω₀) h23
  have ho := (factor.positions hlow hμ hδ base).1
  have low := d.lowest he hs (C₀) (C₁).ambientPoints H hlow hμ hδ ho base
    (shifted α β γ η hsites)
  proof_checkpoint "row exchange: Levi"
  let M := L.on_levi.pull (C₁).leviPoints Z.inducing
  have hM : M.IsHarishChandra := L.on_levi.harishChandra (C₁).leviPoints Z.harishChandra
  have hi : M.IsIrreducible := L.on_levi.irreducible (C₁).leviPoints Z.irreducible
  let F := Z.realization
  proof_checkpoint "row exchange: subquotient"
  have sub : Representations.IsSubquotient J ((U).rightCohomologicalInduction (U).degree M) :=
    L.subquotient (C₁).ambientPoints (C₀).leviPoints (C₁).leviPoints
      (Z := Z.inducing) (X := H) ⟨F.source,F.inclusion,F.quotient,F.injective,F.surjective⟩
  proof_checkpoint "row exchange: lower rows"
  let a := Contents.lowerSelection α β γ η he hsel hc
  let g : Z.inducing.V →ₗ[ℂ] M.V := LinearMap.id
  have hg : g ≠ 0 := by
    letI : Nontrivial Z.inducing.V := Z.irreducible.1
    obtain ⟨v,hv⟩ := exists_ne (0 : Z.inducing.V)
    exact fun h ↦ hv (LinearMap.congr_fun h v)
  proof_checkpoint "row exchange: parameters"
  have hp := Contents.recover_lower α β hα hβ i₀ γ η hγ hη k₀ (Y := Y) Z a (flip := b)
    he hS hsel hw δ hY low hδ M hM hi sub g hg
    (fun x v ↦ congrArg (fun z ↦ Z.inducing.action z v)
      (d.on_levi he hs α β hα hβ i₀ γ η hγ hη k₀ hsel hc x)) hr rows spec
  proof_checkpoint "row exchange: conclusion"
  exact ⟨J,⟨hY,.inr ⟨Y,γ,η,hγ,hη,δ,⟨CategoryTheory.Iso.refl _⟩,low,hδ,hp⟩⟩,factor⟩

end AxisIsomorphism
end ClassicalFPP.SectionFive
