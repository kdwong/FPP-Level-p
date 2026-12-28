import ClassicalFPP.BernsteinCompactCycleRepresentatives
import ClassicalFPP.BernsteinCompactTensorAction
import ClassicalFPP.RelativePairArbitraryTensorCoherence

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain

namespace ClassicalFPP.PairHecke

set_option allowUnsafeReducibility true in
attribute [local irreducible] bernsteinFunctor

universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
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
  (H : LieSubalgebra ℂ g) (M : GKCoordinates B H) [M.Presentation]
  (hi : (H.incl.toLinearMap.rTensor B).comp M.adjoint.coact = Q.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp M.inclusion = Q.inclusion)
  (hder : letI := Q.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅Q.inclusion d, x⁆)
  (hM : Function.Surjective M.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [EnoughProjectives (Representations.{u} Q)] (X : Representations.{u} Q)

local instance standardLiftRestrictedFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "TD" => finiteDualModule hB (restrictCompact r T)
local notation "TX" => tensorRight (TD) hB
local instance standardLiftTensorProjectives : (TX).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (TD)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "F" => Functor.obj (linearCoyoneda ℂ _) (op T)
local notation "G" => tensorRight (finiteDualModule hC T) hC ⋙ coinvariantFunctor P
local notation "CQ" => coinvariantFunctor Q
local notation "J" => relativePairProjectiveResolutionArbitrary H Q M hQ hi hB hinc hder hM X l hl h₁
local notation "K" => Functor.obj (Functor.mapHomologicalComplex (Ind) (ComplexShape.down ℕ))
  (ProjectiveResolution.complex (J))
local notation "FK" => Functor.obj (Functor.mapHomologicalComplex (F) (ComplexShape.down ℕ)) (K)
local notation "Y" => Functor.obj (TX) X
local notation "Rel" => compactPairRelativeChainComplex H Q M hQ hi hB (Y)
local notation "c" => compactCoinvariantHomIso hC hfull D hD i₀ h₀ T
local notation "η" => Functor.isoWhiskerLeft (Ind) (Iso.symm (c))
local notation "Eη" => Iso.app (Functor.mapHomologicalComplexCompIso (η) (ComplexShape.down ℕ))
  (ProjectiveResolution.complex (J))
local notation "τ" => bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T
local notation "Eτ" => Iso.app (Functor.mapHomologicalComplexCompIso (τ) (ComplexShape.down ℕ))
  (ProjectiveResolution.complex (J))
local notation "aK" => relativePairArbitraryTensorResolutionAssocIso
  H Q M hQ hi hB hinc hder hM l hl h₁ X (TD)
local notation "Ea" => Functor.mapIso (Functor.mapHomologicalComplex (CQ) (ComplexShape.down ℕ)) (aK)
local notation "Er" => relativePairTensorCoinvariantChainIso H Q M hQ hi hB hinc hder hM (Y)
local notation "Ra" => relativePairTensorCoinvariantAssocComparison H Q M hQ hi hB hinc hder hM
  l hl h₁ X (TD)

/-- The actual compact tensor-Hom and Bernstein comparisons, followed by
standard tensor reassociation, identify the two entire chain complexes. -/
def bernsteinCompactStandardChainIso : (FK) ≅ (Rel) := by
  let N := Functor.obj (Functor.mapHomologicalComplex (G) (ComplexShape.down ℕ)) (K)
  let R' := Functor.mapProjectiveResolution (TX) (J)
  let V := Functor.obj (Functor.mapHomologicalComplex (CQ) (ComplexShape.down ℕ)) R'.complex
  let e₁ : (FK) ≅ N := Eη
  let e₂ : N ≅ V := Eτ
  let f : V ⟶ (Rel) := Ra
  letI : IsIso f := by
    dsimp only [f, relativePairTensorCoinvariantAssocComparison]
    letI : IsIso (aK).hom := Iso.isIso_hom (aK)
    exact CategoryTheory.IsIso.comp_isIso'
      (f := (Functor.mapHomologicalComplex (CQ) (ComplexShape.down ℕ)).map (aK).hom)
      (h := (Er).inv)
      (Functor.map_isIso (Functor.mapHomologicalComplex (CQ) (ComplexShape.down ℕ)) (aK).hom)
      (Iso.isIso_inv (Er))
  exact e₁ ≪≫ e₂ ≪≫ asIso f

local notation "E" => bernsteinCompactStandardChainIso D hD hDfin S hS hSfin r hP hQ
  hC hB hfull i₀ h₀ T H M hi hinc hder hM l hl h₁ X
local notation "a" => bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X (J)
local notation "b" => bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ
  hC hB T hfull i₀ h₀ H M hi hinc hder hM l hl h₁ X (J)

/-- The chain isomorphism computes the original Bernstein multiplicity
comparison, with its original normalization. -/
theorem bernsteinCompactStandardChainIso_homology (n : ℕ) :
    letI : Projective T := projective_of_full_compact hfull
      (CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC) T
    letI : (F).PreservesHomology := projective_linearCoyoneda_preservesHomology T
    ((b) n).hom = (F).map ((a) n).hom ≫ (((K).sc n).mapHomologyIso (F)).inv ≫
      HomologicalComplex.homologyMap (E).hom n := by
  letI : Projective T := projective_of_full_compact hfull
    (CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC) T
  letI : (F).PreservesHomology := projective_linearCoyoneda_preservesHomology T
  let R' := Functor.mapProjectiveResolution (TX) (J)
  let e := bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin
    r hP hQ hC hfull i₀ h₀ T X (J) n
  change e.hom ≫ HomologicalComplex.homologyMap (Eτ).hom n ≫
    (relativePairCoinvariantHomologyIso H Q M hQ hi hB hinc hder hM l hl h₁ (Y) R' n).hom = _
  rw [relativePairCoinvariantHomologyIso_tensor_assoc]
  change (((F).map ((a) n).hom ≫ (((K).sc n).mapHomologyIso (F)).inv) ≫
      HomologicalComplex.homologyMap (Eη).hom n) ≫
      HomologicalComplex.homologyMap (Eτ).hom n ≫
      HomologicalComplex.homologyMap (Ra) n = _
  simp only [bernsteinCompactStandardChainIso, Iso.trans_hom, Iso.symm_hom,
    asIso_hom, HomologicalComplex.homologyMap_comp, Category.assoc]

/-- The inverse of the actual chain comparison gives an equivariant standard
cycle lift of every prescribed relative cycle. -/
def bernsteinCompactStandardCycleLift (n : ℕ) (ξ : (Rel).cycles n) : T ⟶ (K).cycles n := by
  letI : Projective T := projective_of_full_compact hfull
    (CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC) T
  letI : (F).PreservesHomology := projective_linearCoyoneda_preservesHomology T
  exact (((K).sc n).mapCyclesIso (F)).hom (HomologicalComplex.cyclesMap (E).inv n ξ)

local notation "lift" => bernsteinCompactStandardCycleLift D hD hDfin S hS hSfin r hP hQ
  hC hB hfull i₀ h₀ T H M hi hinc hder hM l hl h₁ X

/-- The standard lift retains the exact inverse chain representative. -/
theorem bernsteinCompactStandardCycleLift_i (n : ℕ) (ξ : (Rel).cycles n) :
    (lift n ξ) ≫ (K).iCycles n = (E).inv.f n ((Rel).iCycles n ξ) := by
  letI : Projective T := projective_of_full_compact hfull
    (CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC) T
  letI : (F).PreservesHomology := projective_linearCoyoneda_preservesHomology T
  let α := HomologicalComplex.cyclesMap (E).inv n ξ
  have hi : (((K).sc n).mapCyclesIso (F)).hom ≫ (F).map ((K).iCycles n) = (FK).iCycles n := by
    convert ShortComplex.mapCyclesIso_hom_iCycles ((K).sc n) (F) using 1 <;> rfl
  have h := congrArg (fun f ↦ f α) hi
  change (lift n ξ) ≫ (K).iCycles n = (FK).iCycles n α at h
  have he := congrArg (fun f ↦ f ξ) (HomologicalComplex.cyclesMap_i (E).inv n)
  exact h.trans he

/-- The lifted standard class is exactly the original inverse Bernstein
multiplicity class of the prescribed relative cycle. -/
theorem bernsteinCompactStandardCycleLift_homology (n : ℕ) (ξ : (Rel).cycles n) :
    ((b) n).hom ((lift n ξ) ≫ (K).homologyπ n ≫ ((a) n).inv) = (Rel).homologyπ n ξ := by
  letI : Projective T := projective_of_full_compact hfull
    (CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC) T
  letI : (F).PreservesHomology := projective_linearCoyoneda_preservesHomology T
  let α := HomologicalComplex.cyclesMap (E).inv n ξ
  let ζ := lift n ξ
  have hc := congrArg (fun f ↦ f ζ) (HomologyComparison.map_homology_cycles_inv ((K).sc n) (F))
  change (((K).sc n).mapHomologyIso (F)).inv (ζ ≫ (K).homologyπ n) =
    (FK).homologyπ n ((((K).sc n).mapCyclesIso (F)).inv ζ) at hc
  have hq := congrArg (fun f ↦ f α) (((K).sc n).mapCyclesIso (F)).hom_inv_id
  change (((K).sc n).mapCyclesIso (F)).inv ζ = α at hq
  have hα : HomologicalComplex.cyclesMap (E).hom n α = ξ := by
    have he : HomologicalComplex.cyclesMap (E).inv n ≫ HomologicalComplex.cyclesMap (E).hom n = 𝟙 _ := by
      rw [← HomologicalComplex.cyclesMap_comp, Iso.inv_hom_id, HomologicalComplex.cyclesMap_id]
    exact congrArg (fun f ↦ f ξ) he
  have hb := congrArg (fun f ↦ f (ζ ≫ (K).homologyπ n ≫ ((a) n).inv))
    (bernsteinCompactStandardChainIso_homology D hD hDfin S hS hSfin r hP hQ
      hC hB hfull i₀ h₀ T H M hi hinc hder hM l hl h₁ X n)
  change ((b) n).hom (ζ ≫ (K).homologyπ n ≫ ((a) n).inv) =
    HomologicalComplex.homologyMap (E).hom n
      ((((K).sc n).mapHomologyIso (F)).inv ((ζ ≫ (K).homologyπ n ≫ ((a) n).inv) ≫ ((a) n).hom)) at hb
  have hp : (ζ ≫ (K).homologyπ n ≫ ((a) n).inv) ≫ ((a) n).hom = ζ ≫ (K).homologyπ n := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hm := congrArg (fun u ↦ HomologicalComplex.homologyMap (E).hom n
    ((((K).sc n).mapHomologyIso (F)).inv u)) hp
  have hq' := congrArg (fun u ↦ HomologicalComplex.homologyMap (E).hom n ((FK).homologyπ n u)) hq
  have hn := congrArg (fun f ↦ f α) (HomologicalComplex.homologyπ_naturality (E).hom n)
  exact hb.trans (hm.trans ((congrArg (HomologicalComplex.homologyMap (E).hom n) hc).trans
    (hq'.trans (hn.trans (congrArg ((Rel).homologyπ n) hα)))))

/-- If a prescribed relative cycle represents the original multiplicity
class of f, the constructed lift is an actual equivariant cycle lift of f. -/
theorem bernsteinCompactStandardCycleLift_lifts (n : ℕ)
    (f : T ⟶ (bernsteinDerived D hD hDfin S hS hSfin r hP hQ n).obj X)
    (ξ : (Rel).cycles n) (hξ : ((b) n).hom f = (Rel).homologyπ n ξ) :
    (lift n ξ) ≫ (K).homologyπ n = f ≫ ((a) n).hom := by
  have hlift := bernsteinCompactStandardCycleLift_homology D hD hDfin S hS hSfin r hP hQ
    hC hB hfull i₀ h₀ T H M hi hinc hder hM l hl h₁ X n ξ
  have hf : (lift n ξ) ≫ (K).homologyπ n ≫ ((a) n).inv = f :=
    (ModuleCat.mono_iff_injective ((b) n).hom).mp inferInstance (hlift.trans hξ.symm)
  have he := congrArg (fun v ↦ v ≫ ((a) n).hom) hf
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using he

set_option allowUnsafeReducibility true in
attribute [local semireducible] relativePairProjectiveResolutionArbitrary

open scoped TensorProduct

/-- On an original exterior coefficient tensor, the actual inverse chain
comparison is the original compact averaging comparison applied after the
inverse Bernstein tensor-coinvariant transfer. -/
theorem bernsteinCompactStandardChainIso_inv_projection (n : ℕ)
    (w : ⋀[ℂ]^n g) (x : X.V) (t : (TD).V) :
    (E).inv.f n (compactPairRelativeChainProjection H Q M hQ hi hB (Y) n
      (w ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] t))) =
      (c).hom.app ((K).X n) ((τ).inv.app ((J).complex.X n)
        ((coinvariantRelations (tensorProduct ((J).complex.X n) (TD) hB)).mkQ
          ((compactLieInducedGenerator H
            (relativeExteriorGKModule H Q M hQ hi hB hinc hder n).action
              (exteriorPower.map n H.toSubmodule.mkQ w) ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] t))) := by
  let u := (coinvariantRelations (tensorProduct ((J).complex.X n) (TD) hB)).mkQ
    ((compactLieInducedGenerator H
      (relativeExteriorGKModule H Q M hQ hi hB hinc hder n).action
        (exteriorPower.map n H.toSubmodule.mkQ w) ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] t)
  let L := (Eη) ≪≫ (Eτ)
  let f := Ra
  letI : IsIso f := by
    dsimp only [f, relativePairTensorCoinvariantAssocComparison]
    letI : IsIso (aK).hom := Iso.isIso_hom (aK)
    exact CategoryTheory.IsIso.comp_isIso'
      (f := (Functor.mapHomologicalComplex (CQ) (ComplexShape.down ℕ)).map (aK).hom)
      (h := (Er).inv)
      (Functor.map_isIso (Functor.mapHomologicalComplex (CQ) (ComplexShape.down ℕ)) (aK).hom)
      (Iso.isIso_inv (Er))
  let R := asIso f
  have ht : R.hom.f n u = compactPairRelativeChainProjection H Q M hQ hi hB (Y) n
      (w ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] t)) :=
    relativePairTensorCoinvariantAssocComparison_tmul H Q M hQ hi hB hinc hder hM
      l hl h₁ X (TD) n w x t
  have hi := congrArg (fun f ↦ f u) (HomologicalComplex.congr_hom R.hom_inv_id n)
  have hc := congrArg (L.inv.f n) hi
  change (E).inv.f n (R.hom.f n u) =
    (c).hom.app ((K).X n) ((τ).inv.app ((J).complex.X n) u) at hc
  exact (congrArg ((E).inv.f n) ht.symm).trans hc


end ClassicalFPP.PairHecke
