import ClassicalFPP.CompactOppositeShapiroChains
import ClassicalFPP.RelativeDerivedCoinvariants
import ClassicalFPP.HermitianFormRestriction

noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open ClassicalFPP.RationalInduction ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

/-- A map of coefficients carries the class of a decomposable relative
chain to the class with the same exterior vector and the mapped coefficient. -/
private theorem postcomposeExteriorProjection {B g : Type u}
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation]
    (Q : GKCoordinates B H) [Q.Presentation]
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      P.adjoint.coact.comp H.incl.toLinearMap)
    (hB : AlgebraicPointsSeparate B) {V W : Representations.{u} P} (f : V ⟶ W)
    {X : ChainComplex (ModuleCat.{u} ℂ) ℕ}
    (F : X ⟶ compactPairRelativeChainComplex H P Q hP hi hB V)
    (G : X ⟶ compactPairRelativeChainComplex H P Q hP hi hB W)
    (hG : G = F ≫ compactPairRelativeCoefficientChainMap H P Q hP hi hB f)
    (n : ℕ) (x : X.X n) (w : ⋀[ℂ]^n g) (v : V.V) (u : W.V)
    (hF : F.f n x = compactPairRelativeChainProjection H P Q hP hi hB V n (w ⊗ₜ[ℂ] v))
    (hu : linearMap f v = u) :
    G.f n x = compactPairRelativeChainProjection H P Q hP hi hB W n (w ⊗ₜ[ℂ] u) := by
  subst G
  let c := compactPairRelativeCoefficientChainMap H P Q hP hi hB f
  have hc := compactPairRelativeCoefficientChainMap_projection H P Q hP hi hB f n (w ⊗ₜ[ℂ] v)
  have ht : exteriorChainMap LinearMap.id (linearMap f) n (w ⊗ₜ[ℂ] v) = w ⊗ₜ[ℂ] u := by
    simp only [exteriorChainMap, TensorProduct.map_tmul, exteriorPower.map_id, LinearMap.id_apply, hu]
  exact (congrArg (fun y ↦ c.f n y) hF).trans
    (hc.trans (congrArg (compactPairRelativeChainProjection H P Q hP hi hB W n) ht))

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (Z : Representations.{u} Q.leviPair)

local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "N" => Q.compactLeviTangent hC
local notation "NP" => Q.compactLeviTangentPair hC hB
local notation "U" => Q.compactOppositeNilradical
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hN" => Q.compactLeviTangentPair_adjoint hC hB
local notation "iN" => Q.compactLeviTangentPair_inclusion hC hB
local notation "fN" => Q.compactLeviTangentPair_full hC hB
local notation "dM" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hj" => Q.compactOppositeParabolicPair_adjoint hC hB
local notation "ij" => Q.compactOppositeParabolicPair_inclusion hC hB
local notation "r" => Q.compactLiePairRestriction hC

local instance tensorShapiroRestrictedFinite : FiniteDimensional ℂ (restrictCompact (r) T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "TD" => finiteDualModule hB (restrictCompact (r) T)
local notation "VZ" => Q.compactOppositeLeviCoefficient hC hB Z
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "I" => Q.compactOppositeInducedPair hC Z hB
local notation "Ind" => lieInductionFunctor (J) (M) (O) (hM) (hj) (ij) (dM)
local notation "IX" => tensorProduct (I) (TD) hB

/-- The actual induction--tensor isomorphism for the normalized compact
opposite-parabolic multiplicity coefficient. -/
def compactOppositeMultiplicityTensorIso : (Ind).obj (CY) ≅ (IX) :=
  pairInducedTensorIso (J) (M) (O) (hM) (hj) (ij) (dM) hB (VZ) (TD)

local notation "τ" => Q.compactOppositeMultiplicityTensorIso hC hB T Z

/-- The actual tensor isomorphism retains both original coefficient vectors. -/
theorem compactOppositeMultiplicityTensorIso_generator (z : (VZ).V) (t₀ : (TD).V) :
    linearMap (τ).hom (compactLieInducedGenerator (J) (CY).action (z ⊗ₜ[ℂ] t₀)) =
      compactLieInducedGenerator (J) (VZ).action z ⊗ₜ[ℂ] t₀ :=
  pairInducedTensorHom_generator (J) (M) (O) (hM) (hj) (ij) (dM) hB (VZ) (TD) z t₀

variable [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "F₀" => Q.compactOppositeNilradicalShapiroChainMap hC hB l hl h₁ (CY)
local notation "A" => Q.compactOppositeNilradicalChainComplex hC hB (CY)
local notation "Rel" => compactPairRelativeChainComplex (N) (M) (NP) (hM) (hN) hB
local notation "Cτ" => compactPairRelativeCoefficientChainMap (N) (M) (NP) (hM) (hN) hB (Iso.hom (τ))

/-- The canonical nilradical representative in the actual tensor of
compact opposite induction with the restricted contragredient. -/
def compactOppositeNilradicalTensorShapiroMap : (A) ⟶ Rel (IX) := (F₀) ≫ (Cτ)

local notation "F" => Q.compactOppositeNilradicalTensorShapiroMap hC hB T Z l hl h₁

/-- On absolute exterior tensors, the representative has the actual
inducing generator and the unchanged restricted-contragredient vector. -/
theorem compactOppositeNilradicalTensorShapiroMap_tmul (n : ℕ) (w : ⋀[ℂ]^n (U))
    (z : (VZ).V) (t₀ : (TD).V) :
    (F).f n (compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
      (CY).coaction n (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀))) =
    compactPairRelativeChainProjection (N) (M) (NP) (hM) (hN) hB (IX) n
      (exteriorPower.map n (J).incl.toLinearMap (exteriorPower.map n (U).incl.toLinearMap w) ⊗ₜ[ℂ]
        (compactLieInducedGenerator (J) (VZ).action z ⊗ₜ[ℂ] t₀)) :=
  postcomposeExteriorProjection (N) (M) (NP) (hM) (hN) hB (τ).hom
    (X := (A)) (F₀) (F) rfl n
    (compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
      (CY).coaction n (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀)))
    (exteriorPower.map n (J).incl.toLinearMap (exteriorPower.map n (U).incl.toLinearMap w))
    (compactLieInducedGenerator (J) (CY).action (z ⊗ₜ[ℂ] t₀))
    (compactLieInducedGenerator (J) (VZ).action z ⊗ₜ[ℂ] t₀)
    (Q.compactOppositeNilradicalShapiroChainMap_tmul hC hB l hl h₁ (CY) n w (z ⊗ₜ[ℂ] t₀))
    (Q.compactOppositeMultiplicityTensorIso_generator hC hB T Z z t₀)

section Multiplicities

variable {ι κ : Type u} [DecidableEq ι] [DecidableEq κ]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))

local notation "KP" => P.compactLiePair hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "fullK" => P.compactLiePair_full hC
local notation "BRel" => PairHecke.bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin
  (r) (hK) (hM) hC hB T (fullK) i₀ h₀ (N) (NP) (hN) (iN) (dM) (fN) l hl h₁
local notation "BDer" => PairHecke.bernsteinCompactHomIsoDerivedCoinvariant D hD hDfin S hS hSfin
  (r) (hK) (hM) hC hB (fullK) i₀ h₀ T
local notation "DerRel" => relativePairDerivedCoinvariantIso (N) (M) (NP) (hM) (hN) hB
  (iN) (dM) (fN) l hl h₁

/-- The actual Bernstein relative multiplicity comparison factors through
the same derived simultaneous coinvariants and standard relative normalization. -/
theorem compactBernsteinHomIsoRelativeHomology_factor (X : Representations.{u} (Q.compactLieAtLeviGroup hC))
    (R : ProjectiveResolution X) (n : ℕ) :
    BRel X R n = BDer X R n ≪≫ DerRel ((tensorRight (TD) hB).obj X) n := by
  letI := tensorRight_preservesProjectiveObjects hB (TD)
  let R' := Functor.mapProjectiveResolution (tensorRight (TD) hB) R
  let eta := PairHecke.bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin (r) (hK) (hM) hC hB T
  let etaR := (Functor.mapHomologicalComplexCompIso eta (ComplexShape.down ℕ)).app R.complex
  let a := PairHecke.bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin
    (r) (hK) (hM) hC (fullK) i₀ h₀ T X R n
  let u₀ := R'.isoLeftDerivedObj (coinvariantFunctor (M)) n
  let b₀ := relativePairCoinvariantHomologyIso (N) (M) (NP) (hM) (hN) hB
    (iN) (dM) (fN) l hl h₁ ((tensorRight (TD) hB).obj X) R' n
  have hb : u₀.hom ≫ b₀.hom = (DerRel ((tensorRight (TD) hB).obj X) n).hom :=
    congrArg (fun e₀ ↦ e₀.hom) (relativePairCoinvariantHomologyIso_factor (N) (M) (NP)
      (hM) (hN) hB (iN) (dM) (fN) l hl h₁ ((tensorRight (TD) hB).obj X) R' n)
  apply Iso.ext
  change a.hom ≫ HomologicalComplex.homologyMap etaR.hom n ≫ b₀.hom =
    (a.hom ≫ HomologicalComplex.homologyMap etaR.hom n ≫ u₀.inv) ≫
      (DerRel ((tensorRight (TD) hB).obj X) n).hom
  rw [← hb]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

local notation "dI" => Q.compactOppositeInduced_compactHomIsoDerivedCoinvariant hC hB
  D hD hDfin S hS hSfin i₀ h₀ T Z
local notation "DR" => lieInductionDerivedRelativeHomologyIso (J) (M) (O) (hM) (hj) (ij) (dM) (CY)
  (N) (NP) (hN) (iN) (fN) hB l hl h₁

/-- The pre-existing multiplicity comparison and actual Shapiro map,
transferred through the actual tensor isomorphism, recover the original
Bernstein relative-homology class of compact opposite induction. -/
theorem compactOppositeInduced_compactHomIso_tensorShapiro (n : ℕ) :
    ((dI) n).hom ≫ ((DR) n).hom ≫ HomologicalComplex.homologyMap (Cτ) n =
      (BRel (I) (ProjectiveResolution.of (I)) n).hom := by
  let c := ((coinvariantFunctor (M)).leftDerived n).mapIso (τ)
  let s := (lieInductionDerivedCoinvariantIso (J) (M) (O) (hM) (hj) (ij) (dM) n).app (CY)
  let a := BDer (I) (ProjectiveResolution.of (I)) n
  let d₀ := DerRel ((Ind).obj (CY)) n
  let d₁ := DerRel (IX) n
  have hd : ((dI) n).hom = a.hom ≫ c.inv ≫ s.inv := rfl
  have hs : ((DR) n).hom = s.hom ≫ d₀.hom := rfl
  have hn : c.hom ≫ d₁.hom = d₀.hom ≫ HomologicalComplex.homologyMap (Cτ) n :=
    relativePairDerivedCoinvariantIso_naturality (N) (M) (NP) (hM) (hN) hB
      (iN) (dM) (fN) l hl h₁ (τ).hom n
  have ha : (BRel (I) (ProjectiveResolution.of (I)) n).hom = a.hom ≫ d₁.hom :=
    congrArg (fun eta ↦ eta.hom)
      (Q.compactBernsteinHomIsoRelativeHomology_factor hC hB T l hl h₁
        D hD hDfin S hS hSfin i₀ h₀ (I) (ProjectiveResolution.of (I)) n)
  rw [hd, hs]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  calc
    _ = a.hom ≫ c.inv ≫ (c.hom ≫ d₁.hom) := congrArg (a.hom ≫ c.inv ≫ ·) hn.symm
    _ = a.hom ≫ d₁.hom := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := ha.symm

local notation "UC" => Q.oppositeInducedCompactSubmodule hC Z
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)

private def tensorBottomLayerRealization : (I) ≅ (UM) :=
  Classical.choose (Q.exists_compactOppositeInducedPair_iso hC Z hB)

local notation "EU" => Q.tensorBottomLayerRealization hC hB Z
local notation "CU" => compactPairRelativeCoefficientChainMap (N) (M) (NP) (hM) (hN) hB
  (CategoryTheory.Functor.map (tensorRight (TD) hB) (Iso.hom (EU)))
local notation "UX" => tensorProduct (UM) (TD) hB

/-- The explicit nilradical representative in the actual compact submodule
used by the established bottom-layer morphism. -/
def compactBottomLayerNilradicalChainMap : (A) ⟶ Rel (UX) := (F) ≫ (CU)

local notation "FU" => Q.compactBottomLayerNilradicalChainMap hC hB T Z l hl h₁

/-- The representative in the actual compact submodule retains the
prescribed exterior inclusion and original two coefficient vectors. -/
theorem compactBottomLayerNilradicalChainMap_tmul (n : ℕ) (w : ⋀[ℂ]^n (U))
    (z : (VZ).V) (t₀ : (TD).V) :
    (FU).f n (compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
      (CY).coaction n (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀))) =
    compactPairRelativeChainProjection (N) (M) (NP) (hM) (hN) hB (UX) n
      (exteriorPower.map n (J).incl.toLinearMap (exteriorPower.map n (U).incl.toLinearMap w) ⊗ₜ[ℂ]
        (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action z) ⊗ₜ[ℂ] t₀)) :=
  postcomposeExteriorProjection (N) (M) (NP) (hM) (hN) hB
    ((tensorRight (TD) hB).map (EU).hom) (X := (A)) (F) (FU) rfl n
    (compactAbsoluteChainProjection (Q.compactOppositeRadicalCoaction hC hB)
      (CY).coaction n (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀)))
    (exteriorPower.map n (J).incl.toLinearMap (exteriorPower.map n (U).incl.toLinearMap w))
    (compactLieInducedGenerator (J) (VZ).action z ⊗ₜ[ℂ] t₀)
    (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action z) ⊗ₜ[ℂ] t₀)
    (Q.compactOppositeNilradicalTensorShapiroMap_tmul hC hB T Z l hl h₁ n w z t₀) rfl

/-- Under its actual inclusion in ambient opposite induction, the chosen
compact-submodule realization has the original ambient inducing generator. -/
theorem compactBottomLayerOppositeIso_generator (z : (Q.normalizedLevi Z).V) :
    (UC).inclusion (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action z)) =
      compactLieInducedGenerator Q.oppositeParabolic
        ((Q.normalizedLevi Z).action.comp Q.oppositeLeviProjection) z := by
  have hz := Classical.choose_spec (Q.exists_compactOppositeInducedPair_iso hC Z hB)
    (1 : UniversalEnvelopingAlgebra ℂ P.k) z
  simp only [one_smul, map_one] at hz
  with_unfolding_all exact hz

local notation "DB" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin (r) (hK) (hM)
local notation "bU" => Q.compactBottomLayer_compactHomIsoNilradicalHomology hC hB
  D hD hDfin S hS hSfin i₀ h₀ T l hl h₁ Z
local notation "dU" => Q.compactBottomLayer_compactHomIsoDerivedCoinvariant hC hB
  D hD hDfin S hS hSfin i₀ h₀ T Z

/-- The existing bottom-layer multiplicity isomorphism computes exactly
the original Bernstein relative-homology class through the explicit
nilradical representative in the actual compact submodule. -/
theorem compactBottomLayerNilradicalChainMap_homology (n : ℕ) :
    ((bU) n).hom ≫ HomologicalComplex.homologyMap (FU) n =
      (BRel (UM) (ProjectiveResolution.of (UM)) n).hom := by
  let q := ((linearCoyoneda ℂ _).obj (Opposite.op T)).mapIso (((DB) n).mapIso (EU))
  let RI := BRel (I) (ProjectiveResolution.of (I)) n
  let RU := BRel (UM) (ProjectiveResolution.of (UM)) n
  let JI := ProjectiveResolution.of (I)
  let JU := ProjectiveResolution.of (UM)
  let ψ : ProjectiveResolution.Hom JI JU (EU).hom :=
    { hom := ProjectiveResolution.lift (EU).hom JI JU
      hom_f_zero_comp_π_f_zero := by
        rw [ChainComplex.single₀_map_f_zero]
        exact ProjectiveResolution.lift_commutes_zero (EU).hom JI JU }
  have hd : ((dU) n).hom = q.inv ≫ ((dI) n).hom := rfl
  have h₀' := Q.compactBottomLayer_compactHomIsoNilradicalHomology_shapiro hC hB
    l hl h₁ D hD hDfin S hS hSfin i₀ h₀ T Z n
  have hI := Q.compactOppositeInduced_compactHomIso_tensorShapiro hC hB T Z l hl h₁
    D hD hDfin S hS hSfin i₀ h₀ n
  have hU : q.hom ≫ RU.hom = RI.hom ≫ HomologicalComplex.homologyMap (CU) n :=
    PairHecke.bernsteinCompactHomIsoRelativeHomology_naturality D hD hDfin S hS hSfin
      (r) (hK) (hM) hC hB T (fullK) i₀ h₀ (N) (NP) (hN) (iN) (dM) (fN)
      l hl h₁ (EU).hom JI JU ψ n
  change ((bU) n).hom ≫ HomologicalComplex.homologyMap (((F₀) ≫ (Cτ)) ≫ (CU)) n = RU.hom
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  calc
    _ = (((bU) n).hom ≫ HomologicalComplex.homologyMap (F₀) n) ≫
        (HomologicalComplex.homologyMap (Cτ) n ≫ HomologicalComplex.homologyMap (CU) n) := by
      simp only [Category.assoc]
    _ = (((dU) n).hom ≫ ((DR) n).hom) ≫
        (HomologicalComplex.homologyMap (Cτ) n ≫ HomologicalComplex.homologyMap (CU) n) :=
      congrArg (· ≫ (HomologicalComplex.homologyMap (Cτ) n ≫ HomologicalComplex.homologyMap (CU) n)) h₀'
    _ = q.inv ≫ ((((dI) n).hom ≫ ((DR) n).hom ≫ HomologicalComplex.homologyMap (Cτ) n) ≫
        HomologicalComplex.homologyMap (CU) n) := by rw [hd]; simp only [Category.assoc]
    _ = q.inv ≫ (RI.hom ≫ HomologicalComplex.homologyMap (CU) n) :=
      congrArg (fun x ↦ q.inv ≫ (x ≫ HomologicalComplex.homologyMap (CU) n)) hI
    _ = q.inv ≫ (q.hom ≫ RU.hom) := congrArg (q.inv ≫ ·) hU.symm
    _ = _ := Iso.inv_hom_id_assoc _ _

/-- Every prescribed nilradical cycle representing the established
bottom-layer multiplicity gives its actual Bernstein relative class. -/
theorem compactBottomLayerNilradicalChainMap_apply_cycle (n : ℕ)
    (f : T ⟶ ((DB) n).obj (UM)) (ξ : (A).cycles n)
    (hξ : ((bU) n).hom f = (A).homologyπ n ξ) :
    (BRel (UM) (ProjectiveResolution.of (UM)) n).hom f =
      (Rel (UX)).homologyπ n (HomologicalComplex.cyclesMap (FU) n ξ) := by
  have he := congrArg (fun m ↦ m f)
    (Q.compactBottomLayerNilradicalChainMap_homology hC hB T Z l hl h₁
      D hD hDfin S hS hSfin i₀ h₀ n)
  exact he.symm.trans ((congrArg (HomologicalComplex.homologyMap (FU) n) hξ).trans
    (congrArg (fun m ↦ m ξ) (HomologicalComplex.homologyπ_naturality (FU) n)))

/-- The algebraically induced opposite form, restricted to the actual
bottom-layer compact coefficient, has exactly the original Levi form on
its prescribed inducing generators. No positivity hypothesis is imposed. -/
theorem exists_compactBottomLayerGeneratorHermitianForm
    (hreal : P.AdjointDefinedOverReal)
    (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal)) :
    ∃ H : (Q.oppositeInducedPair (Q.normalizedLevi Z)).InvariantHermitianForm
        (Q.ambientPairConjugation hreal),
      ∀ z w : Z.V,
        (Q.oppositeInducedCompactHermitianForm hC Z hreal H).toForm
          (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action z))
          (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action w)) = bZ.toForm z w := by
  obtain ⟨H, hbase, _⟩ := Q.exists_normalizedOppositeAlgebraicHermitian Z hreal bZ
  refine ⟨H, fun z w ↦ ?_⟩
  have hz := Q.compactBottomLayerOppositeIso_generator hC hB Z z
  have hw := Q.compactBottomLayerOppositeIso_generator hC hB Z w
  change H.toForm ((UC).inclusion (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action z)))
      ((UC).inclusion (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action w))) = _
  exact (congrArg₂ (fun x y ↦ H.toForm x y) hz hw).trans (hbase z w)

end Multiplicities

end ClassicalFPP.ProperThetaStableParabolic
