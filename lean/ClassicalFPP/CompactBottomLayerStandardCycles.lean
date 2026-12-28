import ClassicalFPP.BernsteinCompactStandardCycles
import ClassicalFPP.CompactBottomLayerExtPairing

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct BigOperators

namespace ClassicalFPP.LieCochain

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (T : Representations.{u} P)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

/-- In degree `n` of the relative resolution, tensor the induced exterior
generator with a vector in the coefficient module. -/
def relativeResolutionGenerator (n : ℕ) (w : ⋀[ℂ]^n g) (t : T.V) :
    ((relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ T l hl h₁).complex.X n).V :=
  compactLieInducedGenerator H (relativeExteriorGKModule H P Q hP hi hB hinc hder n).action
    (exteriorPower.map n H.toSubmodule.mkQ w) ⊗ₜ[ℂ] t

end ClassicalFPP.LieCochain

namespace ClassicalFPP.ProperThetaStableParabolic

set_option allowUnsafeReducibility true in
attribute [local irreducible] PairHecke.bernsteinFunctor

universe u
variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (Z : Representations.{u} Q.leviPair)
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
  [EnoughProjectives (Representations.{u} (Q.compactOppositeParabolicPair hC hB))]
  [EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC))]

local notation "MP" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "HP" => Q.compactLeviTangentPair hC hB
local notation "N" => Q.compactOppositeNilradical
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "r" => Q.compactLiePairRestriction hC
local notation "hK" => P.compactLiePair_preservesBracket hC
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "l" => CompactHecke.localUnit S hS (Singleton.singleton j₀)
local notation "hl" => CompactHecke.integralAtTrivial_left S hS j₀ hj₀
local notation "h₁" => CompactHecke.integralAtTrivial_one S hS j₀ hj₀
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)

local instance bottomCycleRestrictedFinite :
    FiniteDimensional ℂ (restrictCompact (r) T).V := inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "TD" => finiteDualModule hB (restrictCompact (r) T)
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "A" => Q.compactOppositeNilradicalChainComplex hC hB (CY)
local notation "FU" => Q.compactBottomLayerNilradicalChainMap hC hB T Z (l) (hl) (h₁)
local notation "Y" => tensorProduct (UM) (TD) hB
local notation "Rel" => compactPairRelativeChainComplex (H) (MP) (HP) (hM) (hi) hB (Y)
local notation "StdJ" => relativePairProjectiveResolutionArbitrary
  (H) (MP) (HP) (hM) (hi) hB (hinc) (hder) (hH) (UM) (l) (hl) (h₁)
local notation "Ind" => PairHecke.bernsteinFunctor D hD hDfin S hS hSfin (r) (hK) (hM)
local notation "StdC" => Functor.obj (Functor.mapHomologicalComplex (Ind) (ComplexShape.down ℕ))
  (ProjectiveResolution.complex (StdJ))
local notation "BK" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin (r) (hK) (hM)
local notation "StdA" => PairHecke.bernsteinDerived_isoResolution D hD hDfin S hS hSfin
  (r) (hK) (hM) (UM) (StdJ)
local notation "bU" => Q.compactBottomLayer_compactHomIsoNilradicalHomology hC hB
  D hD hDfin S hS hSfin i₀ h₀ T (l) (hl) (h₁) Z
local notation "E" => PairHecke.bernsteinCompactStandardChainIso D hD hDfin S hS hSfin
  (r) (hK) (hM) hC hB (P.compactLiePair_full hC) i₀ h₀ T
  (H) (HP) (hi) (hinc) (hder) (hH) (l) (hl) (h₁) (UM)
local notation "c" => compactCoinvariantHomIso hC (P.compactLiePair_full hC) D hD i₀ h₀ T
local notation "τ" => PairHecke.bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin
  (r) (hK) (hM) hC hB T

/-- The actual prescribed nilradical cycle determines an equivariant cycle
in the standard Bernstein complex of the original compact coefficient. -/
def compactBottomLayerStandardCycleLift (n : ℕ) (ξ : (A).cycles n) : T ⟶ (StdC).cycles n :=
  PairHecke.bernsteinCompactStandardCycleLift D hD hDfin S hS hSfin (r) (hK) (hM)
    hC hB (P.compactLiePair_full hC) i₀ h₀ T (H) (HP) (hi) (hinc) (hder) (hH)
    (l) (hl) (h₁) (UM) n (HomologicalComplex.cyclesMap (FU) n ξ)

local notation "lift" => Q.compactBottomLayerStandardCycleLift hC hB T Z
  D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀

private theorem apply_on_mapped_cycle
    {K₁ K₂ : ChainComplex (ModuleCat.{u} ℂ) ℕ} (u₀ : K₁ ⟶ K₂) (n : ℕ)
    (x : K₁.cycles n) {W : Type*} (f : K₂.X n → W)
    {w : W} (hw : w = f (K₂.iCycles n (HomologicalComplex.cyclesMap u₀ n x))) :
    w = f (u₀.f n (K₁.iCycles n x)) :=
  hw.trans (congrArg (fun g : K₁.cycles n ⟶ K₂.X n ↦ f (g x))
    (HomologicalComplex.cyclesMap_i u₀ n))

/-- The term of the constructed lift is the inverse actual chain comparison
of the original nilradical chain image. -/
theorem compactBottomLayerStandardCycleLift_i (n : ℕ) (ξ : (A).cycles n) :
    (lift n ξ) ≫ (StdC).iCycles n = (E).inv.f n ((FU).f n ((A).iCycles n ξ)) := by
  have h := PairHecke.bernsteinCompactStandardCycleLift_i D hD hDfin S hS hSfin
    (r) (hK) (hM) hC hB (P.compactLiePair_full hC) i₀ h₀ T
    (H) (HP) (hi) (hinc) (hder) (hH) (l) (hl) (h₁) (UM) n
    (HomologicalComplex.cyclesMap (FU) n ξ)
  exact apply_on_mapped_cycle (FU) n ξ (fun x ↦ (E).inv.f n x) h

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativePairProjectiveResolutionArbitrary

/-- Transport of finite expansions between two coefficient spaces. -/
abbrev CycleExpansion (U₁ U₃ : ModuleCat.{u} ℂ) (x : U₁) (y : U₃)
    {ι₀ : Type u} (s₀ : Finset ι₀) (v : ι₀ → U₁) (b : ι₀ → U₃) : Prop :=
  x = ∑ a ∈ s₀, v a → y = ∑ a ∈ s₀, b a

private theorem image_of_finite_cycle
    {U₁ U₂ U₃ : ModuleCat.{u} ℂ} (d : U₁ ⟶ U₂) (e : U₂ ⟶ U₃)
    {F G L : Type u} (p : F → G → L → U₁) (q : F → G → L → U₃)
    (h : ∀ a b c₀, e (d (p a b c₀)) = q a b c₀)
    (x : U₁) (y : U₃) (hy : y = e (d x))
    {ι₀ : Type u} (s₀ : Finset ι₀) (w : ι₀ → F) (z : ι₀ → G) (t₀ : ι₀ → L) :
    CycleExpansion U₁ U₃ x y s₀
      (fun a ↦ p (w a) (z a) (t₀ a)) (fun a ↦ q (w a) (z a) (t₀ a)) := by
  intro hx
  rw [hy, hx, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun a _ ↦ h (w a) (z a) (t₀ a))

private theorem image_on_coefficient
    {U₁ U₂ U₃ : ModuleCat.{u} ℂ} (d : U₁ ⟶ U₂) (e : U₂ ⟶ U₃)
    (p : U₁) (b : U₃) (p' : U₁) {v : U₂} {b' : U₃}
    (hp : p = p') (hd : d p' = v) (he : e v = b') (hb : b' = b) :
    e (d p) = b := by
  rw [hp, hd, he, hb]

/-- The class of a pure nilradical coefficient in the compact coinvariants. -/
def compactBottomLayerProjectedTerm (n : ℕ) (w₁ : ⋀[ℂ]^n (N))
    (z₁ : Z.V) (v₁ : (TD).V) : (A).X n :=
  compactAbsoluteChainProjection (cN) (CY).coaction n (w₁ ⊗ₜ[ℂ] (z₁ ⊗ₜ[ℂ] v₁))

local notation "pterm" => Q.compactBottomLayerProjectedTerm hC hB T Z

/-- A single exterior coefficient in the standard Bernstein resolution. -/
def compactBottomLayerStandardTerm (n : ℕ) (w₁ : ⋀[ℂ]^n (N))
    (z₁ : Z.V) (v₁ : (TD).V) : T ⟶ (StdC).X n :=
      (c).hom.app ((StdC).X n) ((τ).inv.app ((StdJ).complex.X n)
        ((coinvariantRelations (tensorProduct ((StdJ).complex.X n) (TD) hB)).mkQ
          (relativeResolutionGenerator (H) (MP) (HP) (hM) (hi) hB (hinc) (hder)
            (hH) (UM) (l) (hl) (h₁) n
            (exteriorPower.map n (LieSubalgebra.incl (J)).toLinearMap
              (exteriorPower.map n (LieSubalgebra.incl (N)).toLinearMap w₁))
            (Q.compactBottomLayerGeneratorComoduleHom hC hB Z z₁) ⊗ₜ[ℂ] v₁)))

local notation "sterm" => Q.compactBottomLayerStandardTerm hC hB T Z D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀

/-- The value of the standard chain lift on one exterior coefficient. -/
private theorem standardLift_exterior_coefficient (n : ℕ) (w₁ : ⋀[ℂ]^n (N))
    (z₁ : Z.V) (v₁ : (TD).V) :
    (E).inv.f n ((FU).f n (pterm n w₁ z₁ v₁)) =
      sterm n w₁ z₁ v₁ := by
  let v := exteriorPower.map n (LieSubalgebra.incl (J)).toLinearMap
    (exteriorPower.map n (LieSubalgebra.incl (N)).toLinearMap w₁)
  let π := fun t : (UM).V ↦
    compactPairRelativeChainProjection (H) (MP) (HP) (hM) (hi) hB (Y) n
      (v ⊗ₜ[ℂ] (t ⊗ₜ[ℂ] v₁))
  have ht := Q.compactBottomLayerNilradicalChainMap_tmul hC hB T Z
    (l) (hl) (h₁) n w₁ z₁ v₁
  have hg := Q.compactBottomLayerGeneratorComoduleHom_apply hC hB Z z₁
  have he := ht.trans (congrArg π hg.symm)
  have hp := PairHecke.bernsteinCompactStandardChainIso_inv_projection
    D hD hDfin S hS hSfin (r) (hK) (hM) hC hB (P.compactLiePair_full hC) i₀ h₀ T
    (H) (HP) (hi) (hinc) (hder) (hH) (l) (hl) (h₁) (UM) n v
    (Q.compactBottomLayerGeneratorComoduleHom hC hB Z z₁) v₁
  exact image_on_coefficient ((FU).f n) ((E).inv.f n)
    (pterm n w₁ z₁ v₁) (sterm n w₁ z₁ v₁)
    (compactAbsoluteChainProjection (cN) (CY).coaction n (w₁ ⊗ₜ[ℂ] (z₁ ⊗ₜ[ℂ] v₁)))
    rfl he hp rfl

set_option maxHeartbeats 180000 in
/-- The actual standard lift retains the entire finite nilradical coefficient
representative. Closedness is required only of the total cycle. -/
theorem compactBottomLayerStandardCycleLift_sum (n : ℕ) {α : Type u}
    (s : Finset α) (w : α → ⋀[ℂ]^n (N)) (z : α → Z.V) (t₀ : α → (TD).V)
    (ξ : (A).cycles n) :
    CycleExpansion ((A).X n) (ModuleCat.of ℂ (T ⟶ (StdC).X n))
      ((A).iCycles n ξ) ((lift n ξ) ≫ (StdC).iCycles n) s
      (fun a ↦ pterm n (w a) (z a) (t₀ a))
      (fun a ↦ sterm n (w a) (z a) (t₀ a)) := by
  have hc := Q.compactBottomLayerStandardCycleLift_i hC hB T Z
    D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ n ξ
  exact image_of_finite_cycle ((FU).f n) ((E).inv.f n) (pterm n) (sterm n)
    (Q.standardLift_exterior_coefficient hC hB T Z D hD hDfin S hS hSfin i₀ h₀ j₀ hj₀ n)
    ((A).iCycles n ξ) ((lift n ξ) ≫ (StdC).iCycles n) hc s w z t₀

/-- This is an actual cycle lift of the original bottom-layer multiplicity
morphism, independent of the resolution used in its existing definition. -/
theorem compactBottomLayerStandardCycleLift_lifts (n : ℕ)
    (f : T ⟶ ((BK) n).obj (UM)) (ξ : (A).cycles n)
    (hξ : ((bU) n).hom f = (A).homologyπ n ξ) :
    (lift n ξ) ≫ (StdC).homologyπ n = f ≫ ((StdA) n).hom := by
  have hrelative := Q.compactBottomLayerNilradicalChainMap_apply_cycle hC hB T Z
    (l) (hl) (h₁) D hD hDfin S hS hSfin i₀ h₀ n f ξ hξ
  have hres := PairHecke.bernsteinCompactHomIsoRelativeHomology_resolution
    D hD hDfin S hS hSfin (r) (hK) (hM) hC hB (P.compactLiePair_full hC)
    i₀ h₀ (H) (HP) (hi) (hinc) (hder) (hH) (l) (hl) (h₁) T
    (UM) (StdJ) (ProjectiveResolution.of (UM)) n
  have hclass := (congrArg (fun e ↦ e f) hres).trans hrelative
  exact PairHecke.bernsteinCompactStandardCycleLift_lifts D hD hDfin S hS hSfin
    (r) (hK) (hM) hC hB (P.compactLiePair_full hC) i₀ h₀ T
    (H) (HP) (hi) (hinc) (hder) (hH) (l) (hl) (h₁) (UM) n f
    (HomologicalComplex.cyclesMap (FU) n ξ) hclass

end ClassicalFPP.ProperThetaStableParabolic
