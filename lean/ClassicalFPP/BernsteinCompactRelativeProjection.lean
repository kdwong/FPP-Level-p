import ClassicalFPP.BernsteinCompactRelativeHomology
import ClassicalFPP.BernsteinDerivedCoinvariantProjection

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.PairModule
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : AlgebraicPair C g} {Q : AlgebraicPair B g}
  (r : AlgebraicPair.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  [FiniteDimensional ℂ g] [EnoughProjectives (PairModule.{u} Q)]
  (hfull : Function.Surjective P.inclusion)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (H : LieSubalgebra ℂ g) (M : AlgebraicPair B H)
  (hi : (H.incl.toLinearMap.rTensor B).comp M.adjoint.coact = Q.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp M.inclusion = Q.inclusion)
  (hder : letI := Q.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅Q.inclusion d, x⁆)
  (hM : Function.Surjective M.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "LInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "C₁" => coinvariantFunctor P
local notation "C₀" => coinvariantFunctor Q
local notation "σ" => ComplexShape.down ℕ
local notation "V" => bernsteinDerivedCoinvariantIso D hD hDfin S hS hSfin r hP hQ hB hfull i₀ h₀
local notation "R" => LieCochain.relativePairCoinvariantHomologyIso H Q M hQ hi hB hinc hder hM l hl h₁
local notation "RC" => LieCochain.compactPairRelativeChainComplex H Q M hQ hi hB
local notation "RF" => LieCochain.compactPairRelativeCoefficientChainMap H Q M hQ hi hB

/-- The simultaneous compact coinvariants of a derived Bernstein module
are identified with relative Lie algebra homology of its coefficient. -/
def bernsteinDerivedCoinvariantIsoRelativeHomology (X : PairModule.{u} Q)
    (J : ProjectiveResolution X) (n : ℕ) :
    (C₁).obj (((LInd) n).obj X) ≅ (RC X).homology n :=
  (V) X J n ≪≫ (R) X J n

local notation "VR" => bernsteinDerivedCoinvariantIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ
  hB hfull i₀ h₀ H M hi hinc hder hM l hl h₁

set_option maxHeartbeats 1450000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative-homology comparison for Bernstein coinvariants commutes
with coefficient morphisms and allows arbitrary projective resolutions. -/
theorem bernsteinDerivedCoinvariantIsoRelativeHomology_naturality
    {X Y : PairModule.{u} Q} (f : X ⟶ Y) (J : ProjectiveResolution X) (K : ProjectiveResolution Y)
    (n : ℕ) :
    (C₁).map (((LInd) n).map f) ≫ ((VR) Y K n).hom =
      ((VR) X J n).hom ≫ HomologicalComplex.homologyMap ((RF) f) n := by
  let ψ : ProjectiveResolution.Hom J K f :=
    { hom := ProjectiveResolution.lift f J K
      hom_f_zero_comp_π_f_zero := by
        rw [ChainComplex.single₀_map_f_zero]
        exact ProjectiveResolution.lift_commutes_zero f J K }
  let d := HomologicalComplex.homologyMap (((C₀).mapHomologicalComplex (σ)).map ψ.hom) n
  have hV : (C₁).map (((LInd) n).map f) ≫ ((V) Y K n).hom =
      ((V) X J n).hom ≫ d :=
    bernsteinDerivedCoinvariantIso_naturality D hD hDfin S hS hSfin r hP hQ hB hfull i₀ h₀ f J K ψ n
  have hR : d ≫ ((R) Y K n).hom =
      ((R) X J n).hom ≫ HomologicalComplex.homologyMap ((RF) f) n :=
    LieCochain.relativePairCoinvariantHomologyIso_naturality H Q M hQ hi hB hinc hder hM l hl h₁
      f J K ψ n
  change (C₁).map (((LInd) n).map f) ≫ ((V) Y K n).hom ≫ ((R) Y K n).hom =
    (((V) X J n).hom ≫ ((R) X J n).hom) ≫ HomologicalComplex.homologyMap ((RF) f) n
  calc
    _ = ((C₁).map (((LInd) n).map f) ≫ ((V) Y K n).hom) ≫ ((R) Y K n).hom :=
      (Category.assoc _ _ _).symm
    _ = (((V) X J n).hom ≫ d) ≫ ((R) Y K n).hom := congrArg (· ≫ ((R) Y K n).hom) hV
    _ = ((V) X J n).hom ≫ (d ≫ ((R) Y K n).hom) := Category.assoc _ _ _
    _ = _ := (congrArg (((V) X J n).hom ≫ ·) hR).trans (Category.assoc _ _ _).symm

variable (T : PairModule.{u} P) [FiniteDimensional ℂ T.V]

local notation "U" => finiteDualModule hC T
local notation "U₀" => restrictCompact r (U)
local notation "T₀" => restrictCompact r T
local instance bernsteinRelativeRestrictedFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "T₀ᵛ" => finiteDualModule hB (T₀)
local notation "B₀" => tensorRight (U₀) hB
local notation "B₁" => tensorRight (T₀ᵛ) hB
local notation "d" => restrictCompactFiniteDualIso r hC hB T
local notation "k" => tensorRightFactorNatTrans hB (Iso.hom (d))
local notation "a" => compactCoinvariantHomIso hC hfull D hD i₀ h₀ T
local notation "p" => bernsteinDerivedTensorIsoObj D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (U)
local notation "m" => bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ
  hC hB T hfull i₀ h₀ H M hi hinc hder hM l hl h₁

local instance bernsteinRelativeRestrictedDualFinite : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))
local instance bernsteinRelativeFirstProjects : (B₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (U₀)
local instance bernsteinRelativeSecondProjects : (B₁).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (T₀ᵛ)

set_option maxHeartbeats 4100000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative-homology computation of compact multiplicities factors
through the actual Bernstein tensor projection and the transfer of coinvariants. -/
theorem bernsteinCompactHomIsoRelativeHomology_projection (X : PairModule.{u} Q)
    (J : ProjectiveResolution X) (n : ℕ) :
    ((m) X J n).hom = (a).inv.app (((LInd) n).obj X) ≫
      (C₁).map (((p) J n).hom ≫ ((LInd) n).map ((k).app X)) ≫
      ((VR) ((B₁).obj X) ((B₁).mapProjectiveResolution J) n).hom := by
  let X₀ := (B₀).obj X
  let X₁ := (B₁).obj X
  let J₀ := (B₀).mapProjectiveResolution J
  let J₁ := (B₁).mapProjectiveResolution J
  let ψ := LeftDerived.mapProjectiveResolutionHom J (k)
  let δ := HomologicalComplex.homologyMap (((C₀).mapHomologicalComplex (σ)).map ψ.hom) n
  let β₀ := ((V) X₀ J₀ n).hom
  let β₁ := ((V) X₁ J₁ n).hom
  let γ := ((R) X₁ J₁ n).hom
  let α := (a).inv.app (((LInd) n).obj X)
  let π := (C₁).map (((p) J n).hom)
  let μ := (C₁).map (((LInd) n).map ((k).app X))
  have hβ : μ ≫ β₁ = β₀ ≫ δ :=
    bernsteinDerivedCoinvariantIso_naturality D hD hDfin S hS hSfin r hP hQ hB hfull i₀ h₀
      ((k).app X) J₀ J₁ ψ n
  let c := (bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
    hC hfull i₀ h₀ T X J n).hom
  let t := HomologicalComplex.homologyMap
    ((Functor.mapHomologicalComplexCompIso
      (bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T) (σ)).app J.complex).hom n
  have hc : c ≫ t = α ≫ π ≫ β₀ ≫ δ :=
    bernsteinCompactHomIsoCoinvariantHomology_projection D hD hDfin S hS hSfin r hP hQ
      hfull i₀ h₀ hC hB T X J n
  have hπ : (C₁).map (((p) J n).hom ≫ ((LInd) n).map ((k).app X)) = π ≫ μ :=
    (C₁).map_comp _ _
  change c ≫ t ≫ γ = α ≫ (C₁).map (((p) J n).hom ≫ ((LInd) n).map ((k).app X)) ≫ β₁ ≫ γ
  calc
    _ = (c ≫ t) ≫ γ := (Category.assoc _ _ _).symm
    _ = (α ≫ π ≫ β₀ ≫ δ) ≫ γ := congrArg (· ≫ γ) hc
    _ = (α ≫ π ≫ μ ≫ β₁) ≫ γ :=
      congrArg (fun f ↦ (α ≫ π ≫ f) ≫ γ) hβ.symm
    _ = _ := by
      rw [hπ]
      simp only [Category.assoc]

end ClassicalFPP.PairHecke
