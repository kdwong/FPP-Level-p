import ClassicalFPP.BernsteinZuckermanCompactMultiplicity
import ClassicalFPP.CompactRelativeFreeHomology

/-! Compact multiplicities in complementary degrees of Bernstein and Zuckerman induction. -/

noncomputable section

open CategoryTheory WithConv Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

open CategoryTheory.Limits

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (hSfin : ∀ j, FiniteDimensional ℂ (S j).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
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
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (H)

private abbrev complementaryAmbientBernstein (n : ℕ) :
    Representations.{u} Q.ambientPair ⥤ Representations.{u} P.pairCoordinates :=
  let _ := PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  bernsteinDerived D hD hDfin S hS hSfin Q.compactPairRestriction
    P.preservesBracket Q.ambient_preservesBracket n

local notation "BΓ" => complementaryAmbientBernstein Q D hD hDfin S hS hSfin
local notation "RΓ" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)

private abbrev complementaryCompactBernstein (n : ℕ) : Representations.{u} (MPair) ⥤ Representations.{u} (KPair) :=
  let _ := PairHecke.enoughProjectives S hS hSfin hM
  bernsteinDerived D hD hDfin S hS hSfin (r) hK hM n

local notation "BK" => complementaryCompactBernstein Q D hD hDfin S hS hSfin hC
local notation "RK" => zuckermanDerived hK hM Q.restriction.toCoalgHom.toLinearMap

set_option maxHeartbeats 1000000 in
/-- Relative duality compares compact Bernstein and Zuckerman multiplicities
in complementary degrees for every compact Lie coefficient. -/
def bernsteinZuckermanComplementary_compactCoefficientHomIso (T : Representations.{u} (KPair))
    [FiniteDimensional ℂ T.V] (V : Representations.{u} (MPair))
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ)
    (j k : ℕ) (hjk : j + k = 2 * Q.degree) :
    ModuleCat.of ℂ (T ⟶ (BK j).obj V) ≅
      ModuleCat.of ℂ (T ⟶ (RK k).obj V) := by
  let _ : EnoughProjectives (Representations.{u} (MPair)) :=
    PairHecke.enoughProjectives S hS hSfin hM
  let _ : EnoughInjectives (Representations.{u} (MPair)) := enoughInjectives hM
  let _ : FiniteDimensional ℂ (restrictCompact (r) T).V :=
    inferInstanceAs (FiniteDimensional ℂ T.V)
  let V' := (tensorRight (finiteDualModule hB (restrictCompact (r) T)) hB).obj V
  let J := ProjectiveResolution.of V
  let I := CategoryTheory.InjectiveResolution.of V
  let hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀) :=
    CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
  let hBred : IsLinearlyReductive.{u} B :=
    CompactHecke.isLinearlyReductive_of_coalgebra_decomposition S hS j₀ hj₀ hB
  let b := bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin (r)
    hK hM hC hB T (P.compactLiePair_full hC) i₀ h₀ (H) (HPair)
    hi hinc hder hH (l) hl h₁ V J j
  let c := LieCochain.zuckermanCompactHomIsoRelativeCohomology (H) (MPair) (HPair)
    hM hi hB hinc hder hH hBred (r) hK (P.compactLiePair_full hC) hCred T V I k
  let m := Q.compactLeviRelativeHomologyIsoCohomologyUntwistedAt hC hB S hS j₀ hj₀ V' ε j k hjk
  exact b ≪≫ m ≪≫ c.symm

local notation "C" => Q.bernsteinZuckermanComplementary_compactCoefficientHomIso D hD hDfin S hS hSfin
  hC hB i₀ h₀ j₀ hj₀

set_option maxHeartbeats 1000000 in
/-- The ambient multiplicity comparison is the compact-coefficient comparison
conjugated by the two isomorphisms for restriction of the Lie algebra. -/
def bernsteinZuckermanComplementary_compactHomIso (T : Representations.{u} (KPair))
    [FiniteDimensional ℂ T.V] (X : Representations.{u} Q.ambientPair)
    (ε : Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ≃ₗ[ℂ] ℂ)
    (j k : ℕ) (hjk : j + k = 2 * Q.degree) :
    ModuleCat.of ℂ (T ⟶ (ResK).obj ((BΓ j).obj X)) ≅
      ModuleCat.of ℂ (T ⟶ (ResK).obj ((RΓ k).obj X)) := by
  let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let b := (Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB (l) hl h₁ j).app X
  let c := (Q.zuckermanDerived_compactLieIso hC hB k).app X
  exact F.mapIso b ≪≫ C T ((ResM).obj X) ε j k hjk ≪≫ F.mapIso c.symm

private theorem isZero_of_compactHom_equiv (X Y : Representations.{u} P.pairCoordinates)
    (h : ∀ T : Representations.{u} (KPair), ∀ [FiniteDimensional ℂ T.V],
      Nonempty ((T ⟶ (ResK).obj X) ≃ₗ[ℂ] (T ⟶ (ResK).obj Y)))
    (hy : IsZero Y) : IsZero X := by
  have hy' := congrArg Representations.linearMap ((IsZero.iff_id_eq_zero Y).mp hy)
  have hY : IsZero ((ResK).obj Y) :=
    (IsZero.iff_id_eq_zero _).mpr (Representations.hom_ext hy')
  have hx : IsZero ((ResK).obj X) := by
    apply Representations.isZero_of_finiteCompactHom (P.compactLiePair_full hC)
    intro T _ f
    obtain ⟨e⟩ := h T
    exact e.injective (hY.eq_of_tgt (e f) (e 0))
  have hx' := congrArg Representations.linearMap ((IsZero.iff_id_eq_zero _).mp hx)
  exact (IsZero.iff_id_eq_zero _).mpr (Representations.hom_ext hx')

include hC hB i₀ h₀ j₀ hj₀ in
set_option maxHeartbeats 900000 in
/-- For a fixed coefficient, vanishing of the derived Bernstein functor in
degree j is equivalent to vanishing of the derived Zuckerman functor in
degree k whenever j + k = 2S. It suffices to compare compact multiplicities. -/
theorem bernsteinZuckerman_complementary_isZero_iff (X : Representations.{u} Q.ambientPair)
    (j k : ℕ) (hjk : j + k = 2 * Q.degree) :
    IsZero ((BΓ j).obj X) ↔ IsZero ((RΓ k).obj X) := by
  obtain ⟨ε⟩ := Q.compactLeviDeterminantLine_nonempty_scalarEquiv hC
  let e (T : Representations.{u} (KPair)) [FiniteDimensional ℂ T.V] :=
    Q.bernsteinZuckermanComplementary_compactHomIso D hD hDfin S hS hSfin
      hC hB i₀ h₀ j₀ hj₀ T X ε j k hjk
  constructor
  · intro h
    refine isZero_of_compactHom_equiv hC _ _ ?_ h
    intro T _
    exact ⟨(e T).toLinearEquiv.symm⟩
  · intro h
    refine isZero_of_compactHom_equiv hC _ _ ?_ h
    intro T _
    exact ⟨(e T).toLinearEquiv⟩

end ClassicalFPP.ProperThetaStableParabolic
