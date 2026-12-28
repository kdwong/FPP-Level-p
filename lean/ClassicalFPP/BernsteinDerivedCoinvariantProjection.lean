import ClassicalFPP.BernsteinCompactRelativeHomology
import ClassicalFPP.BernsteinTensorCoinvariantProjection
import ClassicalFPP.CompactCoinvariantExactness
import ClassicalFPP.HomologyComparisonComposition

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {C g ι : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation]
  (hfull : Function.Surjective P.inclusion)
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))

private def compactCoinvariantQuotient (X : Representations.{u} P) :
    let _ := X.coaction
    coinvariantSpace X ≃ₗ[ℂ] (X.V ⧸ CompactHecke.coinvariantRelations C X.V) :=
  let _ := X.coaction
  Submodule.quotEquivOfEq _ _ (coinvariantRelations_eq_compact hfull X)

private theorem compactCoinvariantQuotient_naturality {X Y : Representations.{u} P} (f : X ⟶ Y)
    (z : coinvariantSpace X) :
    let _ := X.coaction
    let _ := Y.coaction
    compactCoinvariantQuotient hfull Y (((coinvariantFunctor P).map f).hom z) =
      CompactHecke.coinvariantMap ⟨linearMap f, (morphism_intertwines f).2.symm⟩
        (compactCoinvariantQuotient hfull X z) := by
  obtain ⟨x, rfl⟩ := (coinvariantRelations X).mkQ_surjective z
  rw [coinvariantFunctor_map_mkQ]
  rfl

include hfull D hD i₀ h₀ in
set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous coinvariants are exact at the full compact Lie algebra when
the compact coalgebra is a direct sum with a distinguished trivial summand. -/
theorem compactCoinvariant_preservesHomology : (coinvariantFunctor.{u} P).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ ?_
  intro S hS
  rw [ShortComplex.moduleCat_exact_iff]
  let _ := S.X₁.coaction
  let _ := S.X₂.coaction
  let _ := S.X₃.coaction
  let f : Hom ℂ C S.X₁.V S.X₂.V := ⟨linearMap S.f, (morphism_intertwines S.f).2.symm⟩
  let g : Hom ℂ C S.X₂.V S.X₃.V := ⟨linearMap S.g, (morphism_intertwines S.g).2.symm⟩
  have h : Function.Exact f.toLinearMap g.toLinearMap :=
    LinearMap.exact_iff.mpr ((shortComplex_exact_iff_range S).mp hS).symm
  have hfg := CompactHecke.coinvariantMap_exact D hD i₀ h₀ f g h
  let e₁ := compactCoinvariantQuotient hfull S.X₁
  let e₂ := compactCoinvariantQuotient hfull S.X₂
  intro z hz
  have hg := (compactCoinvariantQuotient_naturality hfull S.g z).symm
  change ((coinvariantFunctor P).map S.g).hom z = 0 at hz
  rw [hz, map_zero] at hg
  obtain ⟨w, hw⟩ := (hfg (e₂ z)).mp hg
  refine ⟨e₁.symm w, e₂.injective ?_⟩
  exact (compactCoinvariantQuotient_naturality hfull S.f (e₁.symm w)).trans
    ((congrArg (CompactHecke.coinvariantMap f) (e₁.apply_symm_apply w)).trans hw)

end ClassicalFPP.Representations

namespace ClassicalFPP.LeftDerived

private theorem projectionIsoObj_hom_eq
    {C D C' D' : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [Category C'] [Abelian C'] [Category D'] [Abelian D']
    [EnoughProjectives C] [EnoughProjectives C']
    {Γ : C ⥤ D} {Γ' : C' ⥤ D'} {A : D ⥤ D'} {B : C ⥤ C'}
    [Γ.Additive] [Γ'.Additive] [A.Additive] [B.Additive]
    [A.PreservesHomology] [B.PreservesHomology] [B.PreservesProjectiveObjects]
    (e : Γ ⋙ A ≅ B ⋙ Γ') {Y : C} (J : ProjectiveResolution Y) (n : ℕ) :
    (projectionIsoObj Γ A B e n J).hom =
      (homologyComparisonIso J.complex n (J.isoLeftDerivedObj Γ n) e).hom ≫
        ((B.mapProjectiveResolution J).isoLeftDerivedObj Γ' n).inv := by
  let a := A.mapIso (J.isoLeftDerivedObj Γ n)
  let b := ((((Γ.mapHomologicalComplex (.down ℕ)).obj J.complex).sc n).mapHomologyIso A).symm
  let c := HomologicalComplex.homologyMapIso
    ((Functor.mapHomologicalComplexCompIso e (.down ℕ)).app J.complex) n
  let d := ((B.mapProjectiveResolution J).isoLeftDerivedObj Γ' n).symm
  change a.hom ≫ b.hom ≫ c.hom ≫ d.hom = (a.hom ≫ b.hom ≫ c.hom) ≫ d.hom
  exact (congrArg (a.hom ≫ ·) (Category.assoc b.hom c.hom d.hom).symm).trans
    (Category.assoc a.hom (b.hom ≫ c.hom) d.hom).symm

end ClassicalFPP.LeftDerived

namespace ClassicalFPP.PairHecke

open Representations

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hfull : Function.Surjective P.inclusion)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  [EnoughProjectives (Representations.{u} Q)]

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "LInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "C₁" => coinvariantFunctor P
local notation "C₀" => coinvariantFunctor Q
local notation "σ" => ComplexShape.down ℕ
local notation "q" => bernsteinCoinvariantIso D hD hDfin S hS hSfin r hP hQ hB

/-- On derived Bernstein induction into a full compact pair, compact
coinvariants are computed by the coinvariants of the inducing resolution. -/
def bernsteinDerivedCoinvariantIso (hf : Function.Surjective P.inclusion)
    (i : ι) (hi : (D i).toSubmodule = ℂ ∙ (1 : C))
    (X : Representations.{u} Q) (J : ProjectiveResolution X) (n : ℕ) :
    (C₁).obj ((LInd n).obj X) ≅ (((C₀).mapHomologicalComplex (σ)).obj J.complex).homology n := by
  let _ : (coinvariantFunctor.{u} P).PreservesHomology :=
    compactCoinvariant_preservesHomology hf D hD i hi
  exact homologyComparisonIso J.complex n
    (bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X J n) (q)

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derived transfer of coinvariants is natural for coefficient morphisms
and lifts to projective resolutions. -/
theorem bernsteinDerivedCoinvariantIso_naturality
    (hf : Function.Surjective P.inclusion) (i : ι) (hi : (D i).toSubmodule = ℂ ∙ (1 : C))
    {X Y : Representations.{u} Q} (f : X ⟶ Y)
    (J : ProjectiveResolution X) (K : ProjectiveResolution Y)
    (φ : ProjectiveResolution.Hom J K f) (n : ℕ) :
    (C₁).map ((LInd n).map f) ≫
      (bernsteinDerivedCoinvariantIso D hD hDfin S hS hSfin r hP hQ hB hf i hi Y K n).hom =
    (bernsteinDerivedCoinvariantIso D hD hDfin S hS hSfin r hP hQ hB hf i hi X J n).hom ≫
      HomologicalComplex.homologyMap (((C₀).mapHomologicalComplex (σ)).map φ.hom) n := by
  let _ : (C₁).PreservesHomology := compactCoinvariant_preservesHomology hf D hD i hi
  let e := bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X J n
  let e' := bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ Y K n
  have hφ : φ.hom.f 0 ≫ K.π.f 0 = J.π.f 0 ≫ f :=
    φ.hom_f_zero_comp_π_f_zero.trans
      (congrArg (J.π.f 0 ≫ ·) (ChainComplex.single₀_map_f_zero f))
  exact homologyComparisonIso_map φ.hom n ((LInd n).map f) e e' (q)
    (ProjectiveResolution.isoLeftDerivedObj_hom_naturality f J K φ.hom hφ (Ind) n)

variable (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "T₀" => restrictCompact r T
local notation "U" => finiteDualModule hC T
local notation "U₀" => restrictCompact r (U)
local notation "A" => tensorRight (U) hC
local notation "B₀" => tensorRight (U₀) hB
local notation "F" => Functor.obj (linearCoyoneda ℂ _) (Opposite.op T)
local notation "p" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (U)
local notation "qT" => bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T
local notation "d" => restrictCompactFiniteDualIso r hC hB T
local notation "a" => compactCoinvariantHomIso hC hfull D hD i₀ h₀ T

local instance bernsteinDerivedCoinvariantRestrictedFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local instance bernsteinDerivedCoinvariantDualRestrictedFinite : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))

local instance bernsteinDerivedCoinvariantProjective : (B₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (U₀)

attribute [local instance] preservesHomology_comp

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- Computing a Bernstein multiplicity by coinvariants of the tensored
resolution agrees with the actual Bernstein tensor projection. -/
theorem bernsteinCompactHomIsoCoinvariantHomology_projection
    (X : Representations.{u} Q) (J : ProjectiveResolution X) (n : ℕ) :
    (bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
        hC hfull i₀ h₀ T X J n).hom ≫
      HomologicalComplex.homologyMap
        ((Functor.mapHomologicalComplexCompIso (qT) (σ)).app J.complex).hom n =
    (a).inv.app ((LInd n).obj X) ≫
      (C₁).map (bernsteinDerivedTensorIsoObj D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (U) J n).hom ≫
      (bernsteinDerivedCoinvariantIso D hD hDfin S hS hSfin r hP hQ hB hfull i₀ h₀
        ((B₀).obj X) ((B₀).mapProjectiveResolution J) n).hom ≫
      HomologicalComplex.homologyMap
        (((C₀).mapHomologicalComplex (σ)).map
          ((NatTrans.mapHomologicalComplex (tensorRightFactorNatTrans hB (d).hom)
            (σ)).app J.complex)) n := by
  let _ : Projective T := projective_of_full_compact hfull
    (CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC) T
  let _ : (F).PreservesHomology := projective_linearCoyoneda_preservesHomology T
  let _ : (coinvariantFunctor.{u} P).PreservesHomology :=
    compactCoinvariant_preservesHomology hfull D hD i₀ h₀
  let J₀ := (B₀).mapProjectiveResolution J
  let e := bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X J n
  let e₀ := bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ ((B₀).obj X) J₀ n
  let ρ := Functor.isoWhiskerLeft (Ind) (a).symm
  let η := (Functor.associator (Ind) (A) (C₁)).symm ≪≫
    Functor.isoWhiskerRight (p) (C₁) ≪≫ Functor.associator (B₀) (Ind) (C₁) ≪≫
    Functor.isoWhiskerLeft (B₀) (q)
  let δ := ((C₀).mapHomologicalComplex (σ)).map
    ((NatTrans.mapHomologicalComplex (tensorRightFactorNatTrans hB (d).hom) (σ)).app J.complex)
  have hη (V : Representations.{u} Q) :
      (a).inv.app ((Ind).obj V) ≫ η.hom.app V = ρ.hom.app V ≫ η.hom.app V := rfl
  have hn := homologyComparisonIso_naturality J.complex n e η ρ (a).inv η.hom hη
  have hc := homologyComparisonIso_comp J.complex n e e₀ (p) (q)
  have hp :
      (bernsteinDerivedTensorIsoObj D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB (U) J n).hom =
      (homologyComparisonIso J.complex n e (p)).hom ≫ e₀.inv :=
    LeftDerived.projectionIsoObj_hom_eq (p) J n
  have hδ : ((NatTrans.mapHomologicalComplex η.hom (σ)).app J.complex) ≫ δ =
      ((Functor.mapHomologicalComplexCompIso (qT) (σ)).app J.complex).hom := by
    apply HomologicalComplex.hom_ext
    intro j
    simp [η, δ]
    erw [Category.id_comp, Category.id_comp]
    exact (bernsteinTensorCoinvariantIso_projection D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T
      (J.complex.X j)).symm
  have hδH : HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex η.hom (σ)).app J.complex) n ≫
      HomologicalComplex.homologyMap δ n =
      HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso (qT) (σ)).app J.complex).hom n := by
    rw [← HomologicalComplex.homologyMap_comp, hδ]
  have h := congrArg (· ≫ HomologicalComplex.homologyMap δ n) (hn.symm.trans
    (congrArg ((a).inv.app ((LInd n).obj X) ≫ ·) (hc.symm.trans
      (congrArg (fun f ↦ (C₁).map f ≫ (homologyComparisonIso J₀.complex n e₀ (q)).hom) hp.symm))))
  simp only [Category.assoc, hδH] at h
  exact h

end ClassicalFPP.PairHecke
