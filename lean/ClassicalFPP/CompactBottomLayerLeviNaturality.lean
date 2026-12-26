import ClassicalFPP.CompactBottomLayerLeviCorrespondence
import ClassicalFPP.CompactBottomLayerHomologyNaturality

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Z : GKModule.{u} Q.leviPair)
  (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local notation "N" => Q.compactOppositeNilradical
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "r" => Q.compactLiePairRestriction hC
local notation "TR" => restrictCompact r T
local instance : FiniteDimensional ℂ (TR).V := inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "TD" => finiteDualModule hB (TR)
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "Res" => restrictLieFunctor (J).incl (Q.compactOppositeParabolicPair_inclusion hC hB)
  (Q.compactOppositeParabolicPair_adjoint hC hB)
local notation "V" => Q.compactOppositeLeviCoefficient hC hB Z
local notation "Y" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local notation "cU" => Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "d" => Q.degree
local notation "L" => ⋀[ℂ]^d (N)
local notation:max "qmap" p:arg => (tensorRight ((Res).obj (TD)) hB).map p

private local instance coefficientSourceAddGroup : AddCommGroup (U) :=
  TensorProduct.addCommGroup

private local instance coefficientDualTensorAddGroup :
    AddCommGroup (U ⊗[ℂ] Module.Dual ℂ (TR).V) := TensorProduct.addCommGroup

private local instance compactChainAddGroup (n : ℕ) : AddCommGroup (Chains (N) (Y).V n) :=
  TensorProduct.addCommGroup

/-- The determinant tensor of an endomorphism of the normalized
compact inducing representation. -/
abbrev compactBottomLayerDeterminantEnd (p : V ⟶ V) :
    letI := cU
    Hom ℂ B U U := by
  letI : TauCeti.Comodule ℂ B (L) := exteriorPowerComodule (cN) d
  letI := (V).coaction
  exact Hom.tensorMap (Hom.id ℂ B (L)) (toComoduleHom (morphism_intertwines p))

variable [DecidableEq κ]
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun j ↦ (S j).toSubmodule))
  (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))

local notation "Aver" => Q.compactBottomLayerAveragedCoefficientHom hC hB Z T S hS j₀ hj₀
local notation:max "pU" p:arg => Q.compactBottomLayerDeterminantEnd hC hB Z p

set_option maxHeartbeats 1500000 in
/-- Postcomposition on the normalized coefficient commutes with the
normalized average used to evaluate compact top homology. -/
theorem compactBottomLayerAveragedCoefficientHom_postcompose (p : V ⟶ V)
    (q : Chains (N) (Y).V d) :
    letI := (TR).coaction
    letI := cU
    Aver (exteriorChainMap LinearMap.id (linearMap (qmap p)) d q) =
      (pU p).comp (Aver q) := by
  trace "compact averaged naturality: entered proof"
  letI := (TR).coaction
  letI := finiteDual (TR).coaction hB
  letI := cU
  letI := tensor ℂ B U (Module.Dual ℂ (TR).V)
  let P₀ := Hom.tensorMap (pU p) (Hom.id ℂ B (Module.Dual ℂ (TR).V))
  let r₀ := (TensorProduct.assoc ℂ (L) Z.V (TD).V).symm.toLinearMap
  let e := (dualTensorHom ℂ (TR).V U).comp
    (TensorProduct.comm ℂ U (Module.Dual ℂ (TR).V)).toLinearMap
  trace "compact averaged naturality: coefficient maps"
  have hq : r₀ (exteriorChainMap LinearMap.id (linearMap (qmap p)) d q) = P₀ (r₀ q) := by
    have hlin : r₀.comp (exteriorChainMap LinearMap.id (linearMap (qmap p)) d) =
        P₀.toLinearMap.comp r₀ := by
      apply TensorProduct.ext'
      intro l y
      let t₀ := TensorProduct.mk ℂ (L) (Y).V l
      have ht : (r₀.comp (exteriorChainMap LinearMap.id (linearMap (qmap p)) d)).comp t₀ =
          (P₀.toLinearMap.comp r₀).comp t₀ := by
        apply TensorProduct.ext'
        intro z t
        change r₀ (exteriorChainMap LinearMap.id (linearMap (qmap p)) d
          (l ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t))) = P₀ (r₀ (l ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t)))
        simp only [exteriorChainMap, TensorProduct.map_tmul,
          exteriorPower.map_id, LinearMap.id_apply]
        rfl
      exact LinearMap.congr_fun ht y
    exact LinearMap.congr_fun hlin q
  trace "compact averaged naturality: chain tensor identity"
  have he (v : U ⊗[ℂ] Module.Dual ℂ (TR).V) (w : (TR).V) :
      e (P₀ v) w = pU p (e v w) := by
    have hlin : e.comp P₀.toLinearMap = (LinearMap.compRight ℂ (pU p).toLinearMap).comp e := by
      apply TensorProduct.ext'
      intro u f
      apply LinearMap.ext
      intro x
      change (f x) • pU p u = pU p ((f x) • u)
      exact ((pU p).toLinearMap.map_smul (f x) u).symm
    exact LinearMap.congr_fun (LinearMap.congr_fun hlin v) w
  trace "compact averaged naturality: dual tensor identity"
  let avg : Module.End ℂ (U ⊗[ℂ] Module.Dual ℂ (TR).V) :=
    CompactHecke.averageAtTrivial («V» := U ⊗[ℂ] Module.Dual ℂ (TR).V) S hS j₀
  have hav (z : Chains (N) (Y).V d) : (Aver z).toLinearMap = e (avg (r₀ z)) :=
    rightDualCoinvariantHomEquiv_mkQ (W := (TR).V) («U» := U)
      (TR).coaction cU hB S hS j₀ hj₀ (r₀ z)
  trace "compact averaged naturality: explicit averaged evaluation"
  apply Hom.ext
  intro w
  calc
    Aver (exteriorChainMap LinearMap.id (linearMap (qmap p)) d q) w =
        e (avg (r₀ (exteriorChainMap LinearMap.id (linearMap (qmap p)) d q))) w :=
      LinearMap.congr_fun (hav _) w
    _ = e (avg (P₀ (r₀ q))) w :=
      congrArg (fun v : U ⊗[ℂ] Module.Dual ℂ (TR).V ↦ e (avg v) w) hq
    _ = e (P₀ (avg (r₀ q))) w :=
      congrArg (fun v : U ⊗[ℂ] Module.Dual ℂ (TR).V ↦ e v w)
        (CompactHecke.map_averageAtTrivial S hS j₀ P₀ (r₀ q)).symm
    _ = pU p (e (avg (r₀ q)) w) := he _ w
    _ = pU p (Aver q w) := congrArg (pU p) (LinearMap.congr_fun (hav q) w).symm

variable [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "eM" => PairHecke.enoughProjectives S hS hSfin
  (Q.compactLieAtLeviGroup_preservesBracket hC)
local notation "eO" => PairHecke.enoughProjectives S hS hSfin
  (Q.compactOppositeParabolicPair_preservesBracket hC hB)
local notation "DB" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin r
  (P.compactLiePair_preservesBracket hC) (Q.compactLieAtLeviGroup_preservesBracket hC)
local notation "W" => (Q.oppositeInducedCompactSubmodule hC Z).asGKModule
local notation "K" => Q.compactOppositeNilradicalChainComplex hC hB Y
local notation "bU" => Q.compactBottomLayer_compactHomIsoNilradicalHomology hC hB
  D hD hDfin S hS hSfin i₀ h₀ T l hl h₁ Z d
local notation "Phi" => Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z
  S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ l hl h₁
local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)
local notation "ρT" => (GKModule.action (OT)).toLinearMap.comp (LieSubalgebra.incl (N)).toLinearMap
local notation "pT" => (actionCoinvariantRelations (ρT)).mkQ

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
/-- The canonical compact Levi multiplicity isomorphism sends the
action induced by a coefficient endomorphism to postcomposition on
the determinant-twisted Levi target. -/
theorem compactBottomLayer_compactHomIsoLeviHom_postcompose
    (p : V ⟶ V) :
    letI := eM; letI := eO
    letI := cQT; letI := cU
    ∀ f : T ⟶ ((DB d).obj W),
      (Phi).hom (f ≫ (DB d).map (Q.compactBottomLayerSourceEnd hC hB Z p)) =
      (pU p).comp ((Phi).hom f) := by
  trace "compact Levi naturality: entered proof"
  letI := eM
  letI := eO
  letI := (TR).coaction
  letI := cQT
  letI := cU
  letI := rationalChainComodule (cN) (Y).coaction d
  intro f
  let u := (DB d).map (Q.compactBottomLayerSourceEnd hC hB Z p)
  let F := Q.compactOppositeNilradicalCoefficientChainMap hC hB (qmap p)
  trace "compact Levi naturality: coefficient complex maps"
  have hπ : Function.Surjective ((K).homologyπ d) :=
    (ModuleCat.epi_iff_surjective ((K).homologyπ d)).mp inferInstance
  trace "compact Levi naturality: homology projection surjective"
  let v₀ : (K).homology d := (bU).hom f
  trace "compact Levi naturality: explicit homology value"
  let ω : (K).cycles d := Classical.choose (hπ v₀)
  have hω : (K).homologyπ d ω = (bU).hom f := Classical.choose_spec (hπ v₀)
  trace "compact Levi naturality: homology representative"
  let rel := CompactHecke.coinvariantRelations B (Chains (N) (Y).V d)
  let q : Chains (N) (Y).V d := Classical.choose (rel.mkQ_surjective ((K).iCycles d ω))
  trace "compact Levi naturality: chain lift chosen"
  have hq : rel.mkQ q = (K).iCycles d ω :=
    Classical.choose_spec (rel.mkQ_surjective ((K).iCycles d ω))
  let ω' := HomologicalComplex.cyclesMap F d ω
  let q' := exteriorChainMap LinearMap.id (linearMap (qmap p)) d q
  trace "compact Levi naturality: chosen homology representatives"
  have h₁' : (bU).hom (f ≫ u) = (K).homologyπ d ω' := by
    have hn := Q.compactBottomLayer_compactHomIsoNilradicalHomology_naturality
      hC hB Z D hD hDfin S hS hSfin i₀ h₀ T l hl h₁ p d
    calc
      _ = (HomologicalComplex.homologyMap F d) ((bU).hom f) :=
        congrArg (fun e ↦ e f) hn
      _ = (K).homologyπ d ω' := by
        rw [← hω]
        exact congrArg (fun e ↦ e ω) (HomologicalComplex.homologyπ_naturality F d)
  trace "compact Levi naturality: homology naturality"
  have hq' : (K).iCycles d ω' = compactAbsoluteChainProjection (cN) (Y).coaction d q' := by
    have he := congrArg (fun e ↦ e ω) (HomologicalComplex.cyclesMap_i F d)
    change (K).iCycles d ω' = F.f d ((K).iCycles d ω) at he
    rw [← hq, Q.compactOppositeNilradicalCoefficientChainMap_projection] at he
    exact he
  trace "compact Levi naturality: chain representatives"
  have hA := Q.compactBottomLayer_compactHomIsoLeviHom_coefficient hC hB Z T
    S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ l hl h₁ f ω hω.symm q hq.symm
  have hB' := Q.compactBottomLayer_compactHomIsoLeviHom_coefficient hC hB Z T
    S hS j₀ hj₀ D hD hDfin hSfin i₀ h₀ l hl h₁ (f ≫ u) ω' h₁' q' hq'
  trace "compact Levi naturality: coefficient identities"
  apply Hom.toLinearMap_injective
  apply Submodule.quot_hom_ext (p := actionCoinvariantRelations (ρT))
  intro x
  have he := Q.compactBottomLayerAveragedCoefficientHom_postcompose
    hC hB Z T S hS j₀ hj₀ p q
  trace "compact Levi naturality: final comparison"
  calc
    (Phi).hom (f ≫ u) (pT x) = Aver q' x := (LinearMap.congr_fun hB' x).symm
    _ = pU p (Aver q x) := congrArg (fun k ↦ k x) he
    _ = pU p ((Phi).hom f (pT x)) := congrArg (pU p) (LinearMap.congr_fun hA x)

end ClassicalFPP.ProperThetaStableParabolic
