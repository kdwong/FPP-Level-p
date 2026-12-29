import SharedGK.Modules.Basic
import SharedGK.Subquotients.FiniteSources
import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.CompactFiniteHighestWeightCut
import ClassicalFPP.CompactNilradicalFiniteWeightSupport
import ClassicalFPP.FiniteCompactNilradicalCohomologyLift
import ClassicalFPP.FiniteCompactCoefficientInduction
import ClassicalFPP.FinitePairCentralCharacter
import ClassicalFPP.CompactLeviLieCartan
import ClassicalFPP.CompactLeviHighestWeightExistence
import ClassicalFPP.CompactTypeFromSimple
import ClassicalFPP.RationalComoduleHomFinite
import ClassicalFPP.RationalSemisimple
import ClassicalFPP.CompactFiniteMultiplicityCuts

noncomputable section

set_option quotPrecheck false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct MonoidAlgebra

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => P.compactLiePair C.ambientPoints
local notation "Res" => restrictCompactFunctor (Q.compactLiePairRestriction C.ambientPoints)
local notation "J" => Q.compactNilradicalComplexAtLevi C.ambientPoints C.leviPoints
local notation "M" => Q.compactNilradicalCohomologyMap C.ambientPoints C.leviPoints
local notation "H" => Q.compactLeviTangentLieEquiv C.ambientPoints

private theorem exists_compact_decomposition (hred : IsLinearlyReductive.{u} A)
    {Y : Representations.{u} (K)} (S : Y.StableSubmodule) :
    let i := ofMap S.inclusion S.inclusion_intertwines
    let q := ofMap S.projection S.projection_intertwines
    ∃ (r : Y ⟶ S.asGK) (s : S.quotientGK ⟶ Y),
      ∀ y, linearMap i (linearMap r y) + linearMap s (linearMap q y) = y := by
  letI := Y.coaction
  letI := S.asGK.coaction
  let I := toComoduleHom S.inclusion_intertwines
  let G := WithConv (A →ₐ[ℂ] ℂ)
  let ρ := pointRepresentation S.asGK.coaction
  let σ := pointRepresentation Y.coaction
  let a := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ
    (pointHomEquiv C.ambientPoints S.asGK.coaction Y.coaction I)
  letI : IsSemisimpleModule ℂ[G] σ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp
      (pointRepresentation_semisimple C.ambientPoints hred Y.coaction)
  obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property a
    (show Function.Injective a from Subtype.val_injective)
    (LinearMap.id (R := ℂ[G]) («M» := ρ.asModule))
  let p' := (pointHomEquiv C.ambientPoints Y.coaction S.asGK.coaction).symm
    ((Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm p)
  let r := ofMap p'.toLinearMap
    (intertwines_of_full_compact (P.compactLiePair_full C.ambientPoints) _ p'.map_coact)
  let i := ofMap S.inclusion S.inclusion_intertwines
  let F : Y ⟶ Y := 𝟙 Y - r ≫ i
  have hF (y : Y.V) : linearMap F y = y - S.inclusion (linearMap r y) := rfl
  have hk : S.carrier.toSubmodule ≤ LinearMap.ker (linearMap F) := by
    intro y hy
    let z : S.asGK.V := ⟨y, hy⟩
    have hz : linearMap r (S.inclusion z) = z := LinearMap.congr_fun hp z
    change linearMap F (S.inclusion z) = 0
    rw [hF, hz, sub_self]
  let L := S.carrier.toSubmodule.liftQ (linearMap F) hk
  have hL : L.comp S.projection = linearMap F := rfl
  let s := ofMap L (intertwines_of_comp_surjective S.projection_intertwines
    S.carrier.toSubmodule.mkQ_surjective (hL ▸ morphism_intertwines F))
  exact ⟨r, s, fun y ↦ by
    change S.inclusion (linearMap r y) + linearMap F y = y
    rw [hF, add_comm, sub_add_cancel]⟩

variable (τ : LeviCompactType B) {ν : C.Weight}

local notation "Vτ" => Fin τ.dim → ℂ
set_option hygiene false in
local notation "Fτ" => fun (T : Representations.{u} (K)) n ↦ ((J) ((Res).obj T)).cohomology n
local notation "isSelectedWeight" => C.compactNilradicalCoefficientWeights ν
set_option quotPrecheck false in
set_option hygiene false in
local notation "Van" => fun (T : Representations.{u} (K)) n ↦
  letI := τ.action
  letI := (Fτ T n).coaction
  ∀ f : Hom ℂ B Vτ (Fτ T n).V, f = 0

private theorem simple_compact_coefficient_weight_of_cohomology_map
    (hτ : C.IsLeviHighestWeight τ ν)
    (T : Representations.{u} (K)) [FiniteDimensional ℂ T.V] (hT : Nontrivial T.V)
    (hs : letI := T.coaction; ∀ S : TauCeti.Subcomodule ℂ A T.V, S = ⊥ ∨ S = ⊤)
    (n : ℕ) (hn : ¬ Van T n) :
    ∃ σ : CompactType A₀, ∃ μ ∈ isSelectedWeight, D.IsHighestWeight σ μ ∧
      ∃ e : (Fin σ.dim → ℂ) ≃ₗ[ℂ] T.V,
        (e.toLinearMap.rTensor A).comp σ.action.coact = T.coaction.coact.comp e.toLinearMap := by
  let Y := (Res).obj T
  let R := Fτ T n
  letI := τ.action
  letI := T.coaction
  letI := R.coaction
  obtain ⟨f, hf⟩ := not_forall.mp hn
  have hf' : f.toLinearMap ≠ 0 := fun h ↦ hf (Hom.ext fun v ↦ LinearMap.congr_fun h v)
  obtain ⟨t, ht, htc, htp⟩ := hτ
  have hft : f t ≠ 0 := fun h ↦ ht
    (simple_hom_injective τ.action R.coaction τ.simple.2 f hf' (h.trans f.map_zero.symm))
  obtain ⟨σ, e, he⟩ := exists_compactType_equiv_of_simple T.coaction ⟨hT, hs⟩
  letI := σ.action
  let fσ : Hom ℂ A (Fin σ.dim → ℂ) T.V := ⟨e.toLinearMap, he⟩
  let Tσ := P.compactTypePairLift C.ambientPoints σ
  let d : Tσ.V ≃ₗ[ℂ] (Fin σ.dim → ℂ) := ULift.moduleEquiv
  letI : TauCeti.Comodule ℂ A Tσ.V := Tσ.coaction
  have hσ : Tσ.coaction = transport σ.action d :=
    P.compactRationalModule_coaction C.ambientPoints (transport σ.action d)
  let fσ' : Hom ℂ A Tσ.V T.V := by
    letI : TauCeti.Comodule ℂ A Tσ.V := transport σ.action d
    exact homAlongCoaction hσ.symm (rfl : T.coaction = T.coaction)
      (fσ.comp (transportHom σ.action d))
  let j : Tσ ⟶ T := ofMap fσ'.toLinearMap (intertwines_of_full_compact
    (P.compactLiePair_full C.ambientPoints) fσ'.toLinearMap fσ'.map_coact)
  obtain ⟨μ, hμ⟩ := D.exists_highestWeight σ
  obtain ⟨v, hv, hvc, hvp⟩ := P.compactTypePairLift_highest C.ambientPoints D σ μ hμ
  letI : FiniteDimensional ℂ Y.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  have hI := P.compactType_lieIrreducible_of_connected C.ambientPoints T C.ambientConnected
    (show T.IsIrreducible from ⟨hT, fun S _ ↦ hs S⟩)
  obtain ⟨χ, hχ⟩ := T.exists_centralCharacter_of_lieIrreducible hI
  refine ⟨σ, μ, ?_, hμ, e, he⟩
  refine ⟨Y, χ, n, hχ, ⟨e (d v), ?_, ?_, ?_⟩, f t, hft, ?_, ?_⟩
  · exact fun h ↦ hv ((d.trans e).injective (h.trans (d.trans e).map_zero.symm))
  · intro x
    exact ((morphism_intertwines j).1 (x : P.k) v).symm.trans
      ((congrArg (d.trans e) (hvc x)).trans ((d.trans e).map_smul _ _))
  · intro x
    exact ((morphism_intertwines j).1 (x : P.k) v).symm.trans
      ((congrArg (d.trans e) (hvp x)).trans (d.trans e).map_zero)
  · intro x
    have hi : (Q.compactLeviTangentPair C.ambientPoints C.leviPoints).inclusion (C.tangent x) =
        (H).symm (C.compactCartanIntoLevi x) := by
      apply (H).injective
      exact (C.compactLeviLieEquiv_tangent x).trans ((H).apply_symm_apply _).symm
    rw [← hi, show R.action
      ((Q.compactLeviTangentPair C.ambientPoints C.leviPoints).inclusion (C.tangent x)) (f t) =
        lieAction R.V (C.tangent x) (f t) from LinearMap.congr_fun (R.differential _) _]
    exact (differential_natural (C.tangent x) f t).trans
      ((congrArg f (htc x)).trans (f.map_smul _ _))
  · intro x hx
    let a := C.compactLeviLieEquiv.symm x
    have hi : (Q.compactLeviTangentPair C.ambientPoints C.leviPoints).inclusion a =
        (H).symm x := by
      apply (H).injective
      exact (C.compactLeviLieEquiv.apply_symm_apply x).trans ((H).apply_symm_apply _).symm
    have hinc : Q.ambientPair.inclusion a = P.k.incl (x : P.k) :=
      (C.compactLeviLieEquiv_ambient a).symm.trans
        (congrArg (fun y : Q.l.comap P.k.incl ↦ P.k.incl (y : P.k))
          (C.compactLeviLieEquiv.apply_symm_apply x))
    have hp := htp a (hinc.symm ▸ ⟨(x : P.k), hx, rfl⟩)
    rw [← hi, show R.action
      ((Q.compactLeviTangentPair C.ambientPoints C.leviPoints).inclusion a) (f t) =
        lieAction R.V a (f t) from LinearMap.congr_fun (R.differential _) _]
    exact (differential_natural a f t).trans ((congrArg f hp).trans f.map_zero)

set_option maxHeartbeats 1300000 in
private theorem no_compactNilradicalHom_of_absent_highestWeights
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (hτ : C.IsLeviHighestWeight τ ν) (X : Representations.{u} (K)) (n : ℕ)
    (habs : ∀ (σ : CompactType A₀) μ, μ ∈ isSelectedWeight →
      D.IsHighestWeight σ μ → ¬ σ.Occurs X.coaction) :
    Van X n := by
  have hfinite (T : Representations.{u} (K)) [FiniteDimensional ℂ T.V]
      (j : T ⟶ X) (hj : Function.Injective (linearMap j)) : Van T n := by
    apply finite_compact_coefficient_induction
      (P.compactLiePair_full C.ambientPoints) hredA X (fun T ↦ Van T n) ?_ ?_ ?_ T j hj
    · intro T hT
      letI := hT
      let Y := (Res).obj T
      let Z := ((J) Y).cycles n
      let B₀ := ((J) Y).boundariesInCycles n
      haveI : Subsingleton (((J) Y).term n).V :=
        inferInstanceAs (Subsingleton (T.V ⊗[ℂ] _))
      letI := τ.action
      letI := (Fτ T n).coaction
      letI := Z.asGK.coaction
      change ∀ f : Hom ℂ B Vτ (Fτ T n).V, f = 0
      intro f
      apply Hom.ext
      intro u
      obtain ⟨v, hv⟩ := B₀.carrier.toSubmodule.mkQ_surjective (f u)
      exact hv.symm.trans (by
        rw [show v = 0 from Subtype.ext (Subsingleton.elim _ _), map_zero]
        rfl)
    · intro T _ hT hs j hj
      by_contra hn
      obtain ⟨σ, μ, hμ, hσ, e, he⟩ :=
        C.simple_compact_coefficient_weight_of_cohomology_map τ hτ T hT hs n hn
      letI := σ.action
      letI := T.coaction
      letI := X.coaction
      let i : Hom ℂ A (Fin σ.dim → ℂ) T.V := ⟨e.toLinearMap, he⟩
      let j' := (toComoduleHom (morphism_intertwines j)).comp i
      have hj' : Function.Injective j' := hj.comp e.injective
      letI := σ.simple.1
      obtain ⟨v, hv⟩ := exists_ne (0 : Fin σ.dim → ℂ)
      exact habs σ μ hμ hσ ⟨j', fun he₀ ↦ hv (hj' (by
        change j'.toLinearMap v = j'.toLinearMap 0
        rw [he₀]
        rfl))⟩
    · intro T S hL hR
      let i := ofMap S.inclusion S.inclusion_intertwines
      let q := ofMap S.projection S.projection_intertwines
      obtain ⟨r, s, he⟩ := C.exists_compact_decomposition hredA S
      letI := τ.action
      letI := (Fτ T n).coaction
      letI := (Fτ S.asGK n).coaction
      letI := (Fτ S.quotientGK n).coaction
      intro f
      have hl := hL ((toComoduleHom (morphism_intertwines (M ((Res).map r) n))).comp f)
      have hr := hR ((toComoduleHom (morphism_intertwines (M ((Res).map q) n))).comp f)
      apply Hom.ext
      intro u
      have e := Q.compactNilradicalCohomology_decomposition C.ambientPoints C.leviPoints
        ((Res).map i) ((Res).map r) ((Res).map q) ((Res).map s) he n (f u)
      have h₁ : linearMap (M ((Res).map r) n) (f u) = 0 := DFunLike.congr_fun hl u
      have h₂ : linearMap (M ((Res).map q) n) (f u) = 0 := DFunLike.congr_fun hr u
      rw [h₁, h₂, map_zero, map_zero, zero_add] at e
      exact e.symm
  letI := τ.action
  letI := (Fτ X n).coaction
  intro f
  let U := ULift.{u} Vτ
  let d : U ≃ₗ[ℂ] Vτ := ULift.moduleEquiv
  letI : TauCeti.Comodule ℂ B U := transport τ.action d
  let p : Hom ℂ B U Vτ := transportHom τ.action d
  let t : Hom ℂ B Vτ U := ⟨d.symm.toLinearMap, LinearMap.ext fun v ↦ by
    change (d.rTensor B).symm (τ.action.coact v) =
      (d.rTensor B).symm (τ.action.coact (d (d.symm v)))
    rw [d.apply_symm_apply]⟩
  obtain ⟨S, hS, g, hg⟩ := Q.exists_finite_compactNilradicalCohomology_lift
    C.ambientPoints C.leviPoints X hredB n (f.comp p)
  letI := hS
  letI := (Fτ S.asGK n).coaction
  let i := ofMap S.inclusion S.inclusion_intertwines
  have hz := hfinite S.asGK i Subtype.val_injective (g.comp t)
  have hfactor := congrArg (fun k : Hom ℂ B U (Fτ X n).V ↦ k.comp t) hg
  apply Hom.ext
  intro v
  have hv := DFunLike.congr_fun hfactor v
  change ((toComoduleHom (morphism_intertwines (M ((Res).map i) n))).comp
    (g.comp t)) v = f v at hv
  rw [hz, Hom.comp_zero, Hom.zero_apply] at hv
  exact hv.symm

/-- Each prescribed compact Levi type has finite multiplicity in the compact
nilradical cohomology of an admissible original compact coefficient. -/
theorem finite_compactNilradicalHom
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (hτ : C.IsLeviHighestWeight τ ν) (X : Representations.{u} (K))
    (hadm : HasFiniteMultiplicities X.coaction) (n : ℕ) :
    letI := τ.action
    letI := (Fτ X n).coaction
    Module.Finite ℂ (Hom ℂ B Vτ (Fτ X n).V) := by
  letI := X.coaction
  obtain ⟨S₀, hS, hcut⟩ := C.exists_finite_compactSubcomodule_of_finite_highestWeights
    X.coaction hadm hredA isSelectedWeight (C.finite_compactNilradicalCoefficient_highestWeights ν)
  let S := stableSubmoduleOfFullCompact (P.compactLiePair_full C.ambientPoints) S₀
  let i := ofMap S.inclusion S.inclusion_intertwines
  let q := ofMap S.projection S.projection_intertwines
  obtain ⟨r, s, he⟩ := C.exists_compact_decomposition hredA S
  letI := τ.action
  letI := (Fτ X n).coaction
  letI := (Fτ S.asGK n).coaction
  letI := (Fτ S.quotientGK n).coaction
  have hz : Van S.quotientGK n :=
    C.no_compactNilradicalHom_of_absent_highestWeights τ hredA hredB hτ _ n
      (fun σ μ hμ hσ ↦ by
        rw [S.coaction_quotientGK]
        exact (hcut σ μ hμ hσ).2)
  letI : Module.Finite ℂ ((Res).obj S.asGK).V := hS
  letI : Module.Finite ℂ (Fτ S.asGK n).V :=
    Q.finite_compactNilradicalCohomology_of_finite_coefficient
      C.ambientPoints C.leviPoints _ n
  letI : Module.Finite ℂ (Hom ℂ B Vτ (Fτ S.asGK n).V) :=
    hom_finite τ.action (Fτ S.asGK n).coaction
  let I := postcompose (U := Vτ) (toComoduleHom (morphism_intertwines (M ((Res).map i) n)))
  apply Module.Finite.of_surjective I
  intro f
  let g := (toComoduleHom (morphism_intertwines (M ((Res).map r) n))).comp f
  have hzero := hz ((toComoduleHom (morphism_intertwines (M ((Res).map q) n))).comp f)
  refine ⟨g, Hom.ext fun u ↦ ?_⟩
  have hh : linearMap (M ((Res).map q) n) (f u) = 0 := DFunLike.congr_fun hzero u
  have e := Q.compactNilradicalCohomology_decomposition C.ambientPoints C.leviPoints
    ((Res).map i) ((Res).map r) ((Res).map q) ((Res).map s) he n (f u)
  rwa [hh, map_zero, add_zero] at e

/-- Finite multiplicity also holds with any finite-dimensional compact
Levi source and any finite-dimensional tensor coefficient. -/
theorem finite_compactNilradicalTensorHom
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (hl₁ : l 1 = 1)
    (X : Representations.{u} (K)) (hadm : HasFiniteMultiplicities X.coaction) (n : ℕ)
    {T W : Type u} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (c : TauCeti.Comodule ℂ B T) (d : TauCeti.Comodule ℂ B W) :
    let R := Fτ X n
    letI := R.coaction
    letI := c
    letI := d
    letI := TauCeti.Comodule.tensor ℂ B W R.V
    Module.Finite ℂ (Hom ℂ B T (W ⊗[ℂ] R.V)) := by
  let R := Fτ X n
  apply finite_hom_tensor_of_finiteMultiplicity R.coaction d c C.leviPoints
  intro U _ _ _ e
  apply finite_hom_finite_source R.coaction ?_ U e
  intro m a ha
  let σ : LeviCompactType B := ⟨m, a, ha⟩
  obtain ⟨ξ, hξ⟩ := C.exists_leviHighestWeight σ
  exact C.finite_compactNilradicalHom σ hredA hredB hξ X hadm n

end ClassicalFPP.BottomLayerCartan
