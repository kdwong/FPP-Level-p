import ClassicalFPP.SelectedCompactTypeHom
import ClassicalFPP.TopTransverseCochainNaturality
import ClassicalFPP.NilradicalCohomologyExactSequence
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.RationalCompactCompleteReducibility

noncomputable section

set_option quotPrecheck false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "K" => P.compactLiePair hC
set_option hygiene false in
local notation "M" => Representations.{u} P.pairCoordinates
local notation "N" => P.k.comap Q.u.incl
local notation "R" => Q.noncompactRadicalDegree
local notation "L" => ⋀[ℂ]^R (Q.u ⧸ (N).toSubmodule)
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResL" => restrictCompactFunctor Q.compactPairRestriction
local notation "F" => Q.nilradicalComplexAtLeviFunctor hB

/-- The extension of a vector against a top transverse volume. -/
abbrev topTransverseVector (X : Representations.{u} Q.ambientPair)
    (φ : Module.Dual ℂ L) (x : X.V) :
    ((Q.nilradicalComplexAtLevi hB X).term (0 + R)).V :=
  Q.topTransverseCochainExtension hB X 0
    ((AlternatingMap.constLinearEquivOfIsEmpty).toLinearMap (φ.smulRight x))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem topTransverseVector_map
    {X Y : Representations.{u} Q.ambientPair} (f : X ⟶ Y)
    (φ : Module.Dual ℂ L) (x : X.V) :
    linearMap (((F).map f).f (0 + R)) (C.topTransverseVector X φ x) =
      C.topTransverseVector Y φ (linearMap f x) := by
  apply (Q.nilradicalCochainEval hB Y (0 + R)).injective
  refine (Q.nilradicalTerm_map_eval hB f (0 + R) (C.topTransverseVector X φ x)).trans ?_
  change (linearMap f).compAlternatingMap (Q.extendTransverseCochain hB X 0 _) =
    Q.extendTransverseCochain hB Y 0 _
  rw [Q.extendTransverseCochain_postcompose]
  congr 1
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro ℓ
  change linearMap f (φ ℓ • x) = φ ℓ • linearMap f x
  exact map_smul _ _ _

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem topTransverseVector_ne_zero (X : Representations.{u} Q.ambientPair)
    (φ : Module.Dual ℂ L) (ℓ : L) (hφ : φ ℓ = 1) (x : X.V) (hx : x ≠ 0) :
    C.topTransverseVector X φ x ≠ 0 := by
  intro h
  let f : Cochain N (L →ₗ[ℂ] X.V) 0 :=
    (AlternatingMap.constLinearEquivOfIsEmpty).toLinearMap (φ.smulRight x)
  have hf : Q.topTransverseCochainExtension hB X 0 f = 0 := h
  have hr := Q.topTransverseCochainExtension_restrict hB X 0 f
  rw [hf, map_zero, map_zero] at hr
  have he := congrArg (fun f : Cochain N (L →ₗ[ℂ] X.V) 0 ↦ f 0 ℓ) hr
  change 0 = φ ℓ • x at he
  rw [hφ, one_smul] at he
  exact hx he.symm

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A chosen compact morphism into the resolving cycles gives a vector
closed in both directions after extension against the transverse volume. -/
theorem topTransverseVector_resolving_lift
    (X : CochainComplex M ℕ) (n : ℕ) (T : Representations.{u} K)
    (b : T ⟶ (ResK).obj (X.cycles n)) (v : T.V)
    (hv : ∀ x : N, T.action (Q.compactRadicalCompactIncl x) v = 0) (φ : Module.Dual ℂ L) :
    let Y := (ResL).obj (X.cycles n)
    let Y' := (ResL).obj (X.X n)
    let a := (ResL).map (X.iCycles n)
    let z := C.topTransverseVector Y' φ (linearMap a (linearMap b v))
    linearMap (((F).obj Y').d (0 + R) (0 + R + 1)) z = 0 ∧
      linearMap (((F).map ((ResL).map (X.d n (n + 1)))).f (0 + R)) z = 0 := by
  let Y := (ResL).obj (X.cycles n)
  let Y' := (ResL).obj (X.X n)
  let a := (ResL).map (X.iCycles n)
  let x : Y.V := linearMap b v
  have hx (u : N) : Y.action (Q.u.incl u) x = 0 := by
    have he := (morphism_intertwines b).1 (Q.compactRadicalCompactIncl u) v
    change linearMap b (T.action (Q.compactRadicalCompactIncl u) v) = Y.action (Q.u.incl u) x at he
    rw [hv u, map_zero] at he
    exact he.symm
  let y := C.topTransverseVector Y φ x
  let z := C.topTransverseVector Y' φ (linearMap a x)
  have hClosed : (Q.nilradicalComplexAtLevi hB Y).d (0 + R) y = 0 := by
    apply (Q.topNilradicalCycle_iff hB Y y
      (Q.topTransverseCochainExtension_mem hB Y 0 _)).mpr
    intro u ℓ
    rw [Q.topTransverseCochainExtension_restrict]
    change Y.action (Q.u.incl u) (φ ℓ • x) = 0
    rw [map_smul, hx, smul_zero]
  change linearMap (((F).obj Y').d (0 + R) (0 + R + 1)) z = 0 ∧
    linearMap (((F).map ((ResL).map (X.d n (n + 1)))).f (0 + R)) z = 0
  refine ⟨?_, ?_⟩
  · rw [show z = linearMap (((F).map a).f (0 + R)) y from (C.topTransverseVector_map a φ x).symm]
    have hd : linearMap (((F).obj Y).d (0 + R) (0 + R + 1)) y = 0 := by
      change linearMap ((Q.nilradicalComplexAtLevi hB Y).toCategorical.d (0 + R) (0 + R + 1)) y = 0
      rw [Representations.Cochain.toCategorical_d]
      exact hClosed
    have h := LinearMap.congr_fun
      (congrArg linearMap (((F).map a).comm (0 + R) (0 + R + 1))) y
    simp only [linearMap_comp, LinearMap.comp_apply] at h
    let f := linearMap (((F).map a).f (0 + R + 1))
    exact h.trans ((congrArg f hd).trans f.map_zero)
  · rw [C.topTransverseVector_map]
    have hi : linearMap ((ResL).map (X.d n (n + 1))) (linearMap a x) = 0 := by
      have h : a ≫ (ResL).map (X.d n (n + 1)) = 0 := by
        change (ResL).map (X.iCycles n) ≫ (ResL).map (X.d n (n + 1)) = 0
        rw [← Functor.map_comp, X.iCycles_d, Functor.map_zero]
      simpa only [linearMap_comp, LinearMap.comp_apply, linearMap_zero, LinearMap.zero_apply] using
        LinearMap.congr_fun (congrArg linearMap h) x
    rw [hi]
    let W := (ResL).obj (X.X (n + 1))
    let c : (L →ₗ[ℂ] W.V) →ₗ[ℂ] Cochain N (L →ₗ[ℂ] W.V) 0 :=
      (AlternatingMap.constLinearEquivOfIsEmpty).toLinearMap
    let e := (Q.topTransverseCochainExtension hB W 0).comp c
    change e (φ.smulRight (0 : W.V)) = 0
    have hφ₀ : φ.smulRight (0 : W.V) = 0 :=
      LinearMap.ext fun t ↦ smul_zero (φ t)
    exact (congrArg e hφ₀).trans e.map_zero

set_option maxHeartbeats 700000 in
/-- A prescribed compact vector in a cohomology quotient lifts to a
cochain closed in both the resolving and nilradical directions.
Its projection is the prescribed top transverse cocycle. -/
theorem exists_topTransverse_cycle_in_both_directions
    (X : CochainComplex M ℕ) (n : ℕ) (T : Representations.{u} K)
    [FiniteDimensional ℂ T.V] (g : T ⟶ (ResK).obj (X.homology n))
    (v : T.V) (hv : linearMap g v ≠ 0)
    (hNv : ∀ x : N, T.action (Q.compactRadicalCompactIncl x) v = 0)
    (φ : Module.Dual ℂ L) (ℓ : L) (hφ : φ ℓ = 1) :
    let Y := (ResL).obj (X.cycles n)
    let Y' := (ResL).obj (X.X n)
    let H := (ResL).obj (X.homology n)
    let a := (ResL).map (X.iCycles n)
    let p := (ResL).map (X.homologyπ n)
    ∃ z : (((F).obj Y').X (0 + R)).V,
      ∃ y : (((F).obj Y).X (0 + R)).V,
        z = linearMap (((F).map a).f (0 + R)) y ∧
        linearMap (((F).obj Y').d (0 + R) (0 + R + 1)) z = 0 ∧
        linearMap (((F).map ((ResL).map (X.d n (n + 1)))).f (0 + R)) z = 0 ∧
        linearMap (((F).map p).f (0 + R)) y =
          C.topTransverseVector H φ (linearMap g v) ∧
        C.topTransverseVector H φ (linearMap g v) ≠ 0 := by
  let Y := (ResL).obj (X.cycles n)
  let Y' := (ResL).obj (X.X n)
  let H := (ResL).obj (X.homology n)
  let i := X.iCycles n
  let p := X.homologyπ n
  let a := (ResL).map i
  let b := (ResL).map p
  letI := T.coaction
  letI := (X.cycles n).coaction
  letI := (X.homology n).coaction
  let p₀ := toComoduleHom (morphism_intertwines p)
  let g₀ := P.compactRestrictionHomEquiv hC T (X.homology n) g
  obtain ⟨k, hk⟩ := postcompose_surjective C.ambient_isLinearlyReductive p₀
    (surjective_of_epi p) g₀
  let kₚ := (P.compactRestrictionHomEquiv hC T (X.cycles n)).symm k
  let x : Y.V := k v
  let y := C.topTransverseVector Y φ x
  let z := C.topTransverseVector Y' φ (linearMap a x)
  obtain ⟨hz₁, hz₂⟩ := C.topTransverseVector_resolving_lift X n T kₚ v hNv φ
  refine ⟨z, y, (C.topTransverseVector_map a φ x).symm, hz₁, hz₂, ?_,
    C.topTransverseVector_ne_zero H φ ℓ hφ _ hv⟩
  rw [C.topTransverseVector_map]
  exact congrArg (C.topTransverseVector H φ) (DFunLike.congr_fun hk v)

end ClassicalFPP.BottomLayerCartan
