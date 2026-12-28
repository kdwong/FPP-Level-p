import ClassicalFPP.LowestTypeShiftCompactCoroot
import ClassicalFPP.FiniteCompactRestrictionLift
import ClassicalFPP.RationalCompactRootSum
import ClassicalFPP.ReductiveHighestTensorShift
import ClassicalFPP.ReductiveFiniteHighestModule
import ClassicalFPP.RationalCompactHighestDescent
import ClassicalFPP.CompactDerivedCoroot
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.PrescribedAmbientMultiplicity

/-! Rational compact highest-weight existence for the bottom-layer shift. -/

noncomputable section

set_option quotPrecheck false

open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.RootData TauCeti
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => P.k
local notation "S" => derivedSeries ℂ g 1
local notation "b" => D.h.comap (S).incl
local notation "i" => PositiveCartan.derivedCartanIncl D.h
local notation "N" => positiveRootSubalgebra D.h D.positiveElement

local instance : HasCentralRadical ℂ g := P.compact_hasCentralRadical
local instance : (b).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries D.h
local instance : IsKilling ℂ S := Langlands.RealCoveringGroups.isKilling_derivedSeries

set_option maxHeartbeats 700000 in
private theorem rho_simpleCoroot (T : PositiveCartan S) (j : T.rootBase.support) :
    T.rho (IsKilling.coroot j.val.val) = 1 := by
  classical
  have h := simple_coroot_complex_halfSum T.rootSystem T.rootBase j.val j.property
  change ((1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter T.rootBase.IsPos,
    T.rootSystem.root α) (IsKilling.coroot j.val.val) = 1 at h
  rw [PositiveCartan.rho, show Finset.univ.filter (fun α : T.h.root ↦
    0 < (α.1 T.positiveElement).re) = Finset.univ.filter T.rootBase.IsPos from
      Finset.filter_congr (fun α _ ↦ (T.rootBase_isPos_iff α).symm)]
  exact h

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A determinant-shifted compact Levi highest weight that is dominant
for the ambient compact roots is the highest weight of an actual
rational compact type of the original ambient group. -/
theorem exists_compactType_of_dominant_determinantShift
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hdom : C.compactDominant (ξ + C.noncompactShift))
    (E₀ : FiniteCoalgebraDecomposition B) :
    ∃ δ : CompactType A₀, D.IsHighestWeight δ (ξ + C.noncompactShift) := by
  classical
  let μ := ξ + C.noncompactShift
  let hA := C.ambientPoints
  let K := P.compactLiePair hA
  obtain ⟨H, e, he, heH⟩ :=
    PositiveCartan.exists_derivedElement_rootComparison D.h D.positiveElement
  have hr (α : (b).root) : (α.1 H).re ≠ 0 := by
    obtain ⟨a, rfl⟩ := e.surjective α
    rw [heH]
    exact D.regular a
  let T : PositiveCartan S := ⟨b, H, hr⟩
  let TOpp := T.oppositeChamber
  have hμ (j : T.rootBase.support) : ∃ m : ℕ, μ (i (IsKilling.coroot j.val.val)) = (m : ℂ) := by
    obtain ⟨a, ha⟩ := e.surjective j.val
    have hpos : 0 < (a.1 D.positiveElement).re := by
      rw [← heH, ha]
      exact (T.rootBase_isPos_iff j.val).mp (T.rootBase.isPos_of_mem_support j.property)
    rw [← D.coroot_eq_derivedCoroot a j.val (ha ▸ he a)]
    exact C.determinantShift_dominant_integral_coroots τ ξ hτ hdom E₀ a hpos
  choose m hm using hμ
  obtain ⟨M, iM, mM, fM, rM, lM, irM, v, hv⟩ :=
    exists_finite_lieIrreducible_of_dominantWeight (b) H hr T.rootBase T.rootBase_isPos_iff
      (μ.comp i) m hm
  letI := iM
  letI := mM
  letI := fM
  letI := rM
  letI := lM
  letI := irM
  obtain ⟨ρ, _, hρZ, hM, hvμ⟩ :=
    PositiveCartan.exists_reductiveHighestExtension D.h D.positiveElement H e he heH μ v hv
  letI : LieRingModule g M := LieRingModule.compLieHom M ρ
  letI : LieModule ℂ g M := LieModule.compLieHom M ρ
  letI := hM
  obtain ⟨W, iW, mW, fW, cW, w, hw, hwμ⟩ :=
    C.exists_ambientRational_weight_of_determinantShift τ ξ hτ E₀
  letI := iW
  letI := mW
  letI := fW
  let E := P.compactRationalModule hA cW
  letI : FiniteDimensional ℂ E.V := inferInstanceAs (FiniteDimensional ℂ W)
  letI : LieRingModule g E.V := LieRingModule.compLieHom E.V E.action
  letI : LieModule ℂ g E.V := LieModule.compLieHom E.V E.action
  let wE : E.V := w
  have hwE : wE ≠ 0 := hw
  have hwμE (t : D.h) : ⁅(t : g), wE⁆ = μ t • wE := hwμ t
  let d := Module.finrank ℂ W
  let «λ» := d • compactPositiveRootSum D
  obtain ⟨δ₀, hδ₀⟩ := C.exists_compactType_nsmul_compactPositiveRootSum d
  let U := P.compactTypePairLift hA δ₀
  letI : Module.Finite ℂ U.V := Module.Finite.of_injective
    (ULift.moduleEquiv : U.V ≃ₗ[ℂ] (Fin δ₀.dim → ℂ)).toLinearMap ULift.down_injective
  letI : LieRingModule g U.V := LieRingModule.compLieHom U.V U.action
  letI : LieModule ℂ g U.V := LieModule.compLieHom U.V U.action
  letI : LieModule.IsIrreducible ℂ g U.V :=
    P.compactType_lieIrreducible_of_connected hA U C.ambientConnected
      (P.compactTypePairLift_irreducible hA δ₀)
  obtain ⟨x, hx, hxH, hxN⟩ := P.compactTypePairLift_highest hA D δ₀ «λ» hδ₀
  have «hxλ» : IsHighestWeightVector D.h N «λ» x :=
    ⟨hx, (LieModule.mem_weightSpace _ _).mpr hxH, fun X hX ↦ hxN ⟨X, hX⟩⟩
  have «hλ» : «λ».comp i = (2 * d : ℂ) • T.rho := by
    change (d • compactPositiveRootSum D).comp i = _
    rw [← Nat.cast_smul_eq_nsmul ℂ, LinearMap.smul_comp,
      compactPositiveRootSum_restrict_derivedCartan H hr e he heH, smul_smul, mul_comm]
  have hLambdaOpp : -(«λ».comp i) = (2 * d : ℂ) • TOpp.rho := by
    rw [«hλ», T.oppositeChamber_rho, smul_neg]
  have hp (j : T.rootBase.support) :
      «λ» (i (IsKilling.coroot j.val.val)) = ((2 * d : ℕ) : ℂ) := by
    change («λ».comp i) (IsKilling.coroot j.val.val) = _
    rw [«hλ», LinearMap.smul_apply, rho_simpleCoroot T j, smul_eq_mul, mul_one, Nat.cast_mul] <;>
      norm_num
  have hn (j : TOpp.rootBase.support) :
      -«λ» (i (IsKilling.coroot j.val.val)) = ((2 * d : ℕ) : ℂ) := by
    change (-(«λ».comp i)) (IsKilling.coroot j.val.val) = _
    rw [hLambdaOpp, LinearMap.smul_apply, rho_simpleCoroot TOpp j, smul_eq_mul, mul_one, Nat.cast_mul] <;>
      norm_num
  obtain ⟨a, ha⟩ := PositiveCartan.exists_reductiveHighestTensor_of_largeWeight
    D.h D.positiveElement H e he heH hr T.rootBase TOpp.rootBase T.rootBase_isPos_iff TOpp.rootBase_isPos_iff
    «λ» μ (fun _ ↦ 2 * d) (fun _ ↦ 2 * d) hp hn (fun _ ↦ by change d ≤ 2 * d + 1; omega)
    x «hxλ» wE hwE hwμE
  let Y := Representations.tensorProduct U E hA
  letI : Module.Finite ℂ Y.V := inferInstanceAs (Module.Finite ℂ (U.V ⊗[ℂ] E.V))
  have hY (Z : g) (y : U.V ⊗[ℂ] E.V) : Y.action Z y = ⁅Z, y⁆ := by
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, lie_zero]
    | add y z hy hz => rw [map_add, lie_add, hy, hz]
    | tmul y z =>
        rw [Representations.tensorProduct_action_tmul, TensorProduct.LieModule.lie_tmul_right]
        rfl
  obtain ⟨δ₁, hδ₁⟩ := P.exists_compactType_of_finite_rational_highestVector
    hA D Y (μ + «λ») a ha.1
    (fun Z ↦ (hY Z a).trans ((LieModule.mem_weightSpace _ _).mp ha.2.1 Z))
    (fun Z ↦ (hY Z a).trans (ha.2.2 Z Z.property))
  let U₁ := P.compactTypePairLift hA δ₁
  letI : Module.Finite ℂ U₁.V := Module.Finite.of_injective
    (ULift.moduleEquiv : U₁.V ≃ₗ[ℂ] (Fin δ₁.dim → ℂ)).toLinearMap ULift.down_injective
  letI : LieRingModule g U₁.V := LieRingModule.compLieHom U₁.V U₁.action
  letI : LieModule ℂ g U₁.V := LieModule.compLieHom U₁.V U₁.action
  letI : LieModule.IsIrreducible ℂ g U₁.V :=
    P.compactType_lieIrreducible_of_connected hA U₁ C.ambientConnected
      (P.compactTypePairLift_irreducible hA δ₁)
  obtain ⟨x₁, hx₁, hx₁H, hx₁N⟩ := P.compactTypePairLift_highest hA D δ₁ (μ + «λ») hδ₁
  have hx₁' : IsHighestWeightVector D.h N (μ + «λ») x₁ :=
    ⟨hx₁, (LieModule.mem_weightSpace _ _).mpr hx₁H, fun X hX ↦ hx₁N ⟨X, hX⟩⟩
  have hZ (z : center ℂ g) (a : M ⊗[ℂ] U.V) : ⁅(z : g), a⁆ =
      (μ + «λ») ⟨z.val, center_le_of_isCartanSubalgebra D.h z.property⟩ • a := by
    let z' : D.h := ⟨z.val, center_le_of_isCartanSubalgebra D.h z.property⟩
    have hcz : centralWeight ℂ g U.V z = «λ» z' := smul_left_injective ℂ hx
      ((lie_eq_centralWeight_smul ℂ g U.V z x).symm.trans (hxH z'))
    have hU (y : U.V) : ⁅(z : g), y⁆ = «λ» z' • y := by
      rw [lie_eq_centralWeight_smul, hcz]
    have hMZ (y : M) : ⁅(z : g), y⁆ = μ z' • y := by
      change ρ (z : g) y = _
      rw [hρZ, LinearMap.smul_apply, LinearMap.id_apply]
    induction a using TensorProduct.induction_on with
    | zero => rw [lie_zero, smul_zero]
    | add y t hy ht => rw [lie_add, smul_add, hy, ht]
    | tmul y t =>
        change ⁅(z : g), y ⊗ₜ[ℂ] t⁆ = (μ + «λ») z' • (y ⊗ₜ[ℂ] t)
        rw [TensorProduct.LieModule.lie_tmul_right, hMZ, hU,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, LinearMap.add_apply] <;>
          simp only [μ, LinearMap.add_apply]
  have hnonzero : (v ⊗ₜ[ℂ] x) ≠ 0 := by
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
    intro hz
    exact hvμ.1 (by simpa only [LinearMap.tensorComponent_tmul, hφ, one_smul, map_zero]
      using congrArg (LinearMap.tensorComponent φ) hz)
  have hvx : IsHighestWeightVector D.h N (μ + «λ») (v ⊗ₜ[ℂ] x) := by
    refine ⟨hnonzero, (LieModule.mem_weightSpace _ _).mpr fun Z ↦ ?_, fun Z hZ₀ ↦ ?_⟩
    · rw [TensorProduct.LieModule.lie_tmul_right, (LieModule.mem_weightSpace _ _).mp hvμ.2.1 Z,
        (LieModule.mem_weightSpace _ _).mp «hxλ».2.1 Z,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, LinearMap.add_apply] <;>
        simp only [μ, LinearMap.add_apply]
    · rw [TensorProduct.LieModule.lie_tmul_right, hvμ.2.2 Z hZ₀, «hxλ».2.2 Z hZ₀,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add]
  obtain ⟨f, hf⟩ := PositiveCartan.exists_reductive_lieHom_map_highestWeightVector
    D.h D.positiveElement H e he heH hr (μ + «λ») (v ⊗ₜ[ℂ] x) x₁ hvx hx₁' hZ
  refine P.exists_compactType_of_nonzero_lieTensorMap hA D U U₁ μ v hvμ
    f.toLinearMap (fun hz ↦ hx₁ (hf.symm.trans (LinearMap.congr_fun hz _))) ?_
  intro Z y t
  exact (congrArg f (TensorProduct.LieModule.lie_tmul_right Z y t)).symm.trans (f.map_lie Z _)

/-- Every occurring compact Levi type with a dominant determinant
shift contributes an actual compact type to normalized right induction,
with its full multiplicity there. -/
theorem exists_dominant_determinantShift_in_rightInduction
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (L : Representations.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h) (hparam : Q.HasLeviInfinitesimalCharacter L param)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hocc : τ.Occurs L.coaction) (hdom : C.compactDominant (ξ + C.noncompactShift)) :
    let I := Q.rightCohomologicalInduction Q.degree L
    ∃ δ : CompactType A₀, D.IsHighestWeight δ (ξ + C.noncompactShift) ∧
      δ.Occurs I.coaction ∧
      letI := τ.action
      letI := δ.action
      letI := L.coaction
      letI := I.coaction
      Nonempty (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) I.V ≃ₗ[ℂ]
        TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) L.V) := by
  intro I
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  obtain ⟨δ, hδ⟩ := C.exists_compactType_of_dominant_determinantShift τ ξ hτ hdom Eₗ
  letI := τ.action
  letI := δ.action
  letI := L.coaction
  letI := I.coaction
  obtain ⟨e⟩ := C.exists_ambientMultiplicityEquiv_leviMultiplicity
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq L param hparam δ τ ξ hδ hτ hocc
  obtain ⟨f, hf⟩ := hocc
  refine ⟨δ, hδ, ⟨e.symm f, ?_⟩, ⟨e⟩⟩
  intro hz
  have he : e.symm f = 0 := TauCeti.Comodule.Hom.ext fun x ↦ LinearMap.congr_fun hz x
  exact hf (congrArg TauCeti.Comodule.Hom.toLinearMap
    ((e.apply_symm_apply f).symm.trans ((congrArg e he).trans e.map_zero)))

/-- Every occurring compact Levi type in the prescribed Levi chamber
packet contributes its determinant-shifted compact type to right
cohomological induction with full multiplicity. -/
theorem exists_packet_determinantShift_in_rightInduction
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (L : Representations.{u} Q.leviPair)
    (param : Module.Dual ℂ Q.C.h) (hparam : Q.HasLeviInfinitesimalCharacter L param)
    (τ : LeviCompactType B) (ξ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction)
    (hξ : C.IsLeviLambdaA ξ («λ» - Q.rhoU.comp C.includeCompact))
    («hλ» : C.Dominant (fun _ ↦ True) «λ») (hq : C.ContainsLambdaAParabolic «λ») :
    let I := Q.rightCohomologicalInduction Q.degree L
    ∃ δ : CompactType A₀, D.IsHighestWeight δ (ξ + C.noncompactShift) ∧
      C.IsLambdaA (ξ + C.noncompactShift) «λ» ∧ δ.Occurs I.coaction ∧
      letI := τ.action
      letI := δ.action
      letI := L.coaction
      letI := I.coaction
      Nonempty (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) I.V ≃ₗ[ℂ]
        TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) L.V) := by
  have hdom := C.determinantShift_compactDominant_of_leviLambdaA Eₗ τ ξ «λ» hτ hξ «hλ» hq
  obtain ⟨δ, hδ, hδocc, e⟩ :=
    C.exists_dominant_determinantShift_in_rightInduction Eₐ Eₗ L param hparam τ ξ hτ hocc hdom
  exact ⟨δ, hδ,
    (C.isLambdaA_of_leviLambdaA_of_weightShift ξ (ξ + C.noncompactShift) «λ» hξ rfl «hλ» hq).1,
    hδocc, e⟩

end ClassicalFPP.BottomLayerCartan
