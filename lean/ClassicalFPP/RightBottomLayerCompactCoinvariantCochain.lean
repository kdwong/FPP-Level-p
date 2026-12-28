import ClassicalFPP.CompactTypeHighestCoinvariants
import ClassicalFPP.RightInductionAmbientLeviProjection
import ClassicalFPP.CompactCrossOperatorRootPowers
import ClassicalFPP.RightBottomLayerProjectedCrossAction

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["relativeCochain_tensorEvaluation_factors_through_compactCoinvariants"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory Module Module.End TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "K" => P.compactLiePair hC
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "L" => Q.compactLeviTangentPair hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "W" => relativeExteriorGKModule (H) (M) (L)
  (Q.compactLieAtLeviGroup_preservesBracket hC) (hi) hB (hinc) (hder)
local notation "t" => C.tangent C.compactGrading
local notation "N" => Q.oppositeRadical.comap P.k.incl
set_option hygiene false in
local notation:max "X" Z:arg => Q.normalizedCoinduced.{u, u, u} Z

variable (T : Representations.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V]

local notation "Tₗ" => (restrictLieFunctor (H).incl (hinc) (hi)).obj
  (restrictCompact (Q.compactLiePairRestriction hC) T)
local notation:max "F" n:arg => tensorProduct ((W) n) (Tₗ) hB
local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "RT" => actionCoinvariantRelations
  ((OT).action.toLinearMap.comp (Q.compactOppositeNilradical).incl.toLinearMap)

/-- A function descends linearly through a subspace if it is the composite of
the canonical quotient map with a linear map on the quotient. -/
abbrev DescendsLinearly {U V : Type u} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (R : Submodule ℂ U) (f : U → V) : Prop :=
  ∃ g : (U ⧸ R) →ₗ[ℂ] V, ∀ y, g (R.mkQ y) = f y

/-- An equivariant map to a space with all real gradings at least the given
bound annihilates tensors of eigenvectors below the bound. -/
theorem tensor_evaluation_eq_zero_of_grading_lt
    {V₁ V₂ V₃ : Type u} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup V₃] [Module ℂ V₃] [TauCeti.Comodule ℂ B V₁] [TauCeti.Comodule ℂ B V₂]
    [TauCeti.Comodule ℂ B V₃] (d : AlgebraicGroupLieAlgebra ℂ B) (s a b : ℂ)
    (hlow : ∀ z : ℂ, z.re < s.re →
      Module.End.eigenspace (coactComponent (tangentFunctional B d) : Module.End ℂ V₃) z = ⊥)
    (w : V₁) (y : V₂) (hw : coactComponent (tangentFunctional B d) w = a • w)
    (hy : coactComponent (tangentFunctional B d) y = b • y) (hlt : (a + b).re < s.re) :
    letI := tensor ℂ B V₁ V₂
    ∀ f : Hom ℂ B (V₁ ⊗[ℂ] V₂) V₃, f (w ⊗ₜ[ℂ] y) = 0 := by
  let _ := tensor ℂ B V₁ V₂
  intro f
  let E : Module.End ℂ V₃ := coactComponent (tangentFunctional B d)
  have hm : E.eigenspace (a + b) = ⊥ := hlow _ hlt
  have hz : f (w ⊗ₜ[ℂ] y) ∈ E.eigenspace (a + b) := by
    apply Module.End.mem_eigenspace_iff.mpr
    refine (differential_natural d f (w ⊗ₜ[ℂ] y)).trans ?_
    rw [differential_tensor d, hw, hy, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      ← add_smul, map_smul]
  rw [hm] at hz
  exact (Submodule.mem_bot ℂ).mp hz

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- Under the bottom-layer grading bound, the compact factor of a
relative cochain descends to the opposite compact nilradical quotient. -/
theorem relativeCochain_tensorEvaluation_factors_through_compactCoinvariants
    (Z : Representations.{u} Q.leviPair)
    (s : ℂ) (hs : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s • z)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB t).re ≤ s.re)
    (n : ℕ) :
    letI := (F n).coaction
    letI := (X Z).coaction
    ∀ f : Hom ℂ B (F n).V (X Z).V, ∀ w : ((W) n).V,
      DescendsLinearly (U := T.V) (V := (X Z).V) (RT) (fun y ↦ f (w ⊗ₜ[ℂ] y)) := by
  classical
  let _ := (F n).coaction
  let _ := (X Z).coaction
  letI : TauCeti.Comodule ℂ B ((W) n).V :=
    exteriorPowerComodule (quotientAdjointComodule (H) (M) (L) (hi) hB) n
  letI := (Tₗ).coaction
  have hF : (F n).coaction = tensor ℂ B ((W) n).V (Tₗ).V :=
    C.relativeExteriorTensor_coaction T n
  refine fun f w ↦ ?_
  let AW : Module.End ℂ ((W) n).V := coactComponent (tangentFunctional B t)
  let AT : Module.End ℂ T.V := T.action Q.compactGradingElement
  have ht : (M).inclusion t = Q.compactGradingElement :=
    Subtype.ext ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) t).trans
      C.ambient_inclusion_tangent_compactGrading)
  have ht' : (H).incl ((L).inclusion t) = Q.compactGradingElement := by
    rw [← ht]
    exact DFunLike.congr_fun (hinc) t
  have hAT : AT = coactComponent (tangentFunctional B t) («M» := (Tₗ).V) := by
    change T.action Q.compactGradingElement = _
    rw [← ht']
    exact (Tₗ).differential t
  have hExteriorBounds := Q.compactLeviQuotientExterior_grading_bounds hC hB t ht n
  obtain ⟨hW, _, hWupper, _⟩ := hExteriorBounds
  have hTypeBounds := C.compactType_grading_of_highestWeight T hT μ v hv hcart hpos
  obtain ⟨hTdiag, _, hTupper⟩ := hTypeBounds
  obtain ⟨J, b, a, hb⟩ := exists_eigenbasis_of_iSup_eq_top AW hW
  obtain ⟨I, c, d, hc⟩ := exists_eigenbasis_of_iSup_eq_top AT hTdiag
  have hlow := (Q.normalizedCoinduced_lowest_grading Z t
    C.ambient_inclusion_tangent_compactGrading s hs).2.1
  have he (j : J) (i : I) (r : ℂ) (hr : r.re < 0)
      (x : P.k) (hx : x ∈ Q.compactGradingAction.eigenspace r) :
      f (b j ⊗ₜ[ℂ] T.action x (c i)) = 0 := by
    have hx' := Module.End.mem_eigenspace_iff.mp hx
    have hy := C.compactAction_pow_mem_gradingEigenspace T Q.compactGradingElement
      x r (d i) (c i) hx' (Module.End.mem_eigenspace_iff.mpr (hc i)) 1
    have hy' : AT (T.action x (c i)) = (d i + r) • T.action x (c i) := by
      simpa only [pow_one, Nat.cast_one, one_mul] using Module.End.mem_eigenspace_iff.mp hy
    let y := T.action x (c i)
    have ha : (a j).re ≤ (Q.compactRadicalTrace hC hB t).re := by
      apply le_of_not_gt
      intro h
      exact b.ne_zero j ((Submodule.mem_bot ℂ).mp
        (hWupper _ h ▸ mem_eigenspace_iff.mpr (hb j)))
    have hd : (d i).re ≤ (μ C.compactGrading).re := by
      apply le_of_not_gt
      intro h
      exact c.ne_zero i ((Submodule.mem_bot ℂ).mp
        (hTupper _ h ▸ mem_eigenspace_iff.mpr (hc i)))
    have hlt : (a j + (d i + r)).re < s.re := by simp only [Complex.add_re]; linarith
    exact tensor_evaluation_eq_zero_of_grading_lt
      (V₁ := ((W) n).V) (V₂ := (Tₗ).V) (V₃ := (X Z).V) t s (a j) (d i + r)
      hlow (b j) y (hb j) ((LinearMap.congr_fun hAT y).symm.trans hy') hlt
        (homAlongCoaction (b := (X Z).coaction) hF rfl f)
  have hN (j : J) (i : I) (x : N) : f (b j ⊗ₜ[ℂ] T.action x (c i)) = 0 := by
    let k : P.k →ₗ[ℂ] (X Z).V := f.toLinearMap.comp
      ((TensorProduct.mk ℂ ((W) n).V T.V (b j)).comp
        ((LinearMap.applyₗ (R := ℂ) (M₂ := T.V) (c i)).comp T.action.toLinearMap))
    have hle : Q.compactOppositeRadicalSubspace ≤ LinearMap.ker k := by
      rw [Q.compactOppositeRadicalSubspace_eq_gradingPart]
      exact iSup_le fun r ↦ iSup_le fun hr y hy ↦ he j i r hr y hy
    exact hle x.property
  have hall (x : N) (u : ((W) n).V) (y : T.V) :
      f (u ⊗ₜ[ℂ] T.action x y) = 0 := by
    let F₀ := TensorProduct.curry
      (f.toLinearMap.comp (TensorProduct.map LinearMap.id (T.action (x : P.k))))
    have hF : F₀ = 0 := by
      apply b.ext
      intro j
      apply c.ext
      intro i
      exact hN j i x
    exact LinearMap.congr_fun (LinearMap.congr_fun hF u) y
  let Fw := f.toLinearMap.comp (TensorProduct.mk ℂ ((W) n).V T.V w)
  have hker : (RT) ≤ LinearMap.ker Fw := by
    rw [Q.compactType_nilradicalRelations_eq hC hB T]
    apply iSup_le
    intro x
    rintro _ ⟨y, rfl⟩
    exact hall x w y
  exact ⟨(RT).liftQ Fw hker, fun y ↦ rfl⟩


end ClassicalFPP.BottomLayerCartan
