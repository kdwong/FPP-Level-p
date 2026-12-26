import ClassicalFPP.CompactNilradicalPositiveDegreeCost
import ClassicalFPP.CompactTypeFromSimple
import ClassicalFPP.CompactLowestTypeCost
import ClassicalFPP.CompactCohomologyLowerExteriorVanishing
import ClassicalFPP.FinitePairCentralCharacter

noncomputable section

open ClassicalFPP.RationalComodule TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.Comodule.tensor

universe u

variable {A₀ B g₀ W : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)
  (T : GKModule.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V]
  (ρ : RationalRepresentation A₀ W)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "Y" => GKModule.restrictCompact (Q.compactLiePairRestriction C.ambientPoints) T
local notation "N" => P.k.comap Q.u.incl
local notation "E" => fun r ↦ ⋀[ℂ]^r (Q.u ⧸ (N).toSubmodule)
local notation "M" => fun r ↦ Module.Dual ℂ (E r)
local notation "J" => Q.compactNilradicalComplexAtLevi C.ambientPoints C.leviPoints (Y)
local notation "cM" => Q.transverseExteriorDualCoaction C.leviPoints C.ambientPoints

private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (Q.u ⧸ (N).toSubmodule)).exteriorPower r)

local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.k)
local notation "N₊" => positiveRootSubalgebra D.h D.positiveElement

set_option maxHeartbeats 3800000 in
private theorem exists_occurring_compactHighest_with_centralCharacter
    (hT : Nontrivial T.V)
    (hs : let _ := T.coaction
      ∀ S : TauCeti.Subcomodule ℂ A T.V, S = ⊥ ∨ S = ⊤)
    (i : let _ := T.coaction; let _ := ρ; Hom ℂ A T.V W)
    (hi : Function.Injective i) :
    ∃ (σ : CompactType A₀) (γ : C.Weight) (v : T.V) (χ : Z →ₐ[ℂ] ℂ),
      σ.Occurs ρ ∧ D.IsHighestWeight σ γ ∧ v ≠ 0 ∧
      (∀ H : D.h, (Y).action (H : P.k) v = γ H • v) ∧
      (∀ x : N₊, (Y).action (x : P.k) v = 0) ∧
      (∀ (z : Z) (u : T.V),
        (UniversalEnvelopingAlgebra.lift ℂ (Y).action) z.val u = χ z • u) := by
  let _ := T.coaction
  let _ := ρ
  let _ : FiniteDimensional ℂ (Y).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  obtain ⟨σ, e, he⟩ := exists_compactType_equiv_of_simple T.coaction ⟨hT, hs⟩
  let _ := σ.action
  let h : Hom ℂ A (Fin σ.dim → ℂ) T.V := ⟨e.toLinearMap, he⟩
  let Tσ := P.compactTypeGKModule C.ambientPoints σ
  obtain ⟨γ, hγ⟩ := D.exists_highestWeight σ
  obtain ⟨w, hw, hwH, hwN⟩ := (P.compactTypeGKModule_highest_iff C.ambientPoints D σ γ).mp hγ
  have hσ : σ.Occurs ρ := by
    let f := i.comp h
    refine ⟨f, fun hf ↦ hw ((hi.comp e.injective) ?_)⟩
    have hz : f w = 0 := LinearMap.congr_fun hf w
    exact hz.trans f.map_zero.symm
  have hd (x : P.k) (v : Fin σ.dim → ℂ) : T.action x (e v) = e (Tσ.action x v) := by
    let t := P.compactTangentEquiv x
    have ht : (P.compactLiePair C.ambientPoints).inclusion t = x :=
      P.compactTangentEquiv.injective (P.compactTangentEquiv_pairInclusion C.ambientPoints t)
    have hd₁ : T.action x (e v) = lieAction (B := A) T.V t (e v) :=
      (congrArg (fun y : P.k ↦ T.action y (e v)) ht).symm.trans
        (LinearMap.congr_fun (T.differential t) (e v))
    have hd₂ : Tσ.action x v = lieAction (B := A) (Fin σ.dim → ℂ) t v :=
      (congrArg (fun y : P.k ↦ Tσ.action y v) ht).symm.trans
        (LinearMap.congr_fun (Tσ.differential t) v)
    exact hd₁.trans ((differential_natural t h v).trans (congrArg e hd₂.symm))
  have hcart (x : D.h) : (Y).action (x : P.k) (e w) = γ x • e w :=
    (hd (x : P.k) w).trans ((congrArg e (hwH x)).trans (e.map_smul (γ x) w))
  have hpos (x : positiveRootSubalgebra D.h D.positiveElement) :
      (Y).action (x : P.k) (e w) = 0 :=
    (hd (x : P.k) w).trans ((congrArg e (hwN x)).trans e.map_zero)
  have ht : T.IsIrreducible := ⟨hT, fun S _ ↦ hs S⟩
  have hI := P.compactType_lieIrreducible_of_connected C.ambientPoints T C.ambientConnected ht
  obtain ⟨χ, hχ⟩ := T.exists_centralCharacter_of_lieIrreducible hI
  have hne : e w ≠ 0 := fun he₀ ↦ hw (e.injective (he₀.trans e.map_zero.symm))
  exact ⟨σ, γ, e w, χ, hσ, hγ, hne, hcart, hpos, hχ⟩

set_option maxHeartbeats 6600000 in
/-- Every simple compact coefficient occurring in the original module
has zero prescribed Levi multiplicity in transverse degrees below the top. -/
theorem compactNilradicalCohomology_no_exterior_map_of_costBound_offBoundary
    (hT : Nontrivial T.V)
    (hs : let _ := T.coaction
      ∀ S : TauCeti.Subcomodule ℂ A T.V, S = ⊥ ∨ S = ⊤)
    (i : let _ := T.coaction; let _ := ρ; Hom ℂ A T.V W)
    (hi : Function.Injective i)
    (n r : ℕ) (hoff : r < Q.noncompactRadicalDegree ∨ 0 < n)
    (μ ξ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs ρ →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hμ : μ = ξ + C.noncompactShift)
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA) :
    let _ := τ.action
    let _ := cM r
    let _ := ((J).cohomology n).coaction
    ∀ f : Hom ℂ B (Fin τ.dim → ℂ) ((M r) ⊗[ℂ] ((J).cohomology n).V), f = 0 := by
  dsimp only
  let _ := τ.action
  let _ := cM r
  let _ := ((J).cohomology n).coaction
  let _ : FiniteDimensional ℂ (Y).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  obtain ⟨σ, γ, w, χ, hσ, hγ, hw, hcart, hpos, hχ⟩ :=
    C.exists_occurring_compactHighest_with_centralCharacter T ρ hT hs i hi
  have ht : T.IsIrreducible := ⟨hT, fun S _ ↦ hs S⟩
  have hmin := hbound σ γ hσ hγ
  apply C.compactNilradicalCohomology_no_exterior_map_offBoundary (Y) χ hχ n r μ γ ξ lambdaA
    hw hcart hpos τ hτ hμ hlambda hq hmin
  rcases hoff with hr | hn
  · exact Or.inl hr
  · exact Or.inr fun z hz heq ↦ hz
      (C.compactNilradicalCohomology_no_top_grading_of_pos T ht γ w hw
        hcart hpos n hn z heq)


theorem compactNilradicalCohomology_no_lowerExterior_map_of_costBound
    (hT : Nontrivial T.V)
    (hs : let _ := T.coaction
      ∀ S : TauCeti.Subcomodule ℂ A T.V, S = ⊥ ∨ S = ⊤)
    (i : let _ := T.coaction; let _ := ρ; Hom ℂ A T.V W)
    (hi : Function.Injective i)
    (n r : ℕ) (hr : r < Q.noncompactRadicalDegree)
    (μ ξ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs ρ →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hμ : μ = ξ + C.noncompactShift)
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA) :
    let _ := τ.action
    let _ := cM r
    let _ := ((J).cohomology n).coaction
    ∀ f : Hom ℂ B (Fin τ.dim → ℂ) ((M r) ⊗[ℂ] ((J).cohomology n).V), f = 0 := by
  exact C.compactNilradicalCohomology_no_exterior_map_of_costBound_offBoundary
    T ρ hT hs i hi n r (Or.inl hr) μ ξ lambdaA hbound τ hτ hμ hlambda hq


theorem compactNilradicalCohomology_no_lowerExterior_map_of_occurring_compactType
    (hT : Nontrivial T.V)
    (hs : let _ := T.coaction
      ∀ S : TauCeti.Subcomodule ℂ A T.V, S = ⊥ ∨ S = ⊤)
    (i : let _ := T.coaction; let _ := ρ; Hom ℂ A T.V W)
    (hi : Function.Injective i)
    (n r : ℕ) (hr : r < Q.noncompactRadicalDegree)
    (δ : CompactType A₀) (μ ξ lambdaA : C.Weight)
    (hlow : D.IsLowest ρ δ) (hδ : D.IsHighestWeight δ μ)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hμ : μ = ξ + C.noncompactShift)
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA) :
    let _ := τ.action
    let _ := cM r
    let _ := ((J).cohomology n).coaction
    ∀ f : Hom ℂ B (Fin τ.dim → ℂ) ((M r) ⊗[ℂ] ((J).cohomology n).V), f = 0 :=
  C.compactNilradicalCohomology_no_lowerExterior_map_of_costBound T ρ hT hs i hi
    n r hr μ ξ lambdaA (fun _ _ ↦ C.compactType_cost_le_of_isLowest hlow hδ)
    τ hτ hμ hlambda hq


set_option maxHeartbeats 3800000 in
/-- A strict lower grading bound on the ambient compact highest weights
excludes the prescribed Levi type from every mixed exterior term. -/
theorem compactNilradicalCohomology_no_exterior_map_of_occurring_grading_gt
    (hT : Nontrivial T.V)
    (hs : let _ := T.coaction
      ∀ S : TauCeti.Subcomodule ℂ A T.V, S = ⊥ ∨ S = ⊤)
    (i : let _ := T.coaction; let _ := ρ; Hom ℂ A T.V W)
    (hi : Function.Injective i)
    (n r : ℕ) (μ ξ «λ» : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs ρ →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re < (γ C.compactGrading).re)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hμ : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ») :
    let _ := τ.action
    let _ := cM r
    let _ := ((J).cohomology n).coaction
    ∀ f : Hom ℂ B (Fin τ.dim → ℂ) ((M r) ⊗[ℂ] ((J).cohomology n).V), f = 0 := by
  let _ : FiniteDimensional ℂ (Y).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  have h := C.exists_occurring_compactHighest_with_centralCharacter T ρ hT hs i hi
  obtain ⟨σ, γ, v, χ, hσ, hγ, hv, hcart, hpos, hχ⟩ := h
  exact C.compactNilradicalCohomology_no_exterior_map_of_grading_gt (Y) χ hχ
    n r μ γ ξ «λ» hv hcart hpos τ hτ hμ «hλ» hq (hbound σ γ hσ hγ)

set_option maxHeartbeats 3800000 in
/-- A weak grading bound excludes the mixed terms outside the compact
degree-zero transverse determinant. -/
theorem compactNilradicalCohomology_no_exterior_map_of_occurring_grading_bound_offBoundary
    (hT : Nontrivial T.V)
    (hs : let _ := T.coaction
      ∀ S : TauCeti.Subcomodule ℂ A T.V, S = ⊥ ∨ S = ⊤)
    (i : let _ := T.coaction; let _ := ρ; Hom ℂ A T.V W)
    (hi : Function.Injective i)
    (n r : ℕ) (hoff : r < Q.noncompactRadicalDegree ∨ 0 < n)
    (μ ξ «λ» : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs ρ →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re ≤ (γ C.compactGrading).re)
    (hμdom : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (μ (D.coroot α)).re)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hμ : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ») :
    let _ := τ.action
    let _ := cM r
    let _ := ((J).cohomology n).coaction
    ∀ f : Hom ℂ B (Fin τ.dim → ℂ) ((M r) ⊗[ℂ] ((J).cohomology n).V), f = 0 := by
  let _ : FiniteDimensional ℂ (Y).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  have h := C.exists_occurring_compactHighest_with_centralCharacter T ρ hT hs i hi
  obtain ⟨σ, γ, v, χ, hσ, hγ, hv, hcart, hpos, hχ⟩ := h
  apply C.compactNilradicalCohomology_no_exterior_map_of_grading_bound (Y) χ hχ
    n r μ γ ξ «λ» hv hcart hpos τ hτ hμ «hλ» hq
  refine Or.inr ⟨hbound σ γ hσ hγ, hμdom, ?_⟩
  rcases hoff with hr | hn
  · exact Or.inl hr
  · have ht : T.IsIrreducible := ⟨hT, fun S _ ↦ hs S⟩
    exact Or.inr fun z hz heq ↦ hz
      (C.compactNilradicalCohomology_no_top_grading_of_pos T ht γ v hv
        hcart hpos n hn z heq)

end ClassicalFPP.BottomLayerCartan
