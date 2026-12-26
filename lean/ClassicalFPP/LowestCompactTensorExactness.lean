import ClassicalFPP.OccurringCompactLowerExteriorVanishing
import ClassicalFPP.CompactNilradicalTensorShortExact
import ClassicalFPP.FiniteCompactCoefficientInduction
import ClassicalFPP.FiniteCompactCochainLift

noncomputable section

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.Comodule.tensor

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (X : HarishChandraAction P V)
  {S W : Type u} [AddCommGroup S] [Module ℂ S] [TauCeti.Comodule ℂ B S]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "R" => Q.noncompactRadicalDegree
local notation "Pk" => P.compactLiePair hC
local notation "Res" => GKModule.restrictCompactFunctor (Q.compactLiePairRestriction hC)
local notation "N" => P.k.comap Q.u.incl
local notation "E" => fun r ↦ ⋀[ℂ]^r (Q.u ⧸ (N).toSubmodule)
local notation "Dᵣ" => fun r ↦ Module.Dual ℂ (E r)
local notation "cD" => Q.transverseExteriorDualCoaction hB hC
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "cC" => GKModule.tensorCoefficientCochainCoaction hB cN (S := S)
local notation "M" => GKModule.tensorCoefficientCochainMap hB cN (S := S)
local notation "ExactAt" => Q.CompactNilradicalTensorMultiplicityExact hC hB (S := S)

private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (Q.u ⧸ (N).toSubmodule)).exteriorPower r)

section PairCoefficient

variable (X₀ : GKModule.{u} P.pairCoordinates)

private abbrev ambientCompactCoefficient : GKModule.{u} Pk :=
  (GKModule.restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
    (P.compactLiePair_adjoint hC )).obj X₀

local notation "Xₖ" => ambientCompactCoefficient C X₀

private theorem tensorCoefficient_exact_of_subsingleton (τ : LeviCompactType B)
    (Y : GKModule.{u} (Q.compactLieAtLeviGroup hC)) (hY : Subsingleton Y.V) (n : ℕ) :
    let _ := τ.action
    ExactAt Y (Fin τ.dim → ℂ) n := by
  let _ := τ.action
  let _ := hY
  have hz (x : S ⊗[ℂ] Y.V) : x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul s v =>
      rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add x y hx hy =>
      rw [hx, hy, add_zero]
  cases n with
  | zero =>
    dsimp only [ProperThetaStableParabolic.CompactNilradicalTensorMultiplicityExact]
    let _ := cC Y 0
    intro f _
    apply Hom.ext
    intro u
    apply AlternatingMap.ext
    intro v
    exact hz _
  | succ a =>
    dsimp only [ProperThetaStableParabolic.CompactNilradicalTensorMultiplicityExact]
    let _ := cC Y a
    let _ := cC Y (a + 1)
    intro f _
    refine ⟨0, fun u ↦ ?_⟩
    apply AlternatingMap.ext
    intro v
    exact (hz _).trans (hz _).symm

set_option maxHeartbeats 4500000 in
private theorem compactNilradicalTensorMultiplicityExact_of_simpleVanishing
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (τ : LeviCompactType B) (n r : ℕ)
    (hsimple : ∀ (T : GKModule.{u} Pk) [FiniteDimensional ℂ T.V],
      Nontrivial T.V →
      (let _ := T.coaction; ∀ S : TauCeti.Subcomodule ℂ A T.V, S = ⊥ ∨ S = ⊤) →
      ∀ (k : T ⟶ Xₖ), Function.Injective (GKModule.linearMap k) →
        let _ := τ.action
        let _ := cD r
        let J := Q.compactNilradicalComplexAtLevi hC hB ((Res).obj T)
        let _ := (J.cohomology n).coaction
        ∀ f : Hom ℂ B (Fin τ.dim → ℂ) ((Dᵣ r) ⊗[ℂ] (J.cohomology n).V), f = 0)
    (j : let _ := cD r; Hom ℂ B W (Dᵣ r)) (p : Hom ℂ B W S)
    (hj : Function.Injective j) (hp : Function.Surjective p) :
    let _ := τ.action
    ExactAt ((Res).obj Xₖ) (Fin τ.dim → ℂ) n := by
  let U := Fin τ.dim → ℂ
  let _ := τ.action
  let _ := cD r
  let Y := (Res).obj Xₖ
  have finite (T : GKModule.{u} Pk) [FiniteDimensional ℂ T.V]
      (i : T ⟶ Xₖ) (hi : Function.Injective (GKModule.linearMap i)) :
      ExactAt ((Res).obj T) U n := by
    refine GKModule.finite_compact_coefficient_induction (P.compactLiePair_full hC) hredA Xₖ
      (fun F ↦ ExactAt ((Res).obj F) U n) ?_ ?_ ?_ T i hi
    · intro F hF
      exact tensorCoefficient_exact_of_subsingleton C τ ((Res).obj F) hF n
    · intro F _ hF hs k hk
      let _ := F.coaction
      let _ := X₀.coaction
      let Wₖ := (Res).obj F
      let J := Q.compactNilradicalComplexAtLevi hC hB Wₖ
      let _ := (J.cohomology n).coaction
      apply Q.compactNilradicalTensorMultiplicityExact_of_noCohomologyMap hC hB hredB Wₖ n
      have hvan := hsimple F hF hs k hk
      exact tensor_noHom_quotient_of_noHom hredB j p hj hp hvan
    · intro F T' hleft hright
      let _ := F.coaction
      let i' := GKModule.ofMap T'.inclusion T'.inclusion_intertwines
      let q' := GKModule.ofMap T'.projection T'.projection_intertwines
      have hq' := T'.carrier.toSubmodule.mkQ_surjective
      have he : Function.Exact (GKModule.linearMap ((Res).map i'))
          (GKModule.linearMap ((Res).map q')) := LinearMap.exact_subtype_mkQ T'.carrier.toSubmodule
      exact Q.compactNilradicalTensorMultiplicityExact_of_shortExact hC hB (S := S)
        hredB ((Res).map i') ((Res).map q') Subtype.val_injective hq' he n hleft hright
  cases n with
  | zero =>
    dsimp only [ProperThetaStableParabolic.CompactNilradicalTensorMultiplicityExact]
    let _ := cC Y 0
    intro f hf
    have hcompact₀ := Q.exists_finiteCompactTensorCycleLift hC hB Xₖ (S := S) 0 f hf
    obtain ⟨F, hF, g, hg, hg'⟩ := hcompact₀
    let _ := hF
    let G := (Res).obj F.asGKModule
    let _ := cC G 0
    have hzero := finite F.asGKModule (GKModule.ofMap F.inclusion F.inclusion_intertwines)
      Subtype.val_injective
    have hg₀ : g = 0 := hzero g hg'
    rw [hg₀] at hg
    exact hg.symm.trans (Hom.comp_zero _)
  | succ a =>
    dsimp only [ProperThetaStableParabolic.CompactNilradicalTensorMultiplicityExact]
    let _ := cC Y a
    let _ := cC Y (a + 1)
    intro f hf
    have hcompactSucc := Q.exists_finiteCompactTensorCycleLift hC hB Xₖ (S := S)
      (a + 1) f hf
    obtain ⟨F, hF, g, hg, hg'⟩ := hcompactSucc
    let _ := hF
    let G := (Res).obj F.asGKModule
    let _ := cC G a
    let _ := cC G (a + 1)
    let k := GKModule.ofMap F.inclusion F.inclusion_intertwines
    have hfinish := finite F.asGKModule k Subtype.val_injective
    have hprimitive := hfinish g hg'
    obtain ⟨p', hp'⟩ := hprimitive
    refine ⟨(M ((Res).map k) a).comp p', fun u ↦ ?_⟩
    exact (GKModule.tensorCoefficientCochainMap_d hB cN (S := S)
      Q.compactRadicalCompactIncl ((Res).map k) a (p' u)).symm.trans
      ((congrArg (M ((Res).map k) (a + 1)) (hp' u)).trans (DFunLike.congr_fun hg u))
set_option maxHeartbeats 4500000 in
/-- Each subquotient of the dual transverse exterior coefficient has exact
compact nilradical multiplicity cochains below the top transverse degree. -/
theorem compactNilradicalTensorMultiplicityExact_of_pairCostBound_offBoundary
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (μ ξ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs X₀.coaction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (n r : ℕ) (hoff : r < R ∨ 0 < n)
    (j : let _ := cD r; Hom ℂ B W (Dᵣ r)) (p : Hom ℂ B W S)
    (hj : Function.Injective j) (hp : Function.Surjective p) :
    let _ := τ.action
    ExactAt ((Res).obj Xₖ) (Fin τ.dim → ℂ) n := by
  refine C.compactNilradicalTensorMultiplicityExact_of_simpleVanishing
    X₀ hredA hredB τ n r ?_ j p hj hp
  intro F _ hF hs k hk
  exact C.compactNilradicalCohomology_no_exterior_map_of_costBound_offBoundary
    F X₀.coaction hF hs (GKModule.toComoduleHom (GKModule.morphism_intertwines k)) hk
    n r hoff μ ξ lambdaA hbound τ hτ hshift hlambda hq


/-- The strict grading bound yields exactness for all transverse exterior
coefficients and their subquotients. -/
theorem compactNilradicalTensorMultiplicityExact_of_pairGradingBound
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (μ ξ «λ» : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs X₀.coaction →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re < (γ C.compactGrading).re)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (n r : ℕ) (j : let _ := cD r; Hom ℂ B W (Dᵣ r)) (p : Hom ℂ B W S)
    (hj : Function.Injective j) (hp : Function.Surjective p) :
    let _ := τ.action
    ExactAt ((Res).obj Xₖ) (Fin τ.dim → ℂ) n := by
  refine C.compactNilradicalTensorMultiplicityExact_of_simpleVanishing
    X₀ hredA hredB τ n r ?_ j p hj hp
  intro F _ hF hs k hk
  exact C.compactNilradicalCohomology_no_exterior_map_of_occurring_grading_gt
    F X₀.coaction hF hs (GKModule.toComoduleHom (GKModule.morphism_intertwines k)) hk
    n r μ ξ «λ» hbound τ hτ hshift «hλ» hq


/-- The weak grading bound gives exactness away from the transverse
determinant in compact degree zero. -/
theorem compactNilradicalTensorMultiplicityExact_of_pairGradingBound_offBoundary
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (μ ξ «λ» : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs X₀.coaction →
      D.IsHighestWeight σ γ → (μ C.compactGrading).re ≤ (γ C.compactGrading).re)
    (hμdom : ∀ α : D.h.root, 0 < (α.1 D.positiveElement).re → 0 ≤ (μ (D.coroot α)).re)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (n r : ℕ) (hoff : r < R ∨ 0 < n) (j : let _ := cD r; Hom ℂ B W (Dᵣ r)) (p : Hom ℂ B W S)
    (hj : Function.Injective j) (hp : Function.Surjective p) :
    let _ := τ.action
    ExactAt ((Res).obj Xₖ) (Fin τ.dim → ℂ) n := by
  refine C.compactNilradicalTensorMultiplicityExact_of_simpleVanishing
    X₀ hredA hredB τ n r ?_ j p hj hp
  intro F _ hF hs k hk
  exact C.compactNilradicalCohomology_no_exterior_map_of_occurring_grading_bound_offBoundary
    F X₀.coaction hF hs (GKModule.toComoduleHom (GKModule.morphism_intertwines k)) hk
    n r hoff μ ξ «λ» hbound hμdom τ hτ hshift «hλ» hq


theorem compactNilradicalTensorMultiplicityExact_of_pairCostBound
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (μ ξ lambdaA : C.Weight)
    (hbound : ∀ (σ : CompactType A₀) γ, σ.Occurs X₀.coaction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (n r : ℕ) (hr : r < R)
    (j : let _ := cD r; Hom ℂ B W (Dᵣ r)) (p : Hom ℂ B W S)
    (hj : Function.Injective j) (hp : Function.Surjective p) :
    let _ := τ.action
    ExactAt ((Res).obj Xₖ) (Fin τ.dim → ℂ) n := by
  exact C.compactNilradicalTensorMultiplicityExact_of_pairCostBound_offBoundary X₀ hredA hredB
    μ ξ lambdaA hbound τ hτ hshift hlambda hq n r (Or.inl hr) j p hj hp

end PairCoefficient

abbrev compactNilradicalTensorMultiplicityExact_of_costBound :=
  C.compactNilradicalTensorMultiplicityExact_of_pairCostBound X.toGKModule (S := S) (W := W)

local notation "Xₖ" => ambientCompactCoefficient C X.toGKModule

theorem compactNilradicalTensorMultiplicityExact_of_lowest
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ ξ lambdaA : C.Weight)
    (hlow : D.IsLowest X.compactAction δ) (hδ : D.IsHighestWeight δ μ)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (n r : ℕ) (hr : r < R)
    (j : let _ := cD r; Hom ℂ B W (Dᵣ r)) (p : Hom ℂ B W S)
    (hj : Function.Injective j) (hp : Function.Surjective p) :
    let _ := τ.action
    ExactAt ((Res).obj Xₖ) (Fin τ.dim → ℂ) n :=
  C.compactNilradicalTensorMultiplicityExact_of_costBound X hredA hredB μ ξ lambdaA
    (fun _ _ ↦ C.compactType_cost_le_of_isLowest hlow hδ)
    τ hτ hshift hlambda hq n r hr j p hj hp

end ClassicalFPP.BottomLayerCartan
