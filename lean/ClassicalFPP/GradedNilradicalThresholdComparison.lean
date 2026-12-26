import ClassicalFPP.FilteredMixedCochainDifferentials
import ClassicalFPP.FilteredMixedCoefficientKernel
import ClassicalFPP.ComoduleFactorization

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem alternatingMap_lift_through_injective
    {M V W : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {n : ℕ} (i : V →ₗ[ℂ] W) (hi : Function.Injective i)
    (f : AlternatingMap ℂ M W (Fin n)) (hf : ∀ v, f v ∈ i.range) :
    ∃ g : AlternatingMap ℂ M V (Fin n), i.compAlternatingMap g = f := by
  let e := LinearEquiv.ofInjective i hi
  refine ⟨e.symm.toLinearMap.compAlternatingMap (f.codRestrict i.range hf), ?_⟩
  exact AlternatingMap.ext fun v ↦ congrArg Subtype.val (e.apply_symm_apply ⟨f v, hf v⟩)

namespace ClassicalFPP.ProperThetaStableParabolic

universe u v

variable {A₀ B g₀ : Type u} {U : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hB : AlgebraicPointsSeparate B) (X : GKModule.{u} Q.ambientPair)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "E" => fun r ↦ ⋀[ℂ]^r T
local notation "D" => fun r ↦ Module.Dual ℂ (E r)
local notation "L" => Q.transverseExteriorDualRealDegrees
local notation "F" => Q.gradedNilradicalThresholdFiltration hB X hC (U := U)
local notation "S" => Q.gradedNilradicalThresholdCoefficient hB X hC
local notation "G" => Q.gradedNilradicalMultiplicity hB X hC U
local notation "cD" => Q.transverseExteriorDualCoaction hB hC
local notation "cG" => Q.gradedNilradicalCochainCoaction hB X hC
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "Fs" => Q.filteredExteriorSubspace hB hC
local notation "Hs" => Q.filteredExteriorHigher hB hC
local notation "j" => Q.filteredMixedCoefficientInclusion X hB hC
local notation "I" => Q.filteredMixedCochainInclusion X hB hC
local notation "J" => Q.filteredMixedCochainQuotient X hB hC
local notation "cF" => fun a r s ↦
  cochainComodule (V := (Fs r s) ⊗[ℂ] X.V) cN (Q.filteredMixedTensorCoaction X hB hC r s) hB a
local notation "cQ" => fun a r s ↦
  cochainComodule (V := ((Fs r s) ⧸ (Hs r s)) ⊗[ℂ] X.V) cN (Q.filteredMixedQuotientCoaction X hB hC r s) hB a

private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

/-- A rational multiplicity cochain supported in the weak threshold
factors through the corresponding filtered mixed cochain term. -/
theorem exists_filteredMixedCochainLift (a r : ℕ) (s : ℝ) (f : G a r)
    (hf : f ∈ F a r ((L r).filter (fun t ↦ s ≤ t))) :
    letI : TauCeti.Comodule ℂ B (Cochain N ((Fs r s) ⊗[ℂ] X.V) a) := cF a r s
    ∃ g : Hom ℂ B U (Cochain N ((Fs r s) ⊗[ℂ] X.V) a), ∀ u : U, I a r s (g u) = f u := by
  letI : AddCommGroup (Cochain N ((Fs r s) ⊗[ℂ] X.V) a) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (Cochain N (E r →ₗ[ℂ] X.V) a) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : TauCeti.Comodule ℂ B (Cochain N (E r →ₗ[ℂ] X.V) a) := cG a r
  letI : TauCeti.Comodule ℂ B (Cochain N ((Fs r s) ⊗[ℂ] X.V) a) := cF a r s
  let i : ((Fs r s) ⊗[ℂ] X.V) →ₗ[ℂ] (E r →ₗ[ℂ] X.V) := j r s
  have he : S r ((L r).filter (fun t ↦ s ≤ t)) = i.range :=
    Q.gradedNilradicalThresholdCoefficient_filter hB X hC r (fun t ↦ s ≤ t)
  have hi : Function.Injective i := Q.filteredMixedCoefficientInclusion_injective X hB hC r s
  have hfu (u : U) (v : Fin a → N) : f u v ∈ i.range :=
    (congrArg (fun W : Submodule ℂ (E r →ₗ[ℂ] X.V) ↦ f u v ∈ W) he).mp (hf u v)
  let m : Hom ℂ B (Cochain N ((Fs r s) ⊗[ℂ] X.V) a) (Cochain N (E r →ₗ[ℂ] X.V) a) :=
    ⟨(I a r s).toLinearMap, (I a r s).map_coact⟩
  have hm : Function.Injective m := Q.filteredMixedCochainInclusion_injective X hB hC a r s
  let f₀ : Hom ℂ B U (Cochain N (E r →ₗ[ℂ] X.V) a) :=
    ⟨f.toLinearMap, f.map_coact⟩
  have hmf (u : U) : f₀ u ∈ m.toLinearMap.range := by
    let fᵤ : AlternatingMap ℂ N (E r →ₗ[ℂ] X.V) (Fin a) := f₀ u
    have hfu' : ∀ v : Fin a → N, fᵤ v ∈ i.range := hfu u
    have hlift : ∃ g : AlternatingMap ℂ N ((Fs r s) ⊗[ℂ] X.V) (Fin a),
        i.compAlternatingMap g = fᵤ := by
      set_option backward.isDefEq.respectTransparency true in
        exact alternatingMap_lift_through_injective
          (M := N) (V := (Fs r s) ⊗[ℂ] X.V) (W := E r →ₗ[ℂ] X.V) (n := a)
          i hi fᵤ hfu'
    obtain ⟨lifted, hlifted⟩ := hlift
    refine LinearMap.mem_range.mpr ⟨lifted, AlternatingMap.ext fun v ↦ ?_⟩
    exact (Q.filteredMixedCochainInclusion_apply X hB hC a r s lifted v).trans
      (AlternatingMap.congr_fun hlifted v)
  have hfactor : ∃ g : Hom ℂ B U (Cochain N ((Fs r s) ⊗[ℂ] X.V) a),
      m.comp g = f₀ := by
    set_option backward.isDefEq.respectTransparency true in
      exact exists_factor_through_injective (B := B) (U := U)
        (V := Cochain N ((Fs r s) ⊗[ℂ] X.V) a) (W := Cochain N (E r →ₗ[ℂ] X.V) a)
        m hm f₀ hmf
  obtain ⟨g, hg⟩ := hfactor
  exact ⟨g, fun u ↦ DFunLike.congr_fun hg u⟩

/-- The image in the graded term of a cochain killed by the threshold
quotient has coefficients entirely in the strict threshold. -/
theorem filteredMixedCochainInclusion_mem_strictThreshold (a r : ℕ) (s : ℝ)
    (f : Cochain N ((Fs r s) ⊗[ℂ] X.V) a) (hf : J a r s f = 0) (v : Fin a → N) :
    I a r s f v ∈ S r ((L r).filter (fun t ↦ s < t)) := by
  rw [Q.filteredMixedCochainInclusion_apply]
  apply Q.filteredMixedCoefficient_mem_strictThreshold_of_quotient_zero X hB hC r s
  simpa only [Q.filteredMixedCochainQuotient_apply, AlternatingMap.zero_apply]
    using AlternatingMap.congr_fun hf v

end ClassicalFPP.ProperThetaStableParabolic
