import ClassicalFPP.InvariantCycleMultiplicityComparison
import ClassicalFPP.NilradicalTopHighestVectors
import ClassicalFPP.PrescribedLeviLowestCohomologySurvival
import ClassicalFPP.SelectedCompactTypeHom
import ClassicalFPP.TopNilradicalInvariantMultiplicity
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCNilradicalTopHighestVectors
import AlgebraicFPP.HCPrescribedLeviLowestCohomologySurvival

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open ClassicalFPP.LieCochain Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q) (X : Langlands.HarishChandra.HC.{u} ρX.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "Y" => Representations.restrictCompact Q.compactPairRestriction (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
local notation "J" => Q.nilradicalComplexAtLevi C.leviPoints (Y)
local notation "R" => Q.noncompactRadicalDegree
local notation "H" => Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket

/-- In the prescribed lowest compact weight, top-transverse evaluation
and passage to cohomology identify the two multiplicity spaces and
intertwine the ambient invariant action with the relative projection. -/
theorem exists_prescribedNilradicalMultiplicityEquiv_fixedEnveloping_hc
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (E : FiniteCoalgebraDecomposition A)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) (hocc : τ.Occurs (H).coaction) :
    letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    letI := τ.action; letI := (H).coaction
    ∃ L : Hom ℂ A (Fin δ.dim → ℂ) X.obj.V ≃ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) (H).V,
      ∀ (a : K) f,
        L (fixedEnveloping_compactHomEnd δ.action P.preservesBracket C.ambientPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) a f) =
          fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket C.leviPoints (H)
            (Q.cohomologicalFixedEnvelopingProjection C.ambientPoints C.leviPoints hc a) (L f) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI := τ.action
  rw [← Nat.zero_add R] at hocc ⊢
  let U := Fin τ.dim → ℂ
  let n := 0 + R
  let H₀ := (J).cohomology n
  letI := H₀.coaction
  let W := Q.topNilradicalMultiplicityCycles C.leviPoints (Y) (T := U)
  let T := P.compactTypePairLift C.ambientPoints δ
  let e : ULift.{u} (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨w, hw, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ μ hδ
  have htop := C.exists_compactHighestVectorMap_of_topNilradicalCycles_with_evaluation_hc X τ ξ hτ
  rw [← hshift] at htop
  obtain ⟨v, t, j, hj, hjv⟩ := htop
  let J₀ := C.compactMultiplicityHighestVectorEquiv_hc X hredA δ μ w hw ⟨hcart, hpos⟩
  let Eδ := J₀.symm.trans (C.compactLiftHomEquiv δ (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X))
  let j' : W →ₗ[ℂ] Hom ℂ A (Fin δ.dim → ℂ) X.obj.V := Eδ.toLinearMap.comp j
  have hj' : Function.Injective j' := Eδ.injective.comp hj
  have hEval (z : W) : j' z (e w) = (j z : X.obj.V) := by
    change linearMap (J₀.symm (j z)) (e.symm (e w)) = _
    rw [e.symm_apply_apply]
    exact congrArg Subtype.val (J₀.apply_symm_apply _)
  let F := Q.nilradicalMultiplicityFiltration C.leviPoints (Y) (U := U)
  let d := Q.nilradicalMultiplicityDifferential C.leviPoints (Y) (U := U)
  let cl (k : ℕ) := (Q.nilradicalMultiplicityCycleClass C.leviPoints (Y) (U := U) k).comp
    (Submodule.inclusion (inf_le_right : F k R ⊓ (d k).ker ≤ (d k).ker))
  have hsurj (k : ℕ) (hk : k = R) : Function.Surjective (cl k) := by
    subst k
    exact Q.nilradicalTopMultiplicityCycleClass_surjective C.leviPoints (Y) hredB C.ambientPoints R
      (fun a r _ hr ↦ C.prescribedLevi_gradedExactness_below_top_of_lowest_hc X hredA hredB
        δ μ lambdaA hlow hδ «hλ» hcontains τ ξ hτ hshift a r hr)
  let q : W →ₗ[ℂ] Hom ℂ B U H₀.V := cl n
  have hq : Function.Surjective q := hsurj n (Nat.zero_add R)
  change τ.Occurs H₀.coaction at hocc
  obtain ⟨y, hy⟩ := hocc
  obtain ⟨z, hz⟩ := hq y
  have hqne : ∃ z, q z ≠ 0 :=
    ⟨z, fun h ↦ hy (congrArg (fun f : Hom ℂ B U H₀.V ↦ f.toLinearMap) (hz.symm.trans h))⟩
  let op := Q.topNilradicalMultiplicityInvariantEnd C.leviPoints (Y) (T := U)
  let p := fun a : K ↦ fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket C.leviPoints H₀
    (Q.cohomologicalFixedEnvelopingProjection C.ambientPoints C.leviPoints hc a)
  have hjop (a : K) (z : W) :
      j' (op a z) =
        fixedEnveloping_compactHomEnd δ.action P.preservesBracket C.ambientPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) a (j' z) := by
    apply eval_injective_of_simple δ.action (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ.simple.2 (e w)
      (fun h ↦ hw (e.injective (h.trans e.map_zero.symm)))
    let _ := ((J).term n).coaction
    have hres := Q.nilradicalCochainValueEnd_topRestrict C.leviPoints (Y)
      (Q.nilradicalInvariantValueEnd C.leviPoints (Y) a) 0 (z.val v)
    have he := LinearMap.congr_fun (AlternatingMap.congr_fun hres 0) t
    exact ((hEval (op a z)).trans (hjv (op a z))).trans
      (he.trans (congrArg (UniversalEnvelopingAlgebra.lift ℂ X.obj.lieAction a.val)
        ((hEval z).trans (hjv z)).symm))
  have hqop (a : K) (z : W) : q (op a z) = p a (q z) := by
    apply Hom.ext
    intro v
    exact Q.topNilradicalMultiplicityInvariantEnd_class C.leviPoints (Y) a C.ambientPoints hc z v
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (Hom ℂ B U H₀.V) := Module.addCommMonoidToAddCommGroup ℂ
  exact multiplicityEquiv_of_invariant_cycle_quotient δ.action P.preservesBracket
    C.ambientPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) E C.ambientConnected hX
    ((ABPTV.admissible (P := P) ρX X) δ.dim δ.action δ.simple) δ.simple.2 op p j' hj' q hq hqne hjop hqop

end ClassicalFPP.BottomLayerCartan
