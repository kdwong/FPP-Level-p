import ClassicalFPP.CompactNilradicalTensorCochainExactness
import ClassicalFPP.PairTensorCochainCoefficientMap

noncomputable section

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.Comodule.tensor

universe u v

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  {U : Type v} {S : Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [TauCeti.Comodule ℂ B U] [AddCommGroup S] [Module ℂ S]
  [TauCeti.Comodule ℂ B S]

local notation "Pₖ" => Q.compactLieAtLeviGroup hC
local notation "N" => P.k.comap Q.u.incl
local notation "J" => Q.compactNilradicalComplexAtLevi hC hB
local notation "E" => fun Y ↦ Q.compactNilradicalTensorCochainEval hC hB Y S
local notation "C" => fun (Y : GKModule Pₖ) n ↦ Cochain N (S ⊗[ℂ] Y.V) n
local notation "cC" => GKModule.tensorCoefficientCochainCoaction hB
  (Q.compactRadicalComodule hC hB) (S := S)
local notation "ρ" => fun (Y : GKModule Pₖ) ↦
  (LinearMap.lTensorHom S).comp (Y.action.comp Q.compactRadicalCompactIncl).toLinearMap
local notation "b" => (LieAlgebra.ad ℂ N).toLinearMap
local notation "δ" => fun Y n ↦ differential (ρ Y) b n

private def compactNilradicalTensorEvaluationHom (Y : GKModule.{u} Pₖ) (n : ℕ) :
    let _ := ((J Y).term n).coaction
    let _ := cC Y n
    Hom ℂ B (S ⊗[ℂ] ((J Y).term n).V) (C Y n) := by
  let _ := ((J Y).term n).coaction
  let _ := cC Y n
  exact ⟨(E Y n).toLinearMap,
    Q.compactNilradicalTensorCochainEval_colinear hC hB Y S inferInstance n⟩

local notation "e" => Q.compactNilradicalTensorEvaluationHom hC hB (S := S)

/-- The compact nilradical differential on tensor coefficients is rational. -/
def compactNilradicalTensorDifferential (Y : GKModule.{u} Pₖ) (n : ℕ) :
    let _ := cC Y n
    let _ := cC Y (n + 1)
    Hom ℂ B (C Y n) (C Y (n + 1)) := by
  let _ := cC Y n
  let _ := cC Y (n + 1)
  let _ := ((J Y).term n).coaction
  let _ := ((J Y).term (n + 1)).coaction
  let T := Hom.tensorMap (Hom.id ℂ B S) (GKModule.toComoduleHom ((J Y).intertwines n))
  let G := (e Y (n + 1)).comp T
  have hG : (δ Y n).comp (E Y n).toLinearMap = G.toLinearMap :=
    (Q.compactNilradicalTensorCochainEval_d hC hB Y S n).symm
  refine ⟨δ Y n, ?_⟩
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (E Y n).surjective w
  change (δ Y n).rTensor B ((cC Y n).coact (E Y n v)) = (cC Y (n + 1)).coact (δ Y n (E Y n v))
  have he : ((E Y n).toLinearMap.rTensor B) (coact v) = (cC Y n).coact (E Y n v) :=
    (e Y n).map_coact_apply v
  rw [← he, ← LinearMap.rTensor_comp_apply, hG]
  exact (G.map_coact_apply v).trans
    (congrArg (cC Y (n + 1)).coact (LinearMap.congr_fun hG v).symm)

/-- Exactness at a fixed degree of the rational compact nilradical
multiplicity complex, with the degree-zero kernel convention. -/
def CompactNilradicalTensorMultiplicityExact
    (Y : GKModule.{u} Pₖ) (U : Type v) [AddCommGroup U] [Module ℂ U]
    [TauCeti.Comodule ℂ B U] (n : ℕ) : Prop :=
  match n with
  | 0 =>
    let _ := cC Y 0
    ∀ f : Hom ℂ B U (C Y 0), (∀ u, δ Y 0 (f u) = 0) → f = 0
  | a + 1 =>
    let _ := cC Y a
    let _ := cC Y (a + 1)
    ∀ f : Hom ℂ B U (C Y (a + 1)), (∀ u, δ Y (a + 1) (f u) = 0) →
      ∃ g : Hom ℂ B U (C Y a), ∀ u, δ Y a (g u) = f u

theorem compactNilradicalTensorMultiplicityExact_of_noCohomologyMap
    (hred : IsLinearlyReductive.{u} B) (Y : GKModule.{u} Pₖ) (n : ℕ)
    (hvan : let _ := ((J Y).cohomology n).coaction
      ∀ f : Hom ℂ B U (S ⊗[ℂ] ((J Y).cohomology n).V), f = 0) :
    Q.CompactNilradicalTensorMultiplicityExact hC hB (S := S) Y U n := by
  cases n with
  | zero => exact Q.compactNilradicalTensorCochain_cycle_zero hC hB Y hred hvan
  | succ a => exact Q.compactNilradicalTensorCochain_boundary hC hB Y hred a hvan

end ClassicalFPP.ProperThetaStableParabolic
