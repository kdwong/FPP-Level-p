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
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  {U : Type v} {S : Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [TauCeti.Comodule ℂ B U] [AddCommGroup S] [Module ℂ S]
  [TauCeti.Comodule ℂ B S]

local notation "Pₖ" => Q.compactLieAtLeviGroup hC
local notation "N" => P.k.comap Q.u.incl
local notation "J" => Q.compactNilradicalComplexAtLevi hC hB
local notation "E" => fun Y ↦ Q.compactNilradicalTensorCochainEval hC hB Y S
local notation "C" => fun (Y : Representations Pₖ) n ↦ Cochain N (S ⊗[ℂ] Y.V) n
local notation "cC" => Representations.tensorCoefficientCochainCoaction hB
  (Q.compactRadicalComodule hC hB) (S := S)
local notation "ρ" => fun (Y : Representations Pₖ) ↦
  (LinearMap.lTensorHom S).comp (Y.action.comp Q.compactRadicalCompactIncl).toLinearMap
local notation "b" => (LieAlgebra.ad ℂ N).toLinearMap
local notation "δ" => fun Y n ↦ differential (ρ Y) b n

private def compactNilradicalTensorEvaluationHom (Y : Representations.{u} Pₖ) (n : ℕ) :
    let _ := ((J Y).term n).coaction
    let _ := cC Y n
    Hom ℂ B (S ⊗[ℂ] ((J Y).term n).V) (C Y n) := by
  let _ := ((J Y).term n).coaction
  let _ := cC Y n
  exact ⟨(E Y n).toLinearMap,
    Q.compactNilradicalTensorCochainEval_colinear hC hB Y S inferInstance n⟩

local notation "e" => Q.compactNilradicalTensorEvaluationHom hC hB (S := S)

/-- A linear map whose composite with a surjective comodule morphism
is colinear is itself colinear. -/
private theorem colinear_of_surjective_precomposition
    {V W T : Type u} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
    [dV : TauCeti.Comodule ℂ B V] [dW : TauCeti.Comodule ℂ B W]
    [dT : TauCeti.Comodule ℂ B T]
    (p : Hom ℂ B V W) (hp : Function.Surjective p.toLinearMap)
    (f : W →ₗ[ℂ] T) (g : Hom ℂ B V T) (h : f.comp p.toLinearMap = g.toLinearMap) :
    (f.rTensor B).comp dW.coact = dT.coact.comp f := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := hp w
  change f.rTensor B (dW.coact (p.toLinearMap v)) = dT.coact (f (p.toLinearMap v))
  have he : p.toLinearMap.rTensor B (dV.coact v) = dW.coact (p.toLinearMap v) :=
    p.map_coact_apply v
  rw [← he, ← LinearMap.rTensor_comp_apply, h]
  exact (g.map_coact_apply v).trans (congrArg dT.coact (LinearMap.congr_fun h v).symm)

/-- The compact nilradical differential on tensor coefficients is rational. -/
def compactNilradicalTensorDifferential (Y : Representations.{u} Pₖ) (n : ℕ) :
    let _ := cC Y n
    let _ := cC Y (n + 1)
    Hom ℂ B (C Y n) (C Y (n + 1)) := by
  let _ := cC Y n
  let _ := cC Y (n + 1)
  let _ := ((J Y).term n).coaction
  let _ := ((J Y).term (n + 1)).coaction
  let T := Hom.tensorMap (Hom.id ℂ B S) (Representations.toComoduleHom ((J Y).intertwines n))
  let G := (e Y (n + 1)).comp T
  have hG : (δ Y n).comp (E Y n).toLinearMap = G.toLinearMap :=
    (Q.compactNilradicalTensorCochainEval_d hC hB Y S n).symm
  exact ⟨δ Y n, colinear_of_surjective_precomposition (e Y n)
    (E Y n).surjective (δ Y n) G hG⟩

/-- Exactness at a fixed degree of the rational compact nilradical
multiplicity complex, with the degree-zero kernel convention. -/
def CompactNilradicalTensorMultiplicityExact
    (Y : Representations.{u} Pₖ) (U : Type v) [AddCommGroup U] [Module ℂ U]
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
    (hred : IsLinearlyReductive.{u} B) (Y : Representations.{u} Pₖ) (n : ℕ)
    (hvan : let _ := ((J Y).cohomology n).coaction
      ∀ f : Hom ℂ B U (S ⊗[ℂ] ((J Y).cohomology n).V), f = 0) :
    Q.CompactNilradicalTensorMultiplicityExact hC hB (S := S) Y U n := by
  cases n with
  | zero => exact Q.compactNilradicalTensorCochain_cycle_zero hC hB Y hred hvan
  | succ a => exact Q.compactNilradicalTensorCochain_boundary hC hB Y hred a hvan

end ClassicalFPP.ProperThetaStableParabolic
