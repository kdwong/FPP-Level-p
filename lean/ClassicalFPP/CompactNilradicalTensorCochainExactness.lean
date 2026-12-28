import ClassicalFPP.CompactNilradicalTensorCochainEvaluation
import ClassicalFPP.PairTensorCohomologyVanishing

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule TauCeti.Comodule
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
  (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))
  {U : Type v} {S : Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [TauCeti.Comodule ℂ B U] [AddCommGroup S] [Module ℂ S]
  [TauCeti.Comodule ℂ B S]

local notation "N" => P.k.comap Q.u.incl
local notation "J" => Q.compactNilradicalComplexAtLevi hC hB Y
local notation "E" => Q.compactNilradicalTensorCochainEval hC hB Y S
local notation "C" => fun n ↦ Cochain N (S ⊗[ℂ] Y.V) n
local notation "ρ" => (LinearMap.lTensorHom S).comp (Y.action.comp Q.compactRadicalCompactIncl).toLinearMap
local notation "b" => (LieAlgebra.ad ℂ N).toLinearMap
local notation "δ" => fun n ↦ differential ρ b n
local notation "H" => fun n ↦ ((J).cohomology n)
local notation "D" => fun n ↦ ((J).d n).lTensor S

private abbrev compactNilradicalTensorCochainCoaction (n : ℕ) :
    TauCeti.Comodule ℂ B (C n) :=
  let _ := Y.coaction
  cochainComodule (V := S ⊗[ℂ] Y.V) (Q.compactRadicalComodule hC hB)
    (tensor ℂ B S Y.V) hB n

local notation "cC" => Q.compactNilradicalTensorCochainCoaction hC hB Y (S := S)

private def compactNilradicalTensorCochainHom (n : ℕ) :
    let _ := ((J).term n).coaction
    let _ := cC n
    Hom ℂ B (S ⊗[ℂ] ((J).term n).V) (C n) := by
  let _ := ((J).term n).coaction
  let _ := cC n
  exact ⟨(E n).toLinearMap,
    Q.compactNilradicalTensorCochainEval_colinear hC hB Y S inferInstance n⟩

local notation "Eₕ" => Q.compactNilradicalTensorCochainHom hC hB Y (S := S)

private theorem compactNilradicalTensorCochain_cycle_lift
    (hred : IsLinearlyReductive.{u} B) (n : ℕ) :
    let _ := ((J).term n).coaction
    let _ := cC n
    ∀ f : Hom ℂ B U (C n), (∀ u, δ n (f u) = 0) →
      ∃ z : Hom ℂ B U (S ⊗[ℂ] ((J).term n).V),
        (Eₕ n).comp z = f ∧ ∀ u, D n (z u) = 0 := by
  dsimp only
  let _ := ((J).term n).coaction
  let _ := cC n
  intro f hf
  obtain ⟨z, hz⟩ := postcompose_surjective hred (Eₕ n) (E n).surjective f
  refine ⟨z, hz, fun u ↦ (E (n + 1)).injective ?_⟩
  have hu : E n (z u) = f u := DFunLike.congr_fun hz u
  calc
    E (n + 1) (D n (z u)) = δ n (E n (z u)) :=
      LinearMap.congr_fun (Q.compactNilradicalTensorCochainEval_d hC hB Y S n) (z u)
    _ = 0 := (congrArg (δ n) hu).trans (hf u)
    _ = E (n + 1) 0 := (E (n + 1)).map_zero.symm

set_option maxHeartbeats 1600000 in
/-- A rational cycle in positive degree in the tensor coefficient complex
has a rational primitive if the corresponding multiplicity in cohomology
vanishes. -/
theorem compactNilradicalTensorCochain_boundary
    (hred : IsLinearlyReductive.{u} B) (n : ℕ) :
    let _ := (H (n + 1)).coaction
    let _ := cC n
    let _ := cC (n + 1)
    (∀ a : Hom ℂ B U (S ⊗[ℂ] (H (n + 1)).V), a = 0) →
    ∀ f : Hom ℂ B U (C (n + 1)), (∀ u, δ (n + 1) (f u) = 0) →
      ∃ g : Hom ℂ B U (C n), ∀ u, δ n (g u) = f u := by
  dsimp only
  let _ := (H (n + 1)).coaction
  let _ := cC n
  let _ := cC (n + 1)
  let _ := ((J).term n).coaction
  let _ := ((J).term (n + 1)).coaction
  let _ := ((J).term (n + 2)).coaction
  intro hvan f hf
  obtain ⟨z, hz, hz'⟩ := Q.compactNilradicalTensorCochain_cycle_lift hC hB Y hred (n + 1) f hf
  obtain ⟨v, hv⟩ := (J).tensorCycle_boundary_of_noCohomologyMap hred n hvan z
    (Hom.ext fun u ↦ hz' u)
  refine ⟨(Eₕ n).comp v, fun u ↦ ?_⟩
  have h₁ : D n (v u) = z u := DFunLike.congr_fun hv u
  have h₂ : E (n + 1) (z u) = f u := DFunLike.congr_fun hz u
  exact (LinearMap.congr_fun (Q.compactNilradicalTensorCochainEval_d hC hB Y S n) (v u)).symm.trans
    ((congrArg (E (n + 1)) h₁).trans h₂)

set_option maxHeartbeats 1300000 in
/-- The corresponding rational multiplicity differential in degree zero
is injective if the degree-zero multiplicity in cohomology vanishes. -/
theorem compactNilradicalTensorCochain_cycle_zero
    (hred : IsLinearlyReductive.{u} B) :
    let _ := (H 0).coaction
    let _ := cC 0
    (∀ a : Hom ℂ B U (S ⊗[ℂ] (H 0).V), a = 0) →
    ∀ f : Hom ℂ B U (C 0), (∀ u, δ 0 (f u) = 0) → f = 0 := by
  dsimp only
  let _ := (H 0).coaction
  let _ := cC 0
  let _ := ((J).term 0).coaction
  let _ := ((J).term 1).coaction
  intro hvan f hf
  obtain ⟨z, hz, hz'⟩ := Q.compactNilradicalTensorCochain_cycle_lift hC hB Y hred 0 f hf
  have hz₀ := (J).tensorCycle_zero_of_noCohomologyMap hred hvan z (Hom.ext fun u ↦ hz' u)
  apply Hom.ext
  intro u
  have hu : E 0 (z u) = f u := DFunLike.congr_fun hz u
  rw [hz₀] at hu
  exact hu.symm.trans ((congrArg (E 0) (show (0 : Hom ℂ B U (S ⊗[ℂ] ((J).term 0).V)) u = 0 from rfl)).trans
    (E 0).map_zero)

end ClassicalFPP.ProperThetaStableParabolic
