import ClassicalFPP.TopNilradicalLeviCocycles
import ClassicalFPP.NilradicalTopMultiplicityEdge

noncomputable section

set_option quotPrecheck false

open WithConv TauCeti.Comodule ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u v

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (X : Representations.{u} Q.ambientPair)
  {U : Type v} [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ B U)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "R" => Q.noncompactRadicalDegree
local notation "L" => (⋀[ℂ]^R T)
local notation "χ" => Q.noncompactDeterminantCharacter hC hB
local notation "dL" => exteriorPowerComodule (Q.transverseRadicalCoaction hB hC) R
local notation "Gr" => Cochain N (L →ₗ[ℂ] X.V) 0
local notation "dGr" => Q.gradedNilradicalCochainCoaction hB X hC 0 R
local notation "cχ" => (letI := c; twist (V := U) (χ))

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a top graded cochain on a determinant vector transfers
the determinant character to the source of the multiplicity map. -/
def topNilradicalDeterminantEvaluation (t : L) :
    (letI := c; letI := dGr; Hom ℂ B U Gr) →ₗ[ℂ]
      (letI := cχ; letI := X.coaction; Hom ℂ B U X.V) := by
  letI := c
  letI := dGr
  letI := X.coaction
  let ev : Gr →ₗ[ℂ] X.V :=
    { toFun := fun z ↦ z 0 t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let build (f : Hom ℂ B U Gr) :
      letI := cχ
      Hom ℂ B U X.V := by
    let e := ev.comp f.toLinearMap
    letI : TauCeti.Comodule ℂ B U := cχ
    refine ⟨e, colinear_of_algebraicPoints hB (c := cχ) (d := X.coaction) e ?_⟩
    intro p v
    let q := toConv p
    letI := c
    have hf : f.toLinearMap (atPoint p c v) = atPoint p (dGr) (f.toLinearMap v) :=
      (atPoint_natural p f.toLinearMap f.map_coact v).symm
    have hco : f (atPoint p c v) 0 t =
        atPoint p X.coaction (f v 0 (atPoint (q⁻¹).ofConv (dL) t)) := by
      have h₁ := congrArg (fun z : Gr ↦ z 0 t) hf
      have h₂ := congrArg (fun z : Gr ↦ z 0 t)
        (cochainComodule_atPoint (Q.compactRadicalComodule hC hB)
          (homComodule (dL) X.coaction hB) hB q 0 (f v))
      have h₃ := homComodule_atPoint (dL) X.coaction hB q (f v 0) t
      have hz : (atPoint (q⁻¹).ofConv (Q.compactRadicalComodule hC hB)) ∘
          (0 : Fin 0 → N) = 0 := Subsingleton.elim _ _
      change (atPoint p (dGr) (f v)) 0 t =
        atPoint p (homComodule (dL) X.coaction hB)
          (f v ((atPoint (q⁻¹).ofConv (Q.compactRadicalComodule hC hB)) ∘
            (0 : Fin 0 → N))) t at h₂
      rw [hz] at h₂
      exact h₁.trans (h₂.trans h₃)
    have ht : p (χ : B) • atPoint (q⁻¹).ofConv (dL) t = t := by
      calc
        _ = atPoint q.ofConv (dL) (atPoint (q⁻¹).ofConv (dL) t) :=
          (Q.transverseRadicalDeterminant_atPoint hC hB p _).symm
        _ = atPoint (q * q⁻¹).ofConv (dL) t := (atPoint_convMul (dL) q q⁻¹ t).symm
        _ = t := by rw [mul_inv_cancel, atPoint_convOne]
    change e (atPoint p (cχ) v) = atPoint p X.coaction (e v)
    rw [twist_atPoint, map_smul]
    let pv := atPoint p X.coaction
    let t' := atPoint (q⁻¹).ofConv (dL) t
    let zv : L →ₗ[ℂ] X.V := f v 0
    change p (χ : B) • f (atPoint p c v) 0 t = pv (zv t)
    calc
      _ = p (χ : B) • pv (zv t') := congrArg (fun x : X.V ↦ p (χ : B) • x) hco
      _ = pv (p (χ : B) • zv t') := (pv.map_smul _ _).symm
      _ = pv (zv (p (χ : B) • t')) := congrArg pv (zv.map_smul _ _).symm
      _ = pv (zv t) := congrArg (fun x : L ↦ pv (zv x)) ht
  letI : TauCeti.Comodule ℂ B U := cχ
  exact
    { toFun := build
      map_add' := fun f g ↦ Hom.ext fun v ↦ by
        letI := c
        change ev (f v + g v) = ev (f v) + ev (g v)
        exact ev.map_add _ _
      map_smul' := fun a f ↦ Hom.ext fun v ↦ by
        letI := c
        change ev (a • f v) = a • ev (f v)
        exact ev.map_smul _ _ }

set_option maxHeartbeats 1550000 in
/-- A nonzero determinant vector detects every top graded multiplicity map. -/
theorem topNilradicalDeterminantEvaluation_injective (t : L) (ht : t ≠ 0) :
    Function.Injective (Q.topNilradicalDeterminantEvaluation hC hB X c t) := by
  letI : FiniteDimensional ℂ L := Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower R)
  have hL : Module.finrank ℂ L = 1 := by
    rw [exteriorPower.finrank_eq, Q.transverseRadical_finrank, Nat.choose_self]
  have ht_top : (ℂ ∙ t : Submodule ℂ L) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton ht).trans hL.symm)
  letI := c
  letI := dGr
  intro f g hfg
  apply Hom.ext
  intro v
  apply AlternatingMap.ext
  intro x
  have hx : x = 0 := Subsingleton.elim _ _
  subst x
  apply LinearMap.ext
  intro w
  have hw : w ∈ (ℂ ∙ t : Submodule ℂ L) := ht_top.symm ▸ Submodule.mem_top
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have h := congrArg (fun a : (letI := cχ; letI := X.coaction; Hom ℂ B U X.V) ↦
    letI := cχ; letI := X.coaction; a v) hfg
  change f v 0 t = g v 0 t at h
  exact ((f v 0).map_smul a t).trans
    ((congrArg (fun z : X.V ↦ a • z) h).trans ((g v 0).map_smul a t).symm)

end ClassicalFPP.ProperThetaStableParabolic
