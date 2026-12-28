import ClassicalFPP.LieCochainPair
import ClassicalFPP.CompactRestrictionFunctor
import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.ParabolicDeterminantDifferential
import ClassicalFPP.ParabolicCompactDegree

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.LieCochain Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "i" => Q.u.incl
local notation "j" => Q.l.incl
local notation "c" => Q.radicalCoaction
local notation "adj" => Q.ambientPair.adjoint

private abbrev leviRadicalAction : Q.l →ₗ⁅ℂ⁆ Module.End ℂ Q.u :=
  Q.radicalAction.comp (LieSubalgebra.inclusion Q.levi_le_parabolic)

local notation "a" => leviRadicalAction Q

private theorem leviRadicalAction_coe (x : Q.l) (y : Q.u) : i (a x y) = ⁅j x, i y⁆ :=
  Q.radical_lie (LieSubalgebra.inclusion Q.levi_le_parabolic x) y

private theorem radical_atPoint_inclusion (p : B →ₐ[ℂ] ℂ) (y : Q.u) :
    atPoint p adj (i y) = i (atPoint p c y) :=
  atPoint_natural p (i).toLinearMap Q.radical_adjoint y

private theorem ambient_atPoint_bracket (p : B →ₐ[ℂ] ℂ) (x y : 𝔤) :
    atPoint p adj ⁅x, y⁆ = ⁅atPoint p adj x, atPoint p adj y⁆ :=
  by simpa only [atPointLieEquiv_apply] using (atPointLieEquiv p adj Q.ambient_preservesBracket).map_lie x y

private theorem leviRadicalAction_atPoint (p : B →ₐ[ℂ] ℂ) (x : Q.l) (y : Q.u) :
    a (atPoint p Q.leviPair.adjoint x) (atPoint p c y) = atPoint p c (a x y) := by
  apply Subtype.ext
  change i (a (atPoint p Q.leviPair.adjoint x) (atPoint p c y)) = i (atPoint p c (a x y))
  rw [← radical_atPoint_inclusion, leviRadicalAction_coe, leviRadicalAction_coe,
    ambient_atPoint_bracket, radical_atPoint_inclusion]
  have h : atPoint p adj (j x) = j (atPoint p Q.leviPair.adjoint x) :=
    atPoint_natural p (j).toLinearMap Q.levi_adjoint x
  rw [h]

/-- The nilradical with the adjoint action of the Levi pair. -/
abbrev radicalLeviModule : Representations.{u} Q.leviPair :=
  Representations.ofCoefficients (ModuleCat.of ℂ Q.u) (a)
    (c) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro D
      let _ := c
      change a (Q.leviPair.inclusion D) = coactComponent (tangentFunctional B D)
      rw [Q.coactComponent_tangent_radical]
      change Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic (Q.leviPair.inclusion D)) =
        Q.radicalAction (Q.parabolicPair.inclusion D)
      congr 1
      apply Subtype.ext
      exact DFunLike.congr_fun (Q.levi_inclusion.trans Q.parabolic_inclusion.symm) D
    · let _ := Q.leviPair.adjoint
      let _ := c
      let _ := tensor ℂ B Q.l Q.u
      let F := TensorProduct.lift (a).toLinearMap
      refine ⟨⟨F, ?_⟩, rfl⟩
      apply colinear_of_algebraicPoints hB
      intro p z
      have h : F.comp (atPoint p (tensor ℂ B Q.l Q.u)) = (atPoint p c).comp F := by
        apply TensorProduct.ext'
        intro x y
        simp only [LinearMap.comp_apply, atPoint_tensor p Q.leviPair.adjoint c, F,
          TensorProduct.lift.tmul, LieHom.coe_toLinearMap]
        exact leviRadicalAction_atPoint Q p x y
      exact LinearMap.congr_fun h z

local notation "W" => radicalLeviModule Q hB

@[simp] theorem radicalLeviModule_coaction : (W).coaction = Q.radicalCoaction :=
  (inferInstance : Q.leviPair.Presentation).action_injective (Representations.action_coaction (W))

private local instance radicalLeviFinite : FiniteDimensional ℂ (W).V :=
  inferInstanceAs (FiniteDimensional ℂ Q.u)

/-- Restriction of an ambient module to the same Levi pair. -/
abbrev leviRestriction (X : Representations.{u} Q.ambientPair) : Representations.{u} Q.leviPair :=
  (Representations.restrictLieFunctor j Q.levi_inclusion Q.levi_adjoint).obj X

@[simp] theorem leviRestriction_coaction (X : Representations.{u} Q.ambientPair) :
    (Q.leviRestriction X).coaction = X.coaction :=
  Representations.inflate_coaction j Q.levi_inclusion Q.levi_adjoint X

variable (X : Representations.{u} Q.ambientPair)

local notation "Y" => Q.leviRestriction X
local notation "ρ" => (X.action.comp i).toLinearMap
local notation "b" => (LieAlgebra.ad ℂ Q.u).toLinearMap

private theorem ambient_action_bracket (x y : 𝔤) (v : X.V) :
    X.action x (X.action y v) = X.action ⁅x, y⁆ v + X.action y (X.action x v) := by
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, sub_add_cancel]

set_option backward.isDefEq.respectTransparency false in
/-- The Chevalley–Eilenberg complex of the parabolic nilradical with
ambient coefficients, with its action of the Levi pair. -/
def nilradicalComplexAtLevi : Representations.Cochain.{u} Q.leviPair := by
  refine cochainPairComplex hB W Y ρ b (fun (y z : Q.u) ↦ (lie_skew z y).symm)
    ?_ (fun (y z t : Q.u) ↦ leibniz_lie y z t) ?_ ?_ ?_ ?_
  · intro y₀ z₀ v
    let y : Q.u := y₀
    let z : Q.u := z₀
    change X.action (i y) (X.action (i z) v) =
      X.action (i ⁅(y : Q.u), (z : Q.u)⁆) v + X.action (i z) (X.action (i y) v)
    rw [LieHom.map_lie]
    exact ambient_action_bracket Q X (i y) (i z) v
  · intro x y v
    change X.action (j x) (X.action (i y) v) =
      X.action (i (a x y)) v + X.action (i y) (X.action (j x) v)
    rw [leviRadicalAction_coe]
    exact ambient_action_bracket Q X (j x) (i y) v
  · intro x y₀ z₀
    let y : Q.u := y₀
    let z : Q.u := z₀
    apply Subtype.ext
    change i (a x ⁅(y : Q.u), (z : Q.u)⁆) = i (⁅a x y, (z : Q.u)⁆ + ⁅(y : Q.u), a x z⁆)
    rw [map_add, LieHom.map_lie, LieHom.map_lie, leviRadicalAction_coe, LieHom.map_lie,
      leviRadicalAction_coe, leviRadicalAction_coe]
    exact leibniz_lie (j x) (i y) (i z)
  · intro p y v
    rw [leviRestriction_coaction, radicalLeviModule_coaction]
    change atPoint p X.coaction (X.action (i y) v) =
      X.action (i (atPoint p c y)) (atPoint p X.coaction v)
    rw [X.atPoint_action, radical_atPoint_inclusion]
  · intro p y₀ z₀
    let y : Q.u := y₀
    let z : Q.u := z₀
    rw [radicalLeviModule_coaction]
    apply Subtype.ext
    change i (atPoint p c ⁅(y : Q.u), (z : Q.u)⁆) = i ⁅atPoint p c y, atPoint p c z⁆
    rw [← radical_atPoint_inclusion, LieHom.map_lie, LieHom.map_lie, ambient_atPoint_bracket,
      radical_atPoint_inclusion, radical_atPoint_inclusion]

/-- Evaluation of the degree-`n` term as alternating nilradical cochains. -/
def nilradicalCochainEval (n : ℕ) :
    ((Q.nilradicalComplexAtLevi hB X).term n).V ≃ₗ[ℂ] Cochain Q.u X.V n :=
  cochainPairEval hB W Y n

/-- Evaluation identifies the differential with the ordinary nilradical coboundary. -/
theorem nilradicalCochainEval_d (n : ℕ) (z : ((Q.nilradicalComplexAtLevi hB X).term n).V) :
    Q.nilradicalCochainEval hB X (n + 1) ((Q.nilradicalComplexAtLevi hB X).d n z) =
      differential ρ b n (Q.nilradicalCochainEval hB X n z) :=
  LinearEquiv.apply_symm_apply _ _

/-- The Levi module on nilradical cohomology of an ambient joint module. -/
def nilradicalCohomology (X : Representations.{u} P.pairCoordinates) (n : ℕ) :
    Representations.{u} Q.leviPair :=
  (Q.nilradicalComplexAtLevi hB (Representations.restrictCompact Q.compactPairRestriction X)).cohomology n

/-- The degree used to recover the Levi datum attached to lowest compact types. -/
abbrev noncompactRadicalDegree : ℕ := Module.finrank ℂ Q.noncompactRadicalSubspace

end ClassicalFPP.ProperThetaStableParabolic
