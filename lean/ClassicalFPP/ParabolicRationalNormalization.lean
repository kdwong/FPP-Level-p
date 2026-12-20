import ClassicalFPP.PairCharacterTwist
import ClassicalFPP.ParabolicInflation
import ClassicalFPP.ParabolicDeterminantDifferential
import ClassicalFPP.RationalTrace

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule Langlands.RealCoveringGroups

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

private theorem radicalAction_covariant (x : Q.q) (v : Q.u) :
    Q.radicalCoaction.coact (Q.radicalAction x v) =
      (TensorProduct.lift Q.radicalAction.toLinearMap).rTensor B
        (tensorCombine (Q.parabolicPair.adjoint.coact x ⊗ₜ[ℂ] Q.radicalCoaction.coact v)) := by
  let i := Q.u.incl.toLinearMap
  let j := Q.q.incl.toLinearMap
  let A := TensorProduct.lift Q.radicalAction.toLinearMap
  let T := TensorProduct.lift (LieAlgebra.ad ℂ 𝔤).toLinearMap
  let δ := Q.ambientPair.adjoint.coact
  have hi (w : Q.u) : i.rTensor B (Q.radicalCoaction.coact w) = δ (i w) :=
    LinearMap.congr_fun Q.radical_adjoint w
  have hj : j.rTensor B (Q.parabolicPair.adjoint.coact x) = δ (j x) :=
    LinearMap.congr_fun Q.parabolic_adjoint x
  have hA : i.comp A = T.comp (TensorProduct.map j i) := by
    apply TensorProduct.ext'
    exact Q.radical_lie
  apply Module.Flat.rTensor_preserves_injective_linearMap i Subtype.val_injective
  rw [hi, show i (Q.radicalAction x v) = ⁅j x, i v⁆ from Q.radical_lie x v,
    Q.ambient_preservesBracket, ← LinearMap.rTensor_comp_apply, hA, LinearMap.rTensor_comp_apply]
  have e := LinearMap.congr_fun (tensorCombine_natural (C := B) j i)
    (Q.parabolicPair.adjoint.coact x ⊗ₜ[ℂ] Q.radicalCoaction.coact v)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at e
  change (TensorProduct.map j i).rTensor B
    (tensorCombine (Q.parabolicPair.adjoint.coact x ⊗ₜ[ℂ] Q.radicalCoaction.coact v)) =
      tensorCombine (j.rTensor B (Q.parabolicPair.adjoint.coact x) ⊗ₜ[ℂ]
        i.rTensor B (Q.radicalCoaction.coact v)) at e
  rw [hj, hi] at e
  rw [e]

private abbrev leviInParabolic : Q.l →ₗ⁅ℂ⁆ Q.q :=
  LieSubalgebra.inclusion Q.levi_le_parabolic

/-- The infinitesimal character of the determinant of the nilradical. -/
abbrev determinantTrace : Q.l →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ Q.u).comp (Q.radicalAction.toLinearMap.comp Q.leviInParabolic.toLinearMap)

theorem determinantTrace_rational (x : Q.l) :
    Q.determinantTrace.rTensor B (Q.leviPair.adjoint.coact x) =
      Q.determinantTrace x ⊗ₜ[ℂ] (1 : B) := by
  let _ := Q.parabolicPair.adjoint
  let _ := Q.radicalCoaction
  let j := Q.leviInParabolic.toLinearMap
  let t := (LinearMap.trace ℂ Q.u).comp Q.radicalAction.toLinearMap
  have hL : (j.rTensor B).comp Q.leviPair.adjoint.coact =
      Q.parabolicPair.adjoint.coact.comp j :=
    coact_inclusion _ _ Q.ambientPair.adjoint.coact j Q.q.incl.toLinearMap Subtype.val_injective
      Q.levi_adjoint Q.parabolic_adjoint
  change (t.comp j).rTensor B (Q.leviPair.adjoint.coact x) = t (j x) ⊗ₜ[ℂ] (1 : B)
  have h := LinearMap.congr_fun hL x
  change j.rTensor B (Q.leviPair.adjoint.coact x) = Q.parabolicPair.adjoint.coact (j x) at h
  rw [LinearMap.rTensor_comp_apply, h]
  exact RationalComodule.trace_rational Q.radicalAction.toLinearMap Q.radicalAction_covariant (j x)

theorem determinantTrace_tangent (D : AlgebraicGroupLieAlgebra ℂ B) :
    Q.determinantTrace (Q.leviPair.inclusion D) = tangentFunctional B D Q.determinantCharacter := by
  rw [Q.tangent_determinantCharacter]
  have h : Q.leviInParabolic (Q.leviPair.inclusion D) = Q.parabolicPair.inclusion D := by
    apply Subtype.ext
    exact DFunLike.congr_fun (Q.levi_inclusion.trans Q.parabolic_inclusion.symm) D
  change LinearMap.trace ℂ Q.u (Q.radicalAction (Q.leviInParabolic (Q.leviPair.inclusion D))) = _
  rw [h]

/-- The rational Levi module twisted by the determinant of the nilradical. -/
def normalizedLevi (Z : PairModule.{v} Q.leviPair) : PairModule.{v} Q.leviPair :=
  Z.twistCharacter ⟨Q.determinantCharacter, Q.determinantCharacter_groupLike⟩
    (Q.leviDeterminantTwist Z.action) Q.determinantTrace
    (Q.leviDeterminantTwist_apply Z.action) Q.determinantTrace_rational Q.determinantTrace_tangent

/-- Inflation of the determinant-twisted module to the parabolic. -/
abbrev normalizedParabolic (Z : PairModule.{v} Q.leviPair) : PairModule.{v} Q.parabolicPair :=
  Q.inflateParabolic (Q.normalizedLevi Z)

theorem normalizedParabolic_isNormalizedInflation (Z : PairModule.{v} Q.leviPair) :
    Q.IsNormalizedInflation Z (Q.normalizedParabolic Z) := by
  refine ⟨LinearEquiv.refl ℂ Z.V, ?_, ?_⟩
  · intro Y v
    change Q.leviDeterminantTwist Z.action (Q.projection Y) v =
      Z.action (Q.projection Y) v + LinearMap.trace ℂ Q.u (Q.radicalAction Y) • v
    rw [Q.leviDeterminantTwist_apply, Q.trace_radicalAction_eq_trace_levi Y]
  · ext v
    rfl

end ClassicalFPP.ProperThetaStableParabolic

