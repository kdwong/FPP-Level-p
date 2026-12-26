import ClassicalFPP.DeterminantIsotypicUntwist
import ClassicalFPP.SectionFourPositiveCharacters
import ClassicalFPP.TangentHopfQuotient

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- The actual noncompact determinant character has zero differential on
every positive compact tangent direction belonging to the original Levi. -/
theorem noncompactDeterminantCharacter_positive_eq_zero
    (Y : AlgebraicGroupLieAlgebra ℂ B)
    (hY : Q.ambientPair.inclusion Y ∈
      (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl) :
    tangentFunctional B Y
      (Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints : B) = 0 := by
  let ι := (Q.compactLieAtLeviGroup C.ambientPoints).inclusion
  have hi : Function.Injective ι := by
    intro X Y h
    have hA : Q.compactInclusion X = Q.compactInclusion Y := by
      apply P.injective_inclusion
      exact (DFunLike.congr_fun Q.ambient_inclusion X).symm.trans
        ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) X).symm.trans
          ((congrArg P.k.incl h).trans
            ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) Y).trans
              (DFunLike.congr_fun Q.ambient_inclusion Y))))
    apply tangentFunctional_injective
    ext b
    obtain ⟨a, rfl⟩ := Q.restriction_surjective b
    exact (LinearMap.congr_fun (Q.compact_differential X) a).symm.trans
      ((congrArg (fun Z ↦ tangentFunctional (ℂ ⊗[ℝ] A₀) Z a) hA).trans
        (LinearMap.congr_fun (Q.compact_differential Y) a))
  let e := LieEquiv.ofInjective ι hi
  letI := Q.noncompactRadicalCoaction C.ambientPoints C.leviPoints
  let ψ : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ ℂ :=
    { toLinearMap := (LinearMap.trace ℂ Q.noncompactRadicalSubspace).comp
        (lieAction (B := B) Q.noncompactRadicalSubspace).toLinearMap
      map_lie' := by
        intro X Y
        change LinearMap.trace ℂ Q.noncompactRadicalSubspace
          (lieAction (B := B) Q.noncompactRadicalSubspace ⁅X, Y⁆) = _
        rw [LieHom.map_lie, LinearMap.trace_lie]
        exact (sub_eq_zero.mpr (mul_comm _ _)).symm }
  have hcartan (T : D.h) : ι (C.tangent T) = (T : P.k) := by
    apply Subtype.ext
    exact (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) _).trans
      ((DFunLike.congr_fun Q.levi_inclusion _).symm.trans (C.tangent_eq T))
  have hq : D.h ≤ ι.range := fun T hT ↦ ⟨C.tangent ⟨T, hT⟩, hcartan ⟨T, hT⟩⟩
  have hy : ι Y ∈ positiveRootSubalgebra D.h D.positiveElement := by
    obtain ⟨X, hX, he⟩ := hY
    have h : X = ι Y := Subtype.ext (he.trans
      (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) Y).symm)
    exact h ▸ hX
  have hz := lieCharacter_positiveIntersection_eq_zero D.h ι.range D.positiveElement
    (ψ.comp e.symm.toLieHom) hq (e Y) hy
  change ψ (e.symm (e Y)) = 0 at hz
  rw [e.symm_apply_apply] at hz
  exact (Q.noncompactDeterminantCharacter_tangent C.ambientPoints C.leviPoints Y).trans hz

/-- Tensoring an original compact Levi type with the determinant of the
noncompact radical preserves its highest vectors and adds precisely the
noncompact shift prescribed in External Theorem 2.3. -/
theorem noncompactDeterminantTwist_highestWeight_iff (τ : LeviCompactType B) (ξ : C.Weight) :
    C.IsLeviHighestWeight
      (characterTwistLeviType (Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints) τ)
      (ξ + C.noncompactShift) ↔ C.IsLeviHighestWeight τ ξ := by
  let χ := Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints
  let a := letI := τ.action; lieAction (B := B) (Fin τ.dim → ℂ)
  let a' := letI := (characterTwistLeviType χ τ).action
    lieAction (B := B) (Fin τ.dim → ℂ)
  have ha (Y : AlgebraicGroupLieAlgebra ℂ B) (v : Fin τ.dim → ℂ) :
      a' Y v = a Y v + tangentFunctional B Y (χ : B) • v := by
    letI := τ.action
    exact differential_twist χ Y v
  have hn (Y : AlgebraicGroupLieAlgebra ℂ B)
      (hY : Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl) (v : Fin τ.dim → ℂ) :
      a' Y v = a Y v := by
    rw [ha, Q.noncompactDeterminantCharacter_positive_eq_zero C Y hY, zero_smul, add_zero]
  constructor
  · rintro ⟨v, hv, hT, hN⟩
    refine ⟨v, hv, ?_, fun Y hY ↦ (hn Y hY v).symm.trans (hN Y hY)⟩
    intro T
    have ht : a' (C.tangent T) v = a (C.tangent T) v + C.noncompactShift T • v :=
      (ha (C.tangent T) v).trans (by rw [Q.noncompactDeterminantCharacter_shift C T])
    exact add_right_cancel (ht.symm.trans ((hT T).trans (add_smul _ _ _)))
  · rintro ⟨v, hv, hT, hN⟩
    exact ⟨v, hv, Q.noncompactDeterminantTwist_cartanWeight C τ ξ v hT,
      fun Y hY ↦ (hn Y hY v).trans (hN Y hY)⟩

end ClassicalFPP.ProperThetaStableParabolic
