import ClassicalFPP.SplitSymplecticEndInducedTarget
import ClassicalFPP.MeromorphicOpenAgreement

/-! The end transition deduced from the compact-realization characterization
of normalized induction and the Knapp--Stein intertwining identity. -/

noncomputable section
open Matrix Representation Langlands.RealCoveringGroups
open scoped BigOperators Matrix Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SplitSymplecticEnd

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I C H : Type*} [Fintype I] [LinearOrder I] [Group C]
  [AddCommGroup H] [Module ℂ H]

private local instance endKnappSteinAddCommGroup
    (ι : C →* Matrix.unitaryGroup I ℂ) (ρ : Representation ℂ C H)
    (S : Subrepresentation (coind ι ρ)) : AddCommGroup S.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

/-- The three compact-realization identities for normalized induction.
The parabolic identity uses the inducing differential plus the half trace;
the compact identity is differentiation of the specified source type. -/
structure IsEndNormalizedCompactAction
    (ι : C →* Matrix.unitaryGroup I ℂ) (ρ : Representation ℂ C H)
    (S : Subrepresentation (coind ι ρ)) (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (T : (endCompactSourceRepresentation (Fintype.card I)).IntertwiningMap
      S.toRepresentation) (x : ℂ)
    (Γ : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule) : Prop where
  parabolic : ∀ (Y : endLineStabilizer i) (s : S.toSubmodule),
    endSectionEvaluation ι ρ S (Γ ⟨Y.val, Y.property.1⟩ s) =
      endNormalizedInducingAction i σ x Y (endSectionEvaluation ι ρ S s)
  compact : ∀ (M : Matrix I I ℂ) (w : I → ℂ),
    Γ ⟨compactBlock M, compactBlock_mem_symplectic M⟩ (T w) =
      T (determinantDualAction (Fintype.card I : ℂ) M w)
  covariant : ∀ g B s,
    S.toRepresentation g (Γ (upperRightSymmetricLieMap B) s) =
      Γ (upperRightSymmetricLieMap
        (ClassicalFPP.SectionFour.symmetricCongruence g.val B))
        (S.toRepresentation g s)

/-- A meromorphic Knapp--Stein family, normalized on the source type.
Its scalar on the target is not prescribed. With identical target vectors
on the two compact realizations, its scalar is the negative of the
opposite-target convention in Lemma 3.7. -/
structure EndKnappSteinFamily
    (ι : C →* Matrix.unitaryGroup I ℂ) (ρ : Representation ℂ C H)
    (S : Subrepresentation (coind ι ρ)) (i : I)
    (σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (T : (endCompactSourceRepresentation (Fintype.card I)).IntertwiningMap
      S.toRepresentation)
    (j : (endCompactTargetRepresentation (Fintype.card I)).IntertwiningMap
      S.toRepresentation) where
  action : ℂ → LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule
  normalized : ∀ x, IsEndNormalizedCompactAction ι ρ S i σ T x (action x)
  regular : Set ℂ
  regular_open : IsOpen regular
  zero_regular : (0 : ℂ) ∈ regular
  denominator : ∀ x ∈ regular, x + (Fintype.card I : ℂ) ≠ 0
  scalar : ℂ → ℂ
  meromorphic : MeromorphicOn scalar Set.univ
  operator : ∀ x ∈ regular, ∃ B : S.toSubmodule →ₗ[ℂ] S.toSubmodule,
    (∀ Y, B.comp (action x Y) = (action (-x) Y).comp B) ∧
    B.comp T.toLinearMap = T.toLinearMap ∧
    B.comp j.toLinearMap = scalar x • j.toLinearMap

/-- The coefficient of the Knapp--Stein family follows from the existing
end-action calculation; no transition coefficient is assumed. -/
theorem EndKnappSteinFamily.scalar_eq
    {ι : C →* Matrix.unitaryGroup I ℂ} {ρ : Representation ℂ C H}
    {S : Subrepresentation (coind ι ρ)} {i : I}
    {σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H}
    {T : (endCompactSourceRepresentation (Fintype.card I)).IntertwiningMap
      S.toRepresentation}
    {j : (endCompactTargetRepresentation (Fintype.card I)).IntertwiningMap
      S.toRepresentation}
    (F : EndKnappSteinFamily ι ρ S i σ T j)
    (h : H) (hh : h ≠ 0)
    (hT : (endSectionEvaluation ι ρ S).comp T.toLinearMap = endSourceEvaluation i h)
    (hj : (endSectionEvaluation ι ρ S).comp j.toLinearMap = endSourceEvaluation i h)
    (x : ℂ) (hx : x ∈ F.regular) :
    F.scalar x = ((Fintype.card I : ℂ) - x) / (x + (Fintype.card I : ℂ)) := by
  obtain ⟨B, hB, hBT, hBj⟩ := F.operator x hx
  have hBTv (w : I → ℂ) : B (T w) = T w := LinearMap.congr_fun hBT w
  have hinter (v : I → ℂ) :
      B (endTargetAmbientAction (F.action x) T.toLinearMap v) =
        endTargetAmbientAction (F.action (-x)) T.toLinearMap v := by
    unfold endTargetAmbientAction
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    change B ((F.action x)
      (upperRightSymmetricLieMap (endTargetSymmetricMatrix v a))
      (T (Pi.single a 1))) =
      (F.action (-x)) (upperRightSymmetricLieMap (endTargetSymmetricMatrix v a))
        (T (Pi.single a 1))
    have he := LinearMap.congr_fun
      (hB (upperRightSymmetricLieMap (endTargetSymmetricMatrix v a)))
      (T (Pi.single a 1))
    simpa only [LinearMap.comp_apply, hBTv, upperRightSymmetricLieMap_apply,
      endTargetSymmetricMatrix] using he
  exact symplectic_end_direct_scalar_of_intertwining i σ
    (F.action x) (F.action (-x)) (endSectionEvaluation ι ρ S)
    T.toLinearMap j.toLinearMap x h hh
    (F.normalized (-x)).parabolic (F.normalized (-x)).compact hT hj
    (endTargetAmbientAction_eq_normalized_target ι ρ S i σ (F.action x) T j x h
      (F.normalized x).parabolic (F.normalized x).compact
      (F.normalized x).covariant hT hj)
    B (F.scalar x) hinter hBj (F.denominator x hx)

/-- The scalar relation extends as an identity of meromorphic germs.
The fixed negative identification of the opposite target gives the
factor `(x-card I)/(x+card I)` in Lemma 3.7. -/
theorem EndKnappSteinFamily.meromorphic_transition
    {ι : C →* Matrix.unitaryGroup I ℂ} {ρ : Representation ℂ C H}
    {S : Subrepresentation (coind ι ρ)} {i : I}
    {σ : LieAlgebra.Symplectic.sp {j : I // j ≠ i} ℂ →ₗ⁅ℂ⁆ Module.End ℂ H}
    {T : (endCompactSourceRepresentation (Fintype.card I)).IntertwiningMap
      S.toRepresentation}
    {j : (endCompactTargetRepresentation (Fintype.card I)).IntertwiningMap
      S.toRepresentation}
    (F : EndKnappSteinFamily ι ρ S i σ T j)
    (h : H) (hh : h ≠ 0)
    (hT : (endSectionEvaluation ι ρ S).comp T.toLinearMap = endSourceEvaluation i h)
    (hj : (endSectionEvaluation ι ρ S).comp j.toLinearMap = endSourceEvaluation i h) :
    ∀ z : ℂ,
      (fun x : ℂ ↦ (x + (Fintype.card I : ℂ)) * (-F.scalar x)) =ᶠ[𝓝[≠] z]
        (fun x : ℂ ↦ x - (Fintype.card I : ℂ)) := by
  apply meromorphic_eventuallyEq_of_open_agreement
    ((MeromorphicOn.id.add (MeromorphicOn.const _)).mul F.meromorphic.neg)
    (MeromorphicOn.id.sub (MeromorphicOn.const _))
    F.regular_open ⟨0, F.zero_regular⟩
  intro x hx
  change (x + (Fintype.card I : ℂ)) * (-F.scalar x) = x - (Fintype.card I : ℂ)
  rw [F.scalar_eq h hh hT hj x hx]
  field_simp [F.denominator x hx]
  <;> ring

end ClassicalFPP.SplitSymplecticEnd
