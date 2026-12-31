import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneInnerParabolic
import AlgebraicFPP.PlaneCommonLevi
import ClassicalFPP.OrdinaryHalfDensityFromTrace

/-! The half-density of the ordinary parabolic inside the coarse centralizer. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
open LieAlgebra
variable {A B C g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    {P : GKCoordinates A g} [hP : P.Presentation]
    {Lc V : LieSubalgebra ℂ g} {Q : GKCoordinates C Lc} [hQ : Q.Presentation]
    {M : GKCoordinates B V} [hM : M.Presentation]
    (F : NormalizedData P M) (r : C →ₐc[ℂ] B)
local notation "finP" => F.parabolicData.parabolic

namespace InnerFlag

variable {F r}

theorem Compatible.radical {I : RelativeNormalizedInductionData Q M}
    (h : Compatible F r I) (x : g) :
    x ∈ LinearMap.range (Lc.incl.toLinearMap.comp I.radicalEmbedding) ↔
      x ∈ LinearMap.range F.parabolicData.radicalEmbedding ∧ x ∈ Lc := by
  rw [LinearMap.range_comp, I.radical_range,F.parabolicData.radical_range]
  constructor
  · rintro ⟨y, ⟨z,hz, rfl⟩, rfl⟩
    have hp : z.val ∈ (finP).comap Lc.incl := by rw [← h.parabolic]; exact z.property
    let v : finP := ⟨z.val.val,hp⟩
    exact ⟨⟨v,(h.projection z v rfl).symm.trans hz,rfl⟩, z.val.property⟩
  · rintro ⟨⟨x, hx, rfl⟩, hL⟩
    let u : Lc := ⟨x.val,hL⟩
    let z : I.parabolic := ⟨u,by rw [h.parabolic]; exact x.property⟩
    exact ⟨u,⟨z,(h.projection z x rfl).trans hx,rfl⟩,rfl⟩

end InnerFlag
end ClassicalFPP.SectionSeven

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
local notation "G" => ℂ ⊗[ℝ] g
local notation "O" => compactPair P u



namespace IsFlag
open SectionFour SectionSeven SectionSeven.InnerFlag
variable {C : Type} [CommRing C] [HopfAlgebra ℂ C]
  {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {H Y : ℂ ⊗[ℝ] g}
  {Q : GKCoordinates C W} [pQ : Q.Presentation]
  {M : GKCoordinates B V} [pM : M.Presentation]
  {F : NormalizedData P.pairCoordinates M} {D : NormalizedData P.pairCoordinates Q}
  {r : C →ₐc[ℂ] B} (R : IsFlag P u H F) (S : IsFlag P v Y D)
local notation "finP" => F.parabolicData.parabolic
local notation "outP" => D.parabolicData.parabolic

include S in
theorem tangent (hY : complexificationLieEquiv P.theta Y = -Y) :
    W.incl.comp Q.inclusion = D.parabolicData.ambientPair.inclusion := by
  apply LieHom.ext
  intro d
  let z := D.parabolicData.parabolicPair.inclusion d
  have hz : z.val = D.parabolicData.ambientPair.inclusion d :=
    DFunLike.congr_fun D.parabolicData.parabolic_inclusion d
  have hk : z.val ∈ P.k := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨D.parabolicData.compact.tangent d,
      (DFunLike.congr_fun D.parabolicData.compact.inclusion_eq d).symm.trans hz.symm⟩
  have hw : z.val ∈ W := by
    apply (congrArg (fun U : LieSubalgebra ℂ (G) ↦ z.val ∈ U) S.centralizer).mpr
    exact (compact_mem_iff P Y hY hk).mp
      ((congrArg (fun U : LieSubalgebra ℂ (G) ↦ z.val ∈ U) S.parabolic).mp z.property)
  exact (congrArg W.incl (DFunLike.congr_fun D.parabolicData.projection_inclusion d).symm).trans
    ((S.fixed z hw).trans hz)

include R S in
theorem inner_trace (hr : complexificationConjugation g H = H)
    (hp : complexificationLieEquiv P.theta H = -H)
    (hs : complexificationConjugation g Y = Y)
    (hY : complexificationLieEquiv P.theta Y = -Y)
    {I : RelativeNormalizedInductionData Q M}
    (hI : Compatible F r I) (d : AlgebraicGroupLieAlgebra ℂ B) :
    LinearMap.trace ℂ I.radical.V (I.radical.action (I.parabolicPair.inclusion d)) = 0 := by
  let j := W.incl.toLinearMap.comp I.radicalEmbedding
  let U := LinearMap.range j
  let E := LinearEquiv.ofInjective j (Subtype.val_injective.comp I.radical_injective)
  let T := I.radical.action (I.parabolicPair.inclusion d)
  let Z : G := (I.parabolicPair.inclusion d).val.val
  have hZ : complexificationLieEquiv P.theta Z = Z := by
    apply P.complexificationTheta_fixed
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    let k := I.compact.tangent d
    refine ⟨D.parabolicData.compact.tangent k,?_⟩
    exact (DFunLike.congr_fun D.parabolicData.compact.inclusion_eq k).symm.trans
      ((DFunLike.congr_fun (S.tangent hY) k).symm.trans
        (congrArg W.incl ((DFunLike.congr_fun I.compact.inclusion_eq d).symm.trans
          (DFunLike.congr_fun I.parabolic_inclusion d).symm)))
  have hReal (X : G) (hx : X ∈ U) : complexificationConjugation g X ∈ U := by
    obtain ⟨ha,hb⟩ := (hI.radical X).mp hx
    refine (hI.radical _).mpr ⟨?_,?_⟩
    · have hA := eigenspaces_span P H hr hp
      have he := eigenvalues_real P H hr hp
      rw [R.radical,← adjointGradingRadical_eq_positiveAdjointSpace H hA he] at ha ⊢
      exact real_radical H hA he hr X ha
    · rw [S.centralizer] at hb ⊢
      change ⁅Y,X⁆ = 0 at hb
      change ⁅Y,complexificationConjugation g X⁆ = 0
      exact (congrArg (fun a : G ↦ ⁅a,complexificationConjugation g X⁆) hs.symm).trans
        (((complexificationConjugation g).map_lie _ _).symm.trans (by rw [hb,map_zero]))
  have hT (x : U) : ((E.conj T) x).val = ⁅Z,x.val⁆ := by
    have ha := I.radical_action (I.parabolicPair.inclusion d) (E.symm x)
    have he : j (E.symm x) = x.val := congrArg Subtype.val (E.apply_symm_apply x)
    exact (congrArg W.incl ha).trans (congrArg (fun y : G ↦ ⁅Z,y⁆) he)
  have h := P.compact_trace_zero_on_real_subspace U hReal Z hZ (E.conj T) hT
  rw [LinearMap.trace_conj' T E] at h
  exact h

#print axioms inner_trace
end IsFlag
end ClassicalFPP.OrdinaryGrading
