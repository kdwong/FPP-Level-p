import ClassicalFPP.FixedEnvelopingLieRestriction
import ClassicalFPP.RightCoinductionInvariantCounit
import ClassicalFPP.CoinducedLowestGrading
import ClassicalFPP.BottomLayerCoinducedKernelGrading
import ClassicalFPP.CompactLeviTangentDimension

noncomputable section

set_option quotPrecheck false
set_option Elab.async false

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

open Representations

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" X => UniversalEnvelopingAlgebra.lift ℂ (Representations.action X)
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hA)
  (P.compactLiePair_adjoint hA)
local notation "R₀" => restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hA)
  (Q.compactLieAtLeviGroup_adjoint hA)
local notation "D" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap
local notation "D₀" => zuckermanDerived (P.compactLiePair_preservesBracket hA)
  (Q.compactLieAtLeviGroup_preservesBracket hA) Q.restriction.toCoalgHom.toLinearMap

omit Q hA hB in
theorem fixedEnveloping_commutes_compact (a : K) (x : P.k) :
    Commute a.val (ι (P.k.incl x)) := by
  obtain ⟨t, ht⟩ : (x : 𝔤) ∈ P.inclusion.range := P.range_eq_fixed.symm ▸ x.property
  rw [show P.k.incl x = P.inclusion t from ht.symm]
  exact (fixedEnveloping_commutes_tangent a t).symm

omit hA hB in
theorem fixedEnveloping_restricts (a : K) :
    (EnvelopingCoaction.comodule Q.ambientPair.adjoint Q.ambient_preservesBracket).coact a.val =
      a.val ⊗ₜ[ℂ] (1 : B) := by
  change EnvelopingCoaction.algebraMap Q.ambientPair.adjoint Q.ambient_preservesBracket a.val = _
  rw [Q.compactPairRestriction.enveloping_adjoint P.preservesBracket Q.ambient_preservesBracket a.val]
  change TensorProduct.map LinearMap.id Q.restriction.toCoalgHom.toLinearMap
    ((EnvelopingCoaction.comodule P.adjoint P.preservesBracket).coact a.val) = _
  rw [a.property, TensorProduct.map_tmul, LinearMap.id_apply]
  change a.val ⊗ₜ[ℂ] Q.restriction 1 = a.val ⊗ₜ[ℂ] (1 : B)
  rw [map_one]

omit Q hB in
/-- The ambient invariant enveloping action retained by compact Lie restriction. -/
abbrev ambientFixedEnvelopingEnd (a : K) : R ⟶ R :=
  restrictLieFixedEnvelopingEnd P.k.incl (P.compactLiePair_inclusion hA)
    (P.compactLiePair_adjoint hA) P.preservesBracket hA a.val a.property
    (fixedEnveloping_commutes_compact a)

/-- The same operator on the compact Lie restriction of the coefficient
with compact Levi group. -/
abbrev coefficientFixedEnvelopingEnd (a : K) : R₀ ⟶ R₀ :=
  restrictLieFixedEnvelopingEnd P.k.incl (Q.compactLieAtLeviGroup_inclusion hA)
    (Q.compactLieAtLeviGroup_adjoint hA) Q.ambient_preservesBracket hB a.val
    (Q.fixedEnveloping_restricts a) (fixedEnveloping_commutes_compact a)

/-- The actual compact Lie comparison carries the ambient invariant action
on right derived Zuckerman induction to the derived coefficient action. -/
theorem zuckermanDerived_compactLieIso_fixedEnveloping (a : K)
    (X : Representations.{u} Q.ambientPair) (n : ℕ) :
    (ambientFixedEnvelopingEnd hA a).app ((D n).obj X) ≫
        (Q.zuckermanDerived_compactLieIso hA hB n).hom.app X =
      (Q.zuckermanDerived_compactLieIso hA hB n).hom.app X ≫
        (D₀ n).map ((Q.coefficientFixedEnvelopingEnd hA hB a).app X) :=
  RationalInduction.zuckermanDerivedLieRestriction_fixedEnveloping P.k
    Q.compactPairRestriction (Q.compactLiePairRestriction hA) rfl hA hB
    P.preservesBracket Q.ambient_preservesBracket
    (P.compactLiePair_adjoint hA) (Q.compactLieAtLeviGroup_adjoint hA)
    (P.compactLiePair_inclusion hA) (Q.compactLieAtLeviGroup_inclusion hA)
    P.adjoint_differential Q.ambient_adjoint_differential
    (P.compactLiePair_preservesBracket hA) a.val a.property (Q.fixedEnveloping_restricts a)
    (fixedEnveloping_commutes_compact a) (Q.compactLieAtLeviGroup_preservesBracket hA) X n

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
  (Z : Representations.{u} Q.leviPair)
  (a : fixedEnvelopingSubalgebra P.adjoint P.preservesBracket)

local notation "L" => Q.normalizedLevi Z
local notation "I" => Q.oppositeInducedPair (L)

private abbrev invariantNormalizedCoefficient : Representations.{u} Q.ambientPair :=
  Q.normalizedCoinduced.{u, u, u} Z

local notation "X" => invariantNormalizedCoefficient Q Z
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic ((L).action.comp Q.oppositeLeviProjection)
local notation "η" => Q.normalizedOppositeToCoinduced Z
local notation "Fₗ" => fixedEnvelopingSubalgebra Q.leviPair.adjoint Q.levi_preservesBracket

set_option maxHeartbeats 1600000 in
private def projectedEnvelopingElement (a : K) : Fₗ := by
  let projection : K →ₐ[ℂ] Fₗ := Q.cohomologicalFixedEnvelopingProjection hA hB hc
  exact projection.toFun a

private def projectedLeviAction (u : Fₗ) : Module.End ℂ Z.V := (ρ Z) u.val

local notation "πZ" => projectedLeviAction Q Z (projectedEnvelopingElement Q hA hB hc a)

include hA hB hc in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the normalized inducing generators in coinduction, the ambient
invariant enveloping action is the projected Levi action. -/
theorem normalizedComparison_fixedEnveloping_generator
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : Q.ambientPair.inclusion t = (Q.grading : 𝔤))
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v) (v : Z.V) :
    (ρ (X)) a.val (linearMap η (j v)) = linearMap η (j (πZ v)) := by
  let _ : TauCeti.Comodule ℂ B (X).V := (X).coaction
  let e : Module.End ℂ (X).V := coactComponent (tangentFunctional B t)
  have he : (X).action (Q.grading : 𝔤) = e := ht ▸ (X).differential t
  let w : (X).V := linearMap η (j v)
  have hw : e w = s • w := by
    rw [← he]
    have h : linearMap η ((I).action (Q.grading : 𝔤) (j v)) =
        (X).action (Q.grading : 𝔤) w :=
      (morphism_intertwines η).1 (Q.grading : 𝔤) (j v)
    rw [Q.normalizedOppositeGenerator_grading Z s hs v, map_smul] at h
    exact h.symm
  have hcomm := Q.fixedEnveloping_commutes_grading hA a
  have hact : e ((ρ (X)) a.val w) = (ρ (X)) a.val (e w) := by
    rw [← he]
    have h := congrArg (fun z ↦ (ρ (X)) z w) hcomm.eq
    simpa only [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply] using h
  have hw' : (ρ (X)) a.val w ∈ Module.End.eigenspace e s := by
    apply Module.End.mem_eigenspace_iff.mpr
    rw [hact, hw, map_smul]
  have hε : Q.normalizedCoinductionCounit Z w = v :=
    (LinearMap.congr_fun (Q.normalizedOppositeToCoinduced_counit Z) (j v)).trans
      (Q.comparisonCounit_generator (L) v)
  have hl := (Q.normalizedCoinduced_lowest_grading Z t ht s hs).2.2 s le_rfl _ hw'
  rw [Q.normalizedCoinductionCounit_cohomologicalProjection Z hA hB hc a w, hε] at hl
  exact hl.symm


local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "M" => Q.compactLieAtLeviGroup hA
local notation "O" => Q.compactOppositeParabolicPair hA hB
local notation "V" => Q.compactOppositeCoefficient hA Z hB
local notation "S" => Q.oppositeInducedCompactSubmodule hA Z
local notation "C" => Q.compactOppositeInducedPair hA Z hB
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hA
local notation "ad" => Q.compactOppositeParabolicPair_adjoint hA hB
local notation "incl" => Q.compactOppositeParabolicPair_inclusion hA hB
local notation "der" => Q.compactLieAtLeviGroup_adjoint_differential hA
local notation "Ind" => RationalInduction.lieInductionFunctor J M O hM ad incl der
local notation "j₀" => compactLieInducedGenerator J (V).action
local notation "f" => Q.compactBottomLayerCoefficientToCoinduced hA Z
local notation "b" => Q.rightCohomologicalInductionBottomLayerMap hA Z hB
local notation "ω" => (Q.coefficientFixedEnvelopingEnd hA hB a).app (X)
local notation "ω₀" => (ambientFixedEnvelopingEnd hA a).app (Q.rightCohomologicalInduction Q.degree Z)
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

private theorem shift_colinear_of_colinear {E : Type u} [AddCommGroup E] [Module ℂ E]
    (d : B) (p : Module.End ℂ E) (c c' : E →ₗ[ℂ] E ⊗[ℂ] B)
    (hc : c.comp p = (p.rTensor B).comp c)
    (hc' : c' = (RationalComodule.shift E d).comp c) :
    c'.comp p = (p.rTensor B).comp c' := by
  let t := RationalComodule.shift E d
  have he : t.comp (p.rTensor B) = (p.rTensor B).comp t := by
    apply TensorProduct.ext'
    intro w₀ y₀
    simp only [t, LinearMap.comp_apply, RationalComodule.shift, LinearMap.rTensor_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul]
  rw [hc']
  exact (LinearMap.comp_assoc _ _ _).trans ((congrArg t.comp hc).trans
    ((LinearMap.comp_assoc _ _ _).symm.trans
      ((congrArg (fun l ↦ l.comp c) he).trans (LinearMap.comp_assoc _ _ _))))

section

set_option allowUnsafeReducibility true in
attribute [local reducible] restrictLieFunctor inflate Langlands.HarishChandra.ofActions

/-- The pullbacks of the Lie action along two Lie homomorphisms keep
the compact action. It therefore suffices to check the intertwining equation
for their composite and the original compact action. -/
private theorem intertwines_restricted_inflation
    {g h ℓ : Type u} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    [LieRing ℓ] [LieAlgebra ℂ ℓ]
    {P₁ : GKCoordinates B g} [P₁.Presentation]
    {P₂ : GKCoordinates B h} [P₂.Presentation]
    {P₃ : GKCoordinates B ℓ} [P₃.Presentation]
    (i : g →ₗ⁅ℂ⁆ h) (hi : i.comp P₁.inclusion = P₂.inclusion)
    (hi' : (i.toLinearMap.rTensor B).comp P₁.adjoint.coact = P₂.adjoint.coact.comp i.toLinearMap)
    (k : h →ₗ⁅ℂ⁆ ℓ) (hk : k.comp P₂.inclusion = P₃.inclusion)
    (hk' : (k.toLinearMap.rTensor B).comp P₂.adjoint.coact = P₃.adjoint.coact.comp k.toLinearMap)
    (W : Representations.{u} P₃) (p : Module.End ℂ W.V)
    (hl : ∀ x v, p (W.action (k (i x)) v) = W.action (k (i x)) (p v))
    (hp : W.coact.comp p = (p.rTensor B).comp W.coact) :
    let Y := (restrictLieFunctor (P := P₂) (Q := P₁) i hi hi').obj
      (inflate (P := P₂) (Q := P₃) k hk hk' W)
    Y.Intertwines Y p := by
  refine ⟨hl, ?_⟩
  rw [restrictLieFunctor_coact, inflate_coact]
  exact hp

set_option maxHeartbeats 650000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
private theorem compactOppositeCoefficient_intertwines_of_colinear
    (p : Module.End ℂ Z.V) (hcol : Z.coact.comp p = (p.rTensor B).comp Z.coact) :
    (V).Intertwines (V) p := by
  have hact (t : AlgebraicGroupLieAlgebra ℂ B) (v : Z.V) :
      p (Z.action (Q.leviPair.inclusion t) v) = Z.action (Q.leviPair.inclusion t) (p v) := by
    letI := Z.coaction
    let F : Hom ℂ B Z.V Z.V := ⟨p, hcol.symm⟩
    have h := (RationalComodule.differential_natural t F v).symm
    rw [← LinearMap.congr_fun (Z.differential t) v,
      ← LinearMap.congr_fun (Z.differential t) (F v)] at h
    exact h
  refine intertwines_restricted_inflation (P₁ := O) (P₂ := Q.oppositePair) (P₃ := Q.leviPair)
    (compactIntersectionIncl (P := P) Q.oppositeParabolic)
    (Q.compactOppositeParabolicPair_intoOpposite_inclusion hA hB)
    (Q.compactOppositeParabolicPair_intoOpposite_adjoint hA hB)
    Q.oppositeLeviProjection Q.opposite_projection_inclusion
    Q.oppositeLeviProjection_rational (L) p ?_ ?_
  · intro x v
    let y := compactIntersectionIncl (P := P) Q.oppositeParabolic x
    let z := Q.oppositeLeviProjection y
    let w : P.k := ⟨(z : 𝔤), Q.oppositeLeviProjection_mem_compact y x.val.property⟩
    have hw : w ∈ (Q.compactLeviTangent hA).toSubmodule := by
      rw [Q.compactLeviTangent_toSubmodule hA]
      exact z.property
    obtain ⟨t, ht⟩ := hw
    have hz : Q.leviPair.inclusion t = z := by
      apply Subtype.ext
      exact (DFunLike.congr_fun Q.levi_inclusion t).trans
        ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hA) t).symm.trans
          (congrArg Subtype.val ht))
    change p (Q.leviDeterminantTwist Z.action z v) =
      Q.leviDeterminantTwist Z.action z (p v)
    rw [Q.leviDeterminantTwist_apply, Q.leviDeterminantTwist_apply, map_add, map_smul,
      ← hz, hact]
  · exact shift_colinear_of_colinear Q.determinantCharacter p Z.coact (L).coact hcol
      (Q.normalizedLevi_coact Z)

include hA hB hc in
set_option maxHeartbeats 500000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projected operator intertwines the compact opposite-parabolic
coefficient. The Levi projection of a compact opposite-parabolic
element is a tangent vector of the compact Levi. -/
def compactOppositeCoefficient_projectedEnd (a : K) : V ⟶ V := by
  let u : Fₗ := projectedEnvelopingElement Q hA hB hc a
  let p : Module.End ℂ Z.V := projectedLeviAction Q Z u
  have hcol : Z.coact.comp p = (p.rTensor B).comp Z.coact :=
    fixedEnveloping_action_colinear Q.levi_preservesBracket hB u.val u.property Z
  exact ofMap («X» := V) (Y := V) p
    (Q.compactOppositeCoefficient_intertwines_of_colinear hA hB Z p hcol)

end

local notation "p" => Q.compactOppositeCoefficient_projectedEnd hA hB hc Z a
local notation "E" => Q.rightCohomologicalInduction_compactLieIso hA hB Q.degree Z

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- The bottom-layer coefficient map, expressed using the canonical
compact induction on its source, intertwines the compact induction of
the projected operator with the ambient coefficient action. -/
theorem compactBottomLayerCoefficient_fixedEnveloping
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : Q.ambientPair.inclusion t = (Q.grading : 𝔤))
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v)
    (e : C ≅ (S).asGK)
    (he : ∀ (c : U P.k) (v : (L).V), (S).inclusion (linearMap e.hom (c • j₀ v)) =
      Umap P.k.incl c • j v) :
    (Ind).map p ≫ e.hom ≫ f = e.hom ≫ f ≫ ω := by
  apply RationalInduction.pairInduced_hom_ext J M O V hM ad incl der ((R₀).obj X)
  intro v
  have hgen (z : Z.V) : linearMap (e.hom ≫ f) (j₀ z) = linearMap η (j z) := by
    change linearMap η ((S).inclusion (linearMap e.hom (j₀ z))) = _
    exact congrArg (linearMap η) (by simpa only [one_smul, map_one] using he 1 z)
  change linearMap (e.hom ≫ f) (linearMap ((Ind).map p) (j₀ v)) =
    (ρ (X)) a.val (linearMap (e.hom ≫ f) (j₀ v))
  rw [RationalInduction.lieInduction_map_generator J M O hM ad incl der]
  change linearMap (e.hom ≫ f) (j₀ (πZ v)) =
    (ρ (X)) a.val (linearMap (e.hom ≫ f) (j₀ v))
  rw [hgen, hgen]
  exact (Q.normalizedComparison_fixedEnveloping_generator hA hB hc Z a t ht s hs v).symm

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the canonical right bottom-layer map in the induction degree,
the ambient invariant action is transported from the induced compact
opposite-parabolic action of the relative projection. -/
theorem rightBottomLayer_fixedEnveloping
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : Q.ambientPair.inclusion t = (Q.grading : 𝔤))
    (s : ℂ) (hs : ∀ v, (L).action Q.gradingInLevi v = s • v)
    (e : C ≅ (S).asGK)
    (he : ∀ (c : U P.k) (v : (L).V), (S).inclusion (linearMap e.hom (c • j₀ v)) =
      Umap P.k.incl c • j v) :
    (D₀ Q.degree).map ((Ind).map p) ≫ (D₀ Q.degree).map e.hom ≫ b =
      (D₀ Q.degree).map e.hom ≫ b ≫ ω₀ := by
  have hI : ω₀ ≫ (E).hom = (E).hom ≫ (D₀ Q.degree).map ω :=
    Q.zuckermanDerived_compactLieIso_fixedEnveloping hA hB a X Q.degree
  have hI' : (E).inv ≫ ω₀ = (D₀ Q.degree).map ω ≫ (E).inv := by
    apply (cancel_mono (E).hom).mp
    rw [Category.assoc, hI, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hF := congrArg (D₀ Q.degree).map
    (Q.compactBottomLayerCoefficient_fixedEnveloping hA hB hc Z a t ht s hs e he)
  simp only [(D₀ Q.degree).map_comp ((Ind).map p) (e.hom ≫ f),
    (D₀ Q.degree).map_comp e.hom f,
    (D₀ Q.degree).map_comp e.hom (f ≫ ω),
    (D₀ Q.degree).map_comp f ω] at hF
  change (D₀ Q.degree).map ((Ind).map p) ≫ (D₀ Q.degree).map e.hom ≫
      (D₀ Q.degree).map f ≫ (E).inv =
    (D₀ Q.degree).map e.hom ≫ (D₀ Q.degree).map f ≫ (E).inv ≫ ω₀
  rw [hI']
  simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ (E).inv) hF

end ClassicalFPP.ProperThetaStableParabolic
