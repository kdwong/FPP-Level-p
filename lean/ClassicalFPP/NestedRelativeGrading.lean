import ClassicalFPP.NestedRelativeRightVanishing
import ClassicalFPP.CompactQuotientHighestWeight
import ClassicalFPP.RightCohomologicalSubquotientCharacter
import ClassicalFPP.RationalCoinducedInfinitesimalCharacter
import ClassicalFPP.BottomLayerGradingScalar
import ClassicalFPP.SectionSixShift
import ClassicalFPP.NestedParabolicDeterminants
import ClassicalFPP.CompactHighestGrading
import ClassicalFPP.CompactChamberHalfSum
import ClassicalFPP.CorestrictionTensor

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open TauCeti.Comodule
open scoped TensorProduct BigOperators

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation] {D : CompactWeightData P}
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  (C₁ : BottomLayerCartan D Q₁) (C₂ : BottomLayerCartan D Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inclU" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "R" => N.relative
local notation "Hcompact" => C₂.compactGrading

private theorem envelopingGenerator_mem_center {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    (x : g) (hx : ∀ y : g, ⁅y, x⁆ = 0) :
    (inclU x : U g) ∈ Subalgebra.center ℂ (U g) := by
  rw [Subalgebra.mem_center_iff]
  intro w
  induction w using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» y =>
    apply sub_eq_zero.mp
    rw [← LieRing.of_associative_ring_bracket, ← (inclU : g →ₗ⁅ℂ⁆ U g).map_lie, hx, map_zero]
  | algebraMap c => exact Algebra.commutes c _
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

include C₂ in
private theorem outerEnvelopingCenter_fixed
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₂)]
    (z : Subalgebra.center ℂ (U Q₂.l)) :
    (EnvelopingCoaction.comodule Q₂.leviPair.adjoint Q₂.levi_preservesBracket).coact z.val =
      z.val ⊗ₜ[ℂ] (1 : B₂) := by
  apply coaction_eq_tmul_one_of_tangent_zero C₂.leviPoints C₂.leviConnected
  intro t
  have h := EnvelopingCoaction.differential_adjoint Q₂.leviPair.adjoint Q₂.levi_preservesBracket
    t (Q₂.leviPair.inclusion t) (Q₂.levi_adjoint_differential t) z.val
  change LinearMap.tensorComponent (tangentFunctional B₂ t)
    ((EnvelopingCoaction.comodule Q₂.leviPair.adjoint Q₂.levi_preservesBracket).coact z.val) = _ at h
  rw [h, Subalgebra.mem_center_iff.mp z.property (inclU (Q₂.leviPair.inclusion t)), sub_self]

/-- A central element of the ambient Lie algebra lying in the parabolic
acts on coinduction by its scalar on the inducing module. -/
private theorem central_action_on_coinduction {g V : Type u}
    [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
    (q : LieSubalgebra ℂ g) (d : q →ₗ⁅ℂ⁆ Module.End ℂ V) (p : q)
    (hc : inclU (p : g) ∈ Subalgebra.center ℂ (U g))
    (s : ℂ) (hs : ∀ v, d p v = s • v) (F : envelopingCoinduced q d) :
    EnvelopingCoinduction.action q d (p : g) F = s • F := by
  let _ : Module (U q) V := Module.compHom V (ρ d).toRingHom
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro b
  change U g at b
  change F (b * inclU (p : g)) = F (b * algebraMap ℂ (U g) s)
  have hb := EnvelopingCoinduction.eval_mul q d F (inclU p) b
  rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply] at hb
  have hs' := EnvelopingCoinduction.eval_mul q d F (algebraMap ℂ (U q) s) b
  rw [(TauCeti.UniversalEnvelopingAlgebra.map ℂ q.incl).commutes, (ρ d).commutes] at hs'
  have hcomm : b * inclU (p : g) = inclU (p : g) * b := Subalgebra.mem_center_iff.mp hc b
  rw [hcomm, ← Algebra.commutes]
  exact hb.trans ((hs _).trans hs'.symm)

set_option maxHeartbeats 1600000 in
/-- The coarse grading acts on the relative right cohomology by the
value of the fine highest weight at that grading. The relative
determinant contributes zero because the grading is central in the
coarse Levi. -/
theorem relativeRightInduction_gradingInOuterLevi
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₂)]
    (Z : Representations.{u} Q₁.leviPair)
    (lam : Module.Dual ℂ Q₁.C.h) (hχ : Q₁.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B₁) (ξ : C₁.Weight) (hτ : C₁.IsLeviHighestWeight τ ξ)
    (hocc : τ.Occurs Z.coaction) (n : ℕ)
    (x : (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z).V) :
    (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z).action Q₂.gradingInLevi x =
      (ξ Hcompact) • x := by
  let y := LieSubalgebra.inclusion Q₁.cartan_le_levi (C₁.includeCompact Hcompact)
  have hy : (y : 𝔤) = (Q₂.gradingInLevi : 𝔤) :=
    (C₁.include_eq Hcompact).trans ((C₂.include_eq Hcompact).symm.trans (congrArg Subtype.val C₂.grading_eq))
  have hbr (v : Q₁.l) : ⁅v, y⁆ = 0 := by
    apply Subtype.ext
    change ⁅(v : 𝔤), (y : 𝔤)⁆ = 0
    rw [hy, ← lie_skew]
    exact neg_eq_zero.mpr (Q₂.grading_centralizes_levi (LieSubalgebra.inclusion N.levi_le v))
  let z₁ : Subalgebra.center ℂ (U Q₁.l) := ⟨inclU y, envelopingGenerator_mem_center y hbr⟩
  have hcentral : ∃ c : ℂ, ∀ v : Z.V, (ρ Z.action) z₁.val v = c • v := by
    obtain ⟨_, _, hc⟩ := hχ
    exact ⟨_, hc z₁⟩
  obtain ⟨s, hs₀⟩ := hcentral
  have hs (v : Z.V) : Z.action y v = s • v := by
    simpa only [z₁, UniversalEnvelopingAlgebra.lift_ι_apply] using hs₀ v
  have hLeviWeight := C₁.exists_leviWeightVector_of_occurs Z τ ξ hτ hocc
  obtain ⟨v, hv, hweight⟩ := hLeviWeight
  have hv' : Z.action y v = ξ Hcompact • v := hweight Hcompact
  have hcoef (v' : Z.V) : Z.action y v' = ξ Hcompact • v' := by
    have hs' := hs v
    rw [hv'] at hs'
    have h₀ : ξ Hcompact - s = 0 := (smul_eq_zero.mp (show (ξ Hcompact - s) • v = 0 by
      rw [sub_smul, hs', sub_self])).resolve_right hv
    exact (hs v').trans (congrArg (fun a : ℂ ↦ a • v') (sub_eq_zero.mp h₀).symm)
  let hₚ : Q₂.gradingInLevi ∈ (R).parabolic := by
    rw [N.parabolic_eq]
    change (Q₂.gradingInLevi : 𝔤) ∈ Q₁.q
    rw [← hy]
    exact Q₁.levi_le_parabolic y.property
  let p : (R).parabolic := ⟨Q₂.gradingInLevi, hₚ⟩
  have hproj : (R).projection p = y := by
    refine (N.projection_eq p).trans ((congrArg Q₁.projection ?_).trans (Q₁.projection_levis y))
    exact Subtype.ext hy.symm
  have hrad : (R).radical.action p = 0 := by
    apply LinearMap.ext
    intro w
    apply (R).radical_injective
    rw [(R).radical_action, LinearMap.zero_apply, map_zero]
    apply Subtype.ext
    change ⁅(Q₂.gradingInLevi : 𝔤), ((R).radicalEmbedding w : 𝔤)⁆ = 0
    exact Q₂.grading_centralizes_levi ((R).radicalEmbedding w)
  let Zp := (R).normalizedInflationFunctor.obj Z
  have hp (w : Zp.V) : Zp.action p w = ξ Hcompact • w := by
    let I := (restrictLieFunctor (R).projection (R).projection_inclusion (R).projection_adjoint).obj Z
    refine (pairCharacterTwist_action (R).determinant I p w).trans ?_
    have hdet : (R).determinant.differential p = 0 := by
      change ((1 : ℕ) : ℂ) * LinearMap.trace ℂ (R).radical.V ((R).radical.action p) = 0
      rw [hrad, map_zero, mul_zero]
    let w' : I.V := w
    have hz : (R).determinant.differential p • w' = (0 : I.V) :=
      (congrArg (fun c : ℂ ↦ c • w') hdet).trans (zero_smul ℂ w')
    exact (congrArg (fun z : I.V ↦ I.action p w' + z) hz).trans
      ((add_zero _).trans ((congrArg (fun z : Q₁.l ↦ Z.action z w) hproj).trans (hcoef w)))
  let Zc := (R).normalizedCoinductionFunctor.obj Z
  let a := RationalCoinduction.toEnveloping (R).parabolic Zp (R).ambient_bracket
  let z₂ : Subalgebra.center ℂ (U Q₂.l) := ⟨inclU Q₂.gradingInLevi, Q₂.gradingInLevi_mem_center⟩
  have hcoind (w : Zc.V) : Zc.action Q₂.gradingInLevi w = ξ Hcompact • w := by
    apply RationalCoinduction.toEnveloping_injective (R).parabolic Zp (R).ambient_bracket
    have he := RationalAdjunction.coefficientMap_enveloping Zp (R).ambient_bracket
      (EnvelopingCoinduction.action (R).parabolic Zp.action)
      (EnvelopingCoinduction.counit (R).parabolic Zp.action) (inclU Q₂.gradingInLevi) w
    simp only [UniversalEnvelopingAlgebra.lift_ι_apply] at he
    change a (Zc.action Q₂.gradingInLevi w) =
      EnvelopingCoinduction.action (R).parabolic Zp.action Q₂.gradingInLevi (a w) at he
    exact he.trans ((central_action_on_coinduction (R).parabolic Zp.action p z₂.property
      (ξ Hcompact) hp (a w)).trans (map_smul a (ξ Hcompact) w).symm)
  have hs' := zuckermanDerived_envelopingCentral_scalar (R).compact Q₂.levi_preservesBracket
    (R).ambient_bracket (outerEnvelopingCenter_fixed C₂) Zc z₂ (ξ Hcompact) (by
      intro w
      simpa only [z₂, UniversalEnvelopingAlgebra.lift_ι_apply] using hcoind w) n x
  simp only [z₂, UniversalEnvelopingAlgebra.lift_ι_apply] at hs'
  exact hs'

/-- At the coarse grading the fine and coarse noncompact determinant
shifts agree. The fine bracket has image in the coarse noncompact
radical, so the two traces agree by cyclicity. -/
theorem noncompactShift_eq_on_outerGrading
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule)) :
    C₁.noncompactShift Hcompact = C₂.noncompactShift Hcompact := by
  let V₁ := Q₁.noncompactRadicalSubspace
  let V₂ := Q₂.noncompactRadicalSubspace
  letI := Q₁.noncompactRadicalCoaction C₁.ambientPoints C₁.leviPoints
  letI := Q₂.noncompactRadicalCoaction C₂.ambientPoints C₂.leviPoints
  let a₁ := RationalComodule.lieAction (B := B₁) V₁ (C₁.tangent Hcompact)
  let a₂ := RationalComodule.lieAction (B := B₂) V₂ (C₂.tangent Hcompact)
  let j₁ : V₁ →ₗ[ℂ] 𝔤 := Q₁.u.incl.toLinearMap.comp V₁.subtype
  let j₂ : V₂ →ₗ[ℂ] 𝔤 := Q₂.u.incl.toLinearMap.comp V₂.subtype
  have hj₁ : Function.Injective j₁ := Subtype.val_injective.comp Subtype.val_injective
  have hj₂ : Function.Injective j₂ := Subtype.val_injective.comp Subtype.val_injective
  have ht : ((Hcompact : P.k) : 𝔤) = (Q₂.gradingInLevi : 𝔤) :=
    (C₂.include_eq Hcompact).symm.trans (congrArg Subtype.val C₂.grading_eq)
  have ha₁ (v : V₁) : j₁ (a₁ v) = ⁅(Q₂.gradingInLevi : 𝔤), j₁ v⁆ := by
    change (((a₁ v : V₁) : Q₁.u) : 𝔤) = _
    rw [SectionSix.noncompact_lieAction_bracket, C₁.tangent_eq, ht]
    rfl
  have ha₂ (v : V₂) : j₂ (a₂ v) = ⁅(Q₂.gradingInLevi : 𝔤), j₂ v⁆ := by
    change (((a₂ v : V₂) : Q₂.u) : 𝔤) = _
    rw [SectionSix.noncompact_lieAction_bracket, C₂.tangent_eq, ht]
    rfl
  let i : V₂ →ₗ[ℂ] V₁ := ((LieSubalgebra.inclusion hu).toLinearMap.comp V₂.subtype).codRestrict
    V₁ (fun v ↦ v.property)
  have hi (v : V₂) : j₁ (i v) = j₂ v := rfl
  have hm (v : V₁) : j₁ (a₁ v) ∈ Q₂.u := by
    have hmem : j₁ v ∈ Q₁.u.toSubmodule := (v.val : Q₁.u).property
    rw [hsum] at hmem
    obtain ⟨b, hb, c, hc, hv⟩ := Submodule.mem_sup.mp hmem
    have hc₀ : ⁅(Q₂.gradingInLevi : 𝔤), c⁆ = 0 := Q₂.grading_centralizes_levi ⟨c, hc.2⟩
    have hd : ⁅(Q₂.gradingInLevi : 𝔤), b + c⁆ = ⁅(Q₂.gradingInLevi : 𝔤), b⁆ := by
      exact (lie_add (Q₂.gradingInLevi : 𝔤) b c).trans (by rw [hc₀, add_zero])
    rw [ha₁, ← hv, hd]
    let p := LieSubalgebra.inclusion Q₂.levi_le_parabolic Q₂.gradingInLevi
    let u : Q₂.u := ⟨b, hb⟩
    change ⁅(p : 𝔤), (u : 𝔤)⁆ ∈ Q₂.u
    rw [← Q₂.radical_lie p u]
    exact (Q₂.radicalAction p u).property
  let a : V₁ →ₗ[ℂ] V₂ :=
    ((j₁.comp a₁).codRestrict Q₂.u.toSubmodule hm).codRestrict V₂ (fun v ↦ (a₁ v).property)
  have hj (v : V₁) : j₂ (a v) = j₁ (a₁ v) := rfl
  have e₁ : a₁ = i.comp a := by
    refine LinearMap.ext fun v ↦ ?_
    apply hj₁
    exact ((hi (a v)).trans (hj v)).symm
  have e₂ : a₂ = a.comp i := by
    refine LinearMap.ext fun v ↦ ?_
    apply hj₂
    change j₂ (a₂ v) = j₂ (a (i v))
    rw [ha₂, hj, ha₁, hi]
  change LinearMap.trace ℂ V₁ a₁ = LinearMap.trace ℂ V₂ a₂
  rw [e₁, e₂]
  exact LinearMap.trace_comp_comm' a i

local notation "jR" => Q₂.l.incl.toLinearMap.comp (R).radicalEmbedding
local notation "θ" => complexificationLieEquiv P.theta

/-- The actual noncompact fine radical is the sum of the coarse and
relative noncompact radical summands. -/
def relativeNoncompactRadicalSum
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule)) :
    (Q₂.noncompactRadicalSubspace × N.relativeNoncompactRadicalCoefficient) ≃ₗ[ℂ]
      Q₁.noncompactRadicalSubspace := by
  let V₁ := Q₁.noncompactRadicalSubspace
  let V₂ := Q₂.noncompactRadicalSubspace
  let V₀ := N.relativeNoncompactRadicalCoefficient
  let e := N.radicalSum hu hsum
  let j : V₂ × V₀ →ₗ[ℂ] Q₂.u × (R).radical.V := LinearMap.prodMap V₂.subtype V₀.subtype
  let f := (e.toLinearMap.comp j).codRestrict V₁ (fun v ↦ by
    change (e (v.1.val, v.2.val) : 𝔤) ∈ P.p
    rw [N.radicalSum_apply]
    exact P.p.add_mem v.1.property v.2.property)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hxy : j x = j y := e.injective (congrArg (fun z : V₁ ↦ z.val) h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (Subtype.ext (congrArg Prod.snd hxy))
  · intro x
    obtain ⟨⟨a, v⟩, he⟩ := e.surjective x.val
    have hsplit : (a : 𝔤) + jR v = (x.val : 𝔤) :=
      (N.radicalSum_apply hu hsum a v).symm.trans (congrArg Subtype.val he)
    have hneg : ((a : 𝔤) + θ (a : 𝔤)) + (jR v + θ (jR v)) = 0 := calc
      _ = ((a : 𝔤) + jR v) + θ ((a : 𝔤) + jR v) := by rw [map_add]; abel
      _ = 0 := by
        have hx : θ (x.val : 𝔤) = -(x.val : 𝔤) := P.complexificationTheta_neg x.property
        rw [hsplit, hx, add_neg_cancel]
    have ha : (a : 𝔤) + θ (a : 𝔤) ∈ Q₂.u :=
      Q₂.u.add_mem a.property (SectionSix.parabolic_complexTheta_radical Q₂ a.property)
    have hv : jR v + θ (jR v) ∈ Q₂.l :=
      Q₂.l.add_mem ((R).radicalEmbedding v).property
        (SectionSix.parabolic_complexTheta_levi Q₂ ((R).radicalEmbedding v).property)
    have ha' : (a : 𝔤) + θ (a : 𝔤) ∈ Q₂.l := by
      rw [eq_neg_of_add_eq_zero_left hneg]
      exact Q₂.l.neg_mem hv
    have ha₀ : (a : 𝔤) + θ (a : 𝔤) = 0 :=
      Submodule.disjoint_def.mp (parabolic_radical_levi_disjoint Q₂) _ ha ha'
    have hv₀ : jR v + θ (jR v) = 0 := by rwa [ha₀, zero_add] at hneg
    have haP : (a : 𝔤) ∈ P.p := noncompact_of_complexificationTheta_neg (P := P) (calc
      θ (a : 𝔤) = -(a : 𝔤) + ((a : 𝔤) + θ (a : 𝔤)) := by abel
      _ = _ := by rw [ha₀, add_zero])
    have hvP : jR v ∈ P.p := noncompact_of_complexificationTheta_neg (P := P) (calc
      θ (jR v) = -(jR v) + (jR v + θ (jR v)) := by abel
      _ = _ := by rw [hv₀, add_zero])
    exact ⟨(⟨a, haP⟩, ⟨v, hvP⟩), Subtype.ext he⟩

@[simp] theorem relativeNoncompactRadicalSum_apply
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (a : Q₂.noncompactRadicalSubspace) (v : N.relativeNoncompactRadicalCoefficient) :
    ((N.relativeNoncompactRadicalSum hu hsum (a, v)).val : 𝔤) = (a.val : 𝔤) + jR v.val := rfl

/-- On the common compact Cartan the fine noncompact shift is the sum
of the outer noncompact shift and the actual relative noncompact trace. -/
theorem noncompactShift_eq_outer_add_relative
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (T : D.h) :
    C₁.noncompactShift T = C₂.noncompactShift T + LinearMap.trace ℂ _
      (N.relativeNoncompactRadicalAction C₂.ambientPoints C₂.leviPoints (C₁.tangent T)) := by
  let V₁ := Q₁.noncompactRadicalSubspace
  let V₂ := Q₂.noncompactRadicalSubspace
  let V₀ := N.relativeNoncompactRadicalCoefficient
  letI := Q₁.noncompactRadicalCoaction C₁.ambientPoints C₁.leviPoints
  letI := Q₂.noncompactRadicalCoaction C₂.ambientPoints C₂.leviPoints
  let a₁ := RationalComodule.lieAction (B := B₁) V₁ (C₁.tangent T)
  let a₂ := RationalComodule.lieAction (B := B₂) V₂ (C₂.tangent T)
  let a₀ := N.relativeNoncompactRadicalAction C₂.ambientPoints C₂.leviPoints (C₁.tangent T)
  let e := N.relativeNoncompactRadicalSum hu hsum
  have ht : (((R).parabolicPair.inclusion (C₁.tangent T) : Q₂.l) : 𝔤) = ((T : P.k) : 𝔤) := by
    calc
      _ = Q₂.l.incl ((R).ambientPair.inclusion (C₁.tangent T)) :=
        congrArg Q₂.l.incl (DFunLike.congr_fun (R).parabolic_inclusion (C₁.tangent T))
      _ = Q₁.ambientPair.inclusion (C₁.tangent T) := N.relativeAmbient_inclusion_to_ambient _
      _ = (Q₁.leviPair.inclusion (C₁.tangent T) : 𝔤) :=
        (DFunLike.congr_fun Q₁.levi_inclusion (C₁.tangent T)).symm
      _ = _ := C₁.tangent_eq T
  have h₁ (x : V₁) : ((a₁ x).val : 𝔤) = ⁅((T : P.k) : 𝔤), (x.val : 𝔤)⁆ := by
    rw [SectionSix.noncompact_lieAction_bracket, C₁.tangent_eq]
  have h₂ (x : V₂) : ((a₂ x).val : 𝔤) = ⁅((T : P.k) : 𝔤), (x.val : 𝔤)⁆ := by
    rw [SectionSix.noncompact_lieAction_bracket, C₂.tangent_eq]
  have h₀ (x : V₀) : jR (a₀ x).val = ⁅((T : P.k) : 𝔤), jR x.val⁆ := by
    change Q₂.l.incl ((R).radicalEmbedding ((R).radical.action ((R).parabolicPair.inclusion (C₁.tangent T)) x.val)) = _
    rw [(R).radical_action, LieHom.map_lie]
    exact congrArg (fun z : 𝔤 ↦ ⁅z, jR x.val⁆) ht
  have he : e.conj (LinearMap.prodMap a₂ a₀) = a₁ := by
    apply LinearMap.ext
    intro y
    have h (p : V₂ × V₀) : e (LinearMap.prodMap a₂ a₀ p) = a₁ (e p) := by
      obtain ⟨x, v⟩ := p
      apply Subtype.ext
      apply Subtype.ext
      change ((e (a₂ x, a₀ v)).val : 𝔤) = ((a₁ (e (x, v))).val : 𝔤)
      rw [h₁]
      simp only [e, N.relativeNoncompactRadicalSum_apply, h₂, h₀]
      exact (lie_add ((T : P.k) : 𝔤) (x.val : 𝔤) (jR v.val)).symm
    exact (h (e.symm y)).trans (congrArg a₁ (e.apply_symm_apply y))
  change LinearMap.trace ℂ V₁ a₁ = LinearMap.trace ℂ V₂ a₂ + LinearMap.trace ℂ V₀ a₀
  rw [← he, LinearMap.trace_conj', LinearMap.trace_prodMap']

/-- For a common shifted weight, the prescribed coarse weight at the
fine grading is bounded above by the maximum grading weight of an
occurring compact type in the intermediate subquotient. -/
theorem relativeSubquotient_weightEvaluation_bound
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (Z : Representations.{u} Q₁.leviPair) (L : Representations.{u} Q₂.leviPair) (n : ℕ)
    (hL : Representations.IsSubquotient L (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z))
    (μ ξ₁ ξ₂ : D.h →ₗ[ℂ] ℂ)
    (hshift₁ : μ = ξ₁ + C₁.noncompactShift) (hshift₂ : μ = ξ₂ + C₂.noncompactShift)
    (hs : ∀ v, Z.action Q₁.gradingInLevi v = ξ₁ C₁.compactGrading • v)
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (m : ℝ)
    (hσw : letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
      let A := RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) (C₁.tangent C₁.compactGrading)
      (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧ ∀ z : ℂ, m < z.re → A.eigenspace z = ⊥) :
    (ξ₂ C₁.compactGrading).re ≤ m := by
  let T := C₁.compactGrading
  let t := C₁.tangent T
  let a₀ := N.relativeNoncompactRadicalAction C₂.ambientPoints C₂.leviPoints t
  have hb := N.relativeSubquotient_noncompact_grading_bound C₂.ambientPoints
    C₁.leviPoints C₂.leviPoints C₁.levi_isLinearlyReductive C₂.levi_isLinearlyReductive
    Z t C₁.levi_inclusion_tangent_compactGrading (ξ₁ T) hs n L hL σ hσ m hσw
  have hEq := LinearMap.congr_fun (hshift₁.symm.trans hshift₂) T
  change ξ₁ T + C₁.noncompactShift T = ξ₂ T + C₂.noncompactShift T at hEq
  rw [N.noncompactShift_eq_outer_add_relative C₁ C₂ hu hsum T] at hEq
  have he : (ξ₁ T + LinearMap.trace ℂ _ a₀) + C₂.noncompactShift T = ξ₂ T + C₂.noncompactShift T := calc
    _ = ξ₁ T + (C₂.noncompactShift T + LinearMap.trace ℂ _ a₀) := by abel
    _ = _ := hEq
  change (ξ₁ T + LinearMap.trace ℂ _ a₀).re ≤ m at hb
  rwa [add_right_cancel he] at hb

private theorem relativeCompact_tangent_ambient (x : AlgebraicGroupLieAlgebra ℂ B₁) :
    Q₂.ambientPair.inclusion ((R).compact.tangent x) = Q₁.ambientPair.inclusion x := by
  exact (DFunLike.congr_fun Q₂.levi_inclusion ((R).compact.tangent x)).symm.trans
    ((congrArg Q₂.l.incl (DFunLike.congr_fun (R).compact.inclusion_eq x).symm).trans
      (N.relativeAmbient_inclusion_to_ambient x))

private theorem relativeCompact_tangent_commonCartan (T : D.h) :
    (R).compact.tangent (C₁.tangent T) = C₂.tangent T := by
  apply outerLevi_inclusion_injective (Q₂ := Q₂)
  apply Subtype.ext
  calc
    _ = Q₂.ambientPair.inclusion ((R).compact.tangent (C₁.tangent T)) :=
      DFunLike.congr_fun Q₂.levi_inclusion ((R).compact.tangent (C₁.tangent T))
    _ = Q₁.ambientPair.inclusion (C₁.tangent T) := N.relativeCompact_tangent_ambient _
    _ = ((T : P.k) : 𝔤) := (DFunLike.congr_fun Q₁.levi_inclusion (C₁.tangent T)).symm.trans (C₁.tangent_eq T)
    _ = _ := (C₂.tangent_eq T).symm

/-- The differentiated restricted action is the original action at the
image of a fine compact tangent vector. -/
theorem relativeCompactType_lieAction_tangent (σ : LeviCompactType B₂) (x : AlgebraicGroupLieAlgebra ℂ B₁) :
    let V := Fin σ.dim → ℂ
    (letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
     RationalComodule.lieAction (B := B₁) V x) =
      (letI := σ.action; RationalComodule.lieAction (B := B₂) V ((R).compact.tangent x)) := by
  apply LinearMap.ext
  intro v
  simp only [RationalComodule.lieAction_apply]
  rw [corestrict_coactComponent, ← (R).compact.tangent_eq x]

/-- Differentiating the restricted outer compact type at the fine compact
Cartan tangent gives the original outer action at the same Cartan element. -/
theorem relativeCompactType_lieAction_commonCartan (σ : LeviCompactType B₂) (T : D.h) :
    let V := Fin σ.dim → ℂ
    (letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
     RationalComodule.lieAction (B := B₁) V (C₁.tangent T)) =
      (letI := σ.action; RationalComodule.lieAction (B := B₂) V (C₂.tangent T)) := by
  simpa only [N.relativeCompact_tangent_commonCartan C₁ C₂ T] using
    N.relativeCompactType_lieAction_tangent σ (C₁.tangent T)

private theorem exists_relativeCompact_tangent_of_gradingCentralizer
    (x : AlgebraicGroupLieAlgebra ℂ B₂) (hx : ⁅C₂.tangent C₁.compactGrading, x⁆ = 0) :
    ∃ y : AlgebraicGroupLieAlgebra ℂ B₁, (R).compact.tangent y = x := by
  let X : P.k := C₂.compactLeviLieEquiv x
  have hX : (X : 𝔤) = Q₂.ambientPair.inclusion x := C₂.compactLeviLieEquiv_ambient x
  have hG : Q₂.ambientPair.inclusion (C₂.tangent C₁.compactGrading) = (Q₁.grading : 𝔤) := by
    exact (DFunLike.congr_fun Q₂.levi_inclusion (C₂.tangent C₁.compactGrading)).symm.trans
      ((C₂.tangent_eq C₁.compactGrading).trans
        ((C₁.include_eq C₁.compactGrading).symm.trans (congrArg Subtype.val C₁.grading_eq)))
  have hl : (X : 𝔤) ∈ Q₁.l := Q₁.mem_levi_iff_grading_lie_eq_zero.mpr (by
    rw [hX, ← hG, ← Q₂.ambientPair.inclusion.map_lie, hx, map_zero])
  let X₀ : Q₁.l.comap P.k.incl := ⟨X, hl⟩
  let y := C₁.compactLeviLieEquiv.symm X₀
  refine ⟨y, ?_⟩
  apply outerLevi_inclusion_injective (Q₂ := Q₂)
  apply Subtype.ext
  have hy : Q₁.ambientPair.inclusion y = (X : 𝔤) := by
    rw [← C₁.compactLeviLieEquiv_ambient]
    exact congrArg (fun z : Q₁.l.comap P.k.incl ↦ ((z : P.k) : 𝔤))
      (C₁.compactLeviLieEquiv.apply_symm_apply X₀)
  exact (DFunLike.congr_fun Q₂.levi_inclusion ((R).compact.tangent y)).trans
    ((N.relativeCompact_tangent_ambient y).trans
      (hy.trans (hX.trans (DFunLike.congr_fun Q₂.levi_inclusion x).symm)))

/-- The common compact Cartan element viewed in the outer Levi Cartan. -/
def compactCartanElementInOuterLevi (T : D.h) : Q₂.leviCartan :=
  ⟨⟨C₂.includeCompact T, Q₂.cartan_le_levi (C₂.includeCompact T).property⟩,
    (C₂.includeCompact T).property⟩

/-- An occurring outer compact type contributes a single restricted
compact weight to the relative support identity in all common Cartan
directions. Its real value in a weakly dominant direction is bounded by
the highest weight. -/
theorem relativeSubquotient_commonCartan_weight_support
    (Z : Representations.{u} Q₁.leviPair) (L : Representations.{u} Q₂.leviPair) (n : ℕ)
    (hL : Representations.IsSubquotient L (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (ζ : C₂.Weight) (hζ : C₂.IsLeviHighestWeight σ ζ)
    {A : Type*} (H : A → D.h) (a₀ : A) (h₀ : H a₀ = C₁.compactGrading)
    (s : A → ℂ) (hs : ∀ a v, Z.action (Q₁.leviPair.inclusion (C₁.tangent (H a))) v = s a • v) :
    ∃ (ι : Type u) (fι : Fintype ι)
      (b : Module.Basis ι ℂ (N.relativeCompactTangentQuotient C₂.leviPoints))
      (w : D.h → ι → ℂ) (S : Set.powersetCard ι n) (χ : A → ℂ) (v : Fin σ.dim → ℂ)
      (word : List (A → ℂ)),
      letI := fι
      letI : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
      (∀ T i, N.relativeCompactTangentQuotientGrading C₂.leviPoints (C₁.tangent T) (b i) =
        w T i • b i) ∧ (∀ i, (w (H a₀) i).re ≠ 0) ∧ v ≠ 0 ∧
        (letI := σ.action; ∀ a,
          RationalComodule.lieAction (B := B₂) (Fin σ.dim → ℂ) (C₂.tangent (H a)) v = χ a • v) ∧
        (∀ a, (∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 (H a)).re ≤ 0) →
          (χ a).re ≤ (ζ (H a)).re) ∧
        (∀ a, N.PreservesRelativeGradingSigns (compactCartanElementInOuterLevi C₂ (H a) : Q₂.l) → ∀ i,
          (0 < (w (H a₀) i).re → 0 ≤ (w (H a) i).re) ∧ ((w (H a₀) i).re < 0 → (w (H a) i).re ≤ 0)) ∧
        (∀ T, (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < (w (H a₀) i).re), w T i) =
          LinearMap.trace ℂ _ (N.relativeCompactRadicalAction C₂.leviPoints (C₁.tangent T))) ∧
        (∀ β ∈ word, (β a₀).re < 0) ∧
        (∀ a, N.PreservesRelativeGradingSigns (compactCartanElementInOuterLevi C₂ (H a) : Q₂.l) →
          ∀ β ∈ word, (β a).re ≤ 0) ∧ (∀ a,
          (∑ i ∈ S.val, w (H a) i) + χ a = s a +
            (R).determinant.differential ((R).parabolicPair.inclusion (C₁.tangent (H a))) -
            (word.map fun β ↦ β a).sum) ∧
        (word = [] → N.HasRelativeCompactCoefficient C₁.leviPoints C₂.leviPoints Z σ
          (b.exteriorPower n S) v) ∧
        ∀ ε, 0 ≤ ε → N.HasRelativeGradingGap ε →
          (∀ i, ε ≤ (w (H a₀) i).re ∨ (w (H a₀) i).re ≤ -ε) ∧
          ∀ β ∈ word, (β a₀).re ≤ -ε := by
  let T : D.h → Q₂.leviCartan := compactCartanElementInOuterLevi C₂
  have hT (a : D.h) : (T a : Q₂.l) = (R).ambientPair.inclusion (C₁.tangent a) := by
    apply Subtype.ext
    exact (C₂.include_eq a).trans ((C₁.tangent_eq a).symm.trans
      ((DFunLike.congr_fun Q₁.levi_inclusion (C₁.tangent a)).trans
        (N.relativeAmbient_inclusion_to_ambient (C₁.tangent a)).symm))
  have ht : Q₁.leviPair.inclusion (C₁.tangent (H a₀)) = Q₁.gradingInLevi := by
    simpa only [h₀] using C₁.levi_inclusion_tangent_compactGrading
  have hCartanBasis := C₂.exists_leviCompactType_CartanEigenbasis σ ζ hζ
  obtain ⟨J, c, z, hc, hz⟩ := hCartanBasis
  have hc' : letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
      ∀ a j, RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) (C₁.tangent (H a)) (c j) = z (H a) j • c j := by
    intro a j
    change (letI := corestrictRationalComodule (R).compact.coordinate.toCoalgHom σ.action
      RationalComodule.lieAction (B := B₁) (Fin σ.dim → ℂ) (C₁.tangent (H a))) (c j) = z (H a) j • c j
    rw [N.relativeCompactType_lieAction_commonCartan C₁ C₂ σ (H a)]
    exact hc (H a) j
  have hjointSupport :=
    N.relativeSubquotient_compact_CartanWeight_support
    C₂.ambientPoints C₁.leviPoints C₂.leviPoints C₁.levi_isLinearlyReductive C₂.levi_isLinearlyReductive
    Z C₁.tangent T hT H a₀ ht s hs n L hL σ hσ c (fun a k ↦ z (H a) k) hc'
  obtain ⟨ι, fι, b, w, S, j, word, hb, hzero, hsign, htrace, hneg, hword, he, hcoef, hgap⟩ := hjointSupport
  refine ⟨ι, fι, b, w, S, fun a ↦ z (H a) j, c j, word.map (fun α a ↦ α (T (H a))),
    hb, hzero, c.ne_zero j, fun a ↦ hc (H a) j, fun a hd ↦ hz (H a) hd j,
    fun a ↦ hsign (H a), htrace, ?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hβ
    exact hneg α hα
  · intro a ha β hβ
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hβ
    exact hword (H a) ha α hα
  · intro a
    simpa only [List.map_map, Function.comp_def] using he a
  · intro hnil
    apply hcoef
    cases word with
    | nil => rfl
    | cons a l => simp at hnil
  · intro ε hε hG
    obtain ⟨hw, hword⟩ := hgap ε hε hG
    refine ⟨hw, fun β hβ ↦ ?_⟩
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hβ
    exact hword α hα

/-- The finite adjoint spectra give a common positive lower bound for
the nonzero fine degrees of the outer Levi algebra and the compact roots. -/
theorem exists_relativeGradingGap :
    ∃ ε : ℝ, 0 < ε ∧ N.HasRelativeGradingGap ε ∧
      ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 →
        (α.1 C₁.compactGrading).re = 0 ∨ (α.1 C₁.compactGrading).re ≤ -ε := by
  classical
  let A := LieAlgebra.ad ℂ Q₂.l (nestedRelativeGrading N : Q₂.l)
  let f := A.finite_hasEigenvalue.toFinset
  let F := (f.image fun z : ℂ ↦ |z.re|).filter (fun r : ℝ ↦ 0 < r)
  let K := ((Finset.univ : Finset D.h.root).image
    fun α ↦ |(α.1 C₁.compactGrading).re|).filter (fun r : ℝ ↦ 0 < r)
  let S := insert (1 : ℝ) (F ∪ K)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε := S.min' hS
  have hε : 0 < ε := by
    rcases Finset.mem_insert.mp (Finset.min'_mem S hS) with h | h
    · have h' : ε = 1 := h
      rw [h']
      exact zero_lt_one
    · rcases Finset.mem_union.mp h with hF | hK
      · exact (Finset.mem_filter.mp hF).2
      · exact (Finset.mem_filter.mp hK).2
  refine ⟨ε, hε, ?_, ?_⟩
  · intro x hx z hz
    by_cases hr : z.re = 0
    · exact Or.inl hr
    · have hf : z ∈ f := by
        rw [show f = A.finite_hasEigenvalue.toFinset from rfl, Set.Finite.mem_toFinset]
        exact Module.End.hasEigenvalue_iff.mpr
          ((Submodule.ne_bot_iff _).mpr ⟨x, Module.End.mem_eigenspace_iff.mpr hz, hx⟩)
      have hF : |z.re| ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ hf, abs_pos.mpr hr⟩
      have he : ε ≤ |z.re| := Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_union_left K hF))
      by_cases hp : 0 ≤ z.re
      · exact Or.inr (Or.inl (by simpa only [abs_of_nonneg hp] using he))
      · right
        right
        rw [abs_of_neg (lt_of_not_ge hp)] at he
        linarith
  · intro α hα
    by_cases hr : (α.1 C₁.compactGrading).re = 0
    · exact Or.inl hr
    · have hK : |(α.1 C₁.compactGrading).re| ∈ K := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ α), abs_pos.mpr hr⟩
      have he : ε ≤ |(α.1 C₁.compactGrading).re| :=
        Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_union_right F hK))
      have hn := lt_of_le_of_ne (C₁.compactRoot_grading_nonpositive α hα) hr
      rw [abs_of_neg hn] at he
      exact Or.inr (by linarith)

/-- Every occurring outer compact highest weight either attains the
fine grading bound or exceeds it by at least the common gap. -/
theorem relativeSubquotient_highestWeight_grading_gap
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (Z : Representations.{u} Q₁.leviPair) (L : Representations.{u} Q₂.leviPair) (n : ℕ)
    (hL : Representations.IsSubquotient L (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (ζ : C₂.Weight) (hζ : C₂.IsLeviHighestWeight σ ζ)
    (μ ξ₁ ξ₂ : C₂.Weight) (hshift₁ : μ = ξ₁ + C₁.noncompactShift)
    (hshift₂ : μ = ξ₂ + C₂.noncompactShift)
    (hs : ∀ y, Z.action Q₁.gradingInLevi y = ξ₁ C₁.compactGrading • y)
    (ε : ℝ) (hε : 0 < ε) (hgap : N.HasRelativeGradingGap ε)
    (hroots : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 →
      (α.1 C₁.compactGrading).re = 0 ∨ (α.1 C₁.compactGrading).re ≤ -ε) :
    (ζ C₁.compactGrading).re - (ξ₂ C₁.compactGrading).re = 0 ∨
      ε ≤ (ζ C₁.compactGrading).re - (ξ₂ C₁.compactGrading).re := by
  classical
  let G := C₁.compactGrading
  let t := C₁.tangent G
  have ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi :=
    C₁.levi_inclusion_tangent_compactGrading
  have hweightGapSupport :=
    N.relativeSubquotient_commonCartan_weight_support C₁ C₂ Z L n hL σ hσ ζ hζ
      (fun _ : Unit ↦ G) () rfl (fun _ ↦ ξ₁ G) (fun _ y ↦ ht.symm ▸ hs y)
  obtain ⟨ι, fι, b, w, S, χ, v, word, _, _, hv, he, _, _, htrace, _, _, hsupport, _, hG⟩ := hweightGapSupport
  letI := fι
  obtain ⟨hw, hword⟩ := hG ε hε.le hgap
  have hc := C₂.leviCompactType_grading_gap σ ζ hζ G ε hε.le hroots (χ ()) v hv (he ())
  let p := ξ₁ G + (R).determinant.differential ((R).parabolicPair.inclusion t)
  have h := relativeWeight_support_grading_gap ε hε (w G) hw S.val (χ ()) p (ζ G).re
    hc word (fun b ↦ b ()) hword (hsupport ())
  have htr : (∑ i, max 0 (w G i).re) =
      (LinearMap.trace ℂ _ (N.relativeCompactRadicalAction C₂.leviPoints t)).re := by
    have hh := congrArg Complex.re (htrace G)
    rw [Complex.re_sum, Finset.sum_filter] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < (w G i).re
    · rw [if_pos hi, max_eq_right hi.le]
    · rw [if_neg hi, max_eq_left (le_of_not_gt hi)]
  have hshift := LinearMap.congr_fun (hshift₁.symm.trans hshift₂) G
  change ξ₁ G + C₁.noncompactShift G = ξ₂ G + C₂.noncompactShift G at hshift
  rw [N.noncompactShift_eq_outer_add_relative C₁ C₂ hu hsum G] at hshift
  have hp : p.re = (ξ₂ G).re + (∑ i, max 0 (w G i).re) := by
    dsimp only [p]
    rw [N.relativeDeterminant_differential_eq_compact_add_noncompact C₂.ambientPoints C₂.leviPoints, htr]
    have hr := congrArg Complex.re hshift
    simp only [Complex.add_re] at hr ⊢
    linarith
  rwa [hp, show (ζ G).re + (∑ i, max 0 (w G i).re) -
    ((ξ₂ G).re + (∑ i, max 0 (w G i).re)) = (ζ G).re - (ξ₂ G).re by ring] at h

/-- Every occurring outer compact highest weight is bounded below by
the prescribed coarse weight in a fine central Cartan direction that
is weakly compact dominant and preserves the relative grading signs. -/
theorem relativeSubquotient_highestWeight_bound_of_preservesRelativeGradingSigns
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (Z : Representations.{u} Q₁.leviPair) (L : Representations.{u} Q₂.leviPair) (n : ℕ)
    (hL : Representations.IsSubquotient L (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (ζ : C₂.Weight) (hζ : C₂.IsLeviHighestWeight σ ζ)
    (μ ξ₁ ξ₂ : C₂.Weight) (hshift₁ : μ = ξ₁ + C₁.noncompactShift)
    (hshift₂ : μ = ξ₂ + C₂.noncompactShift)
    (lam : Module.Dual ℂ Q₁.C.h) (hχ : Q₁.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B₁) (hτ : C₁.IsLeviHighestWeight τ ξ₁) (hτocc : τ.Occurs Z.coaction)
    (T : D.h) (hT : Q₁.leviPair.inclusion (C₁.tangent T) ∈ Q₁.leviCenter)
    (hdom : ∀ α : D.h.root, (α.1 D.positiveElement).re < 0 → (α.1 T).re ≤ 0)
    (hsign : N.PreservesRelativeGradingSigns (compactCartanElementInOuterLevi C₂ T : Q₂.l)) :
    (ξ₂ T).re ≤ (ζ T).re := by
  classical
  let H : Bool → D.h := fun u ↦ if u then T else C₁.compactGrading
  have hG (v : Z.V) : Z.action Q₁.gradingInLevi v = ξ₁ C₁.compactGrading • v := by
    obtain ⟨_, _, hp⟩ := hχ
    have hGradingScalar := Q₁.exists_gradingInLevi_scalar_of_infinitesimalCharacter Z.action _ hp
    obtain ⟨s, hs⟩ := hGradingScalar
    rw [hs, C₁.grading_scalar_eq_of_leviHighestWeight Z τ ξ₁ hτ hτocc s hs]
  have hs (u : Bool) (v : Z.V) : Z.action (Q₁.leviPair.inclusion (C₁.tangent (H u))) v =
      ξ₁ (H u) • v := by
    cases u with
    | false => simpa [H, C₁.levi_inclusion_tangent_compactGrading] using hG v
    | true => exact C₁.leviCenter_action_of_occurringHighestWeight Z lam hχ τ ξ₁ hτ hτocc T hT v
  have hsignedSupport :=
    N.relativeSubquotient_commonCartan_weight_support C₁ C₂ Z L n hL σ hσ ζ hζ H false rfl
      (fun u ↦ ξ₁ (H u)) hs
  obtain ⟨ι, fι, _, w₀, S, χ, _, word, _, hzero, _, _, hχbound, hwsign, htrace, _, hword, he, _, _⟩ := hsignedSupport
  letI := fι
  let w := w₀ ∘ H
  let pos := Finset.univ.filter (fun i ↦ 0 < (w false i).re)
  have hsumle : (∑ i ∈ S.val, (w true i).re) ≤ ∑ i ∈ pos, (w true i).re := by
    have hsum : (∑ i ∈ S.val, (w true i).re) = ∑ i, if i ∈ S.val then (w true i).re else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [hsum, show pos = Finset.univ.filter _ from rfl, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hp, hn⟩ := hwsign true hsign i
    by_cases hi : 0 < (w false i).re
    · rw [if_pos hi]
      split_ifs with hm
      · exact le_rfl
      · exact hp hi
    · rw [if_neg hi]
      split_ifs with hm
      · exact hn (lt_of_le_of_ne (le_of_not_gt hi) (hzero i))
      · exact le_rfl
  have hwordsum (l : List (Bool → ℂ)) (h : ∀ β ∈ l, (β true).re ≤ 0) :
      ((l.map fun β : Bool → ℂ ↦ β true).sum).re ≤ 0 := by
    induction l with
    | nil => simp
    | cons β l ih =>
      rw [List.map_cons, List.sum_cons, Complex.add_re]
      exact add_nonpos (h β (by simp)) (ih fun γ hγ ↦ h γ (List.mem_cons_of_mem _ hγ))
  have hsumword := hwordsum word (hword true hsign)
  have htrace' := congrArg Complex.re (htrace T)
  have hEq := congrArg Complex.re (he true)
  have hχζ := hχbound true hdom
  have hshift := LinearMap.congr_fun (hshift₁.symm.trans hshift₂) T
  change ξ₁ T + C₁.noncompactShift T = ξ₂ T + C₂.noncompactShift T at hshift
  rw [N.noncompactShift_eq_outer_add_relative C₁ C₂ hu hsum T] at hshift
  have hshift' := congrArg Complex.re hshift
  change (∑ i ∈ pos, w true i).re =
    (LinearMap.trace ℂ _ (N.relativeCompactRadicalAction C₂.leviPoints (C₁.tangent T))).re at htrace'
  change ((∑ i ∈ S.val, w true i) + χ true).re =
    (ξ₁ T + (R).determinant.differential ((R).parabolicPair.inclusion (C₁.tangent T)) - _).re at hEq
  rw [N.relativeDeterminant_differential_eq_compact_add_noncompact C₂.ambientPoints C₂.leviPoints] at hEq
  simp only [Complex.re_sum, Complex.add_re, Complex.sub_re] at hEq htrace' hshift'
  change (χ true).re ≤ (ζ T).re at hχζ
  linarith only [hsumle, hsumword, htrace', hEq, hχζ, hshift']

set_option maxHeartbeats 1800000 in
/-- At equality in the fine grading bound, the relative support uses
all positive exterior weights and the compact weight has maximal fine
degree. The corresponding tensor has a nonzero image in the normalized
fine inducing module under a fine compact equivariant map. -/
theorem relativeSubquotient_commonCartan_weight_at_gradingEquality
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (Z : Representations.{u} Q₁.leviPair) (L : Representations.{u} Q₂.leviPair) (n : ℕ)
    (hL : Representations.IsSubquotient L (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (ζ : C₂.Weight) (hζ : C₂.IsLeviHighestWeight σ ζ)
    {A : Type*} (H : A → D.h) (a₀ : A) (h₀ : H a₀ = C₁.compactGrading)
    (s : A → ℂ) (hs : ∀ a v, Z.action (Q₁.leviPair.inclusion (C₁.tangent (H a))) v = s a • v)
    (μ ξ₁ ξ₂ : C₂.Weight) (hshift₁ : μ = ξ₁ + C₁.noncompactShift)
    (hshift₂ : μ = ξ₂ + C₂.noncompactShift)
    (hs₀ : s a₀ = ξ₁ (H a₀)) (heq : (ζ (H a₀)).re = (ξ₂ (H a₀)).re) :
    ∃ (ι : Type u) (fι : Fintype ι)
      (b : Module.Basis ι ℂ (N.relativeCompactTangentQuotient C₂.leviPoints))
      (w : D.h → ι → ℂ) (S : Set.powersetCard ι n) (χ : A → ℂ) (v : Fin σ.dim → ℂ),
      letI := fι
      letI : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
      (∀ T i, N.relativeCompactTangentQuotientGrading C₂.leviPoints (C₁.tangent T) (b i) =
        w T i • b i) ∧ (∀ i, (w (H a₀) i).re ≠ 0) ∧ v ≠ 0 ∧
        (letI := σ.action; ∀ a,
          RationalComodule.lieAction (B := B₂) (Fin σ.dim → ℂ) (C₂.tangent (H a)) v = χ a • v) ∧
        (χ a₀).re = (ζ (H a₀)).re ∧
        S.val = Finset.univ.filter (fun i ↦ 0 < (w (H a₀) i).re) ∧
        (∀ T, (∑ i ∈ S.val, w T i) =
          LinearMap.trace ℂ _ (N.relativeCompactRadicalAction C₂.leviPoints (C₁.tangent T))) ∧
        N.HasRelativeCompactCoefficient C₁.leviPoints C₂.leviPoints Z σ (b.exteriorPower n S) v ∧
        ∀ a,
          χ a = s a + LinearMap.trace ℂ _
            (N.relativeNoncompactRadicalAction C₂.ambientPoints C₂.leviPoints (C₁.tangent (H a))) := by
  classical
  have hequalSupport :=
    N.relativeSubquotient_commonCartan_weight_support C₁ C₂ Z L n hL σ hσ ζ hζ H a₀ h₀ s hs
  obtain ⟨ι, fι, b, w₀, S, χ, v, word, hb, hzero, hv, hχv, hbound, _, htrace, hneg, _, hw, hcoef, _⟩ := hequalSupport
  letI := fι
  let w := w₀ ∘ H
  let p (a : A) := s a + (R).determinant.differential ((R).parabolicPair.inclusion (C₁.tangent (H a)))
  have htrace₀ : (∑ i, max 0 (w a₀ i).re) =
      (LinearMap.trace ℂ _ (N.relativeCompactRadicalAction C₂.leviPoints (C₁.tangent (H a₀)))).re := by
    have hh := congrArg Complex.re (htrace (H a₀))
    rw [Complex.re_sum, Finset.sum_filter] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro i _
    change max 0 (w a₀ i).re = if 0 < (w a₀ i).re then (w a₀ i).re else 0
    by_cases hi : 0 < (w a₀ i).re
    · rw [if_pos hi, max_eq_right hi.le]
    · rw [if_neg hi, max_eq_left (le_of_not_gt hi)]
  have hshift := LinearMap.congr_fun (hshift₁.symm.trans hshift₂) (H a₀)
  change ξ₁ (H a₀) + C₁.noncompactShift (H a₀) = ξ₂ (H a₀) + C₂.noncompactShift (H a₀) at hshift
  rw [N.noncompactShift_eq_outer_add_relative C₁ C₂ hu hsum] at hshift
  have hp : (p a₀).re = (∑ i, max 0 (w a₀ i).re) + (ζ (H a₀)).re := by
    change (s a₀ + (R).determinant.differential ((R).parabolicPair.inclusion (C₁.tangent (H a₀)))).re = _
    rw [N.relativeDeterminant_differential_eq_compact_add_noncompact C₂.ambientPoints C₂.leviPoints,
      hs₀]
    have hreal := congrArg Complex.re hshift
    simp only [Complex.add_re] at hreal ⊢
    linarith only [hreal, htrace₀, heq]
  have hdom (α : D.h.root) (hα : (α.1 D.positiveElement).re < 0) : (α.1 (H a₀)).re ≤ 0 := by
    rw [h₀]
    exact C₁.compactRoot_grading_nonpositive α hα
  have hJointEquality := relativeJointWeight_support_at_gradingEquality a₀ w
    (fun a (_ : Unit) ↦ χ a) (fun a (β : A → ℂ) ↦ β a) p (ζ (H a₀)).re hzero
    (fun _ ↦ hbound a₀ hdom) hp
    S () word hneg hw
  obtain ⟨hS, hχ, hnil, he⟩ := hJointEquality
  have htraceS (T : D.h) : (∑ i ∈ S.val, w₀ T i) =
      LinearMap.trace ℂ _ (N.relativeCompactRadicalAction C₂.leviPoints (C₁.tangent T)) := by
    rw [hS]
    exact htrace T
  refine ⟨ι, fι, b, w₀, S, χ, v, hb, hzero, hv, hχv, hχ, hS, htraceS, hcoef hnil, fun a ↦ ?_⟩
  have h := he a
  change (∑ i ∈ S.val, w₀ (H a) i) + χ a =
    s a + (R).determinant.differential ((R).parabolicPair.inclusion (C₁.tangent (H a))) at h
  rw [htraceS, N.relativeDeterminant_differential_eq_compact_add_noncompact
    C₂.ambientPoints C₂.leviPoints] at h
  exact (add_left_cancel (show _ + χ a = _ + _ from by rw [h]; abel))

private theorem relativeNormalizedInflation_action_tangent
    (Z : Representations.{u} Q₁.leviPair) (x : AlgebraicGroupLieAlgebra ℂ B₁) (v : Z.V) :
    ((R).normalizedInflationFunctor.obj Z).action ((R).parabolicPair.inclusion x) v =
      Z.action (Q₁.leviPair.inclusion x) v +
        (R).determinant.differential ((R).parabolicPair.inclusion x) • v := by
  let I := (restrictLieFunctor (R).projection (R).projection_inclusion (R).projection_adjoint).obj Z
  refine (pairCharacterTwist_action (R).determinant I ((R).parabolicPair.inclusion x) v).trans ?_
  change Z.action ((R).projection ((R).parabolicPair.inclusion x)) v + _ = _
  have h : (R).projection ((R).parabolicPair.inclusion x) = Q₁.leviPair.inclusion x :=
    DFunLike.congr_fun (R).projection_inclusion x
  rw [h]
  rfl

private theorem grade_of_tensor_equation {V : Type u} [AddCommGroup V] [Module ℂ V]
    (v w : V) (a b c : ℂ) (h : a • v + (b + c) • v = b • v + w) :
    w = (a + c) • v := by
  rw [add_smul] at h ⊢
  exact add_left_cancel (h.symm.trans (add_left_comm _ _ _))

private theorem weight_of_tensor_equation {V : Type u} [AddCommGroup V] [Module ℂ V]
    (v w : V) (a b c : ℂ) (h : w + (b + c) • v = b • v + a • v) :
    w = (a - c) • v := by
  rw [add_smul, ← add_assoc,add_comm w,add_assoc] at h
  rw [sub_smul]
  exact eq_sub_iff_add_eq.mpr (add_left_cancel h)

set_option maxHeartbeats 2400000 in
/-- At equality in the fine grading bound, the highest weight of an
occurring outer compact type, shifted by the negative of the relative
noncompact radical trace, is a fine compact highest weight in the
original inducing module. -/
theorem relativeSubquotient_hasFineHighestWeight_at_gradingEquality
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (Z : Representations.{u} Q₁.leviPair) (L : Representations.{u} Q₂.leviPair) (n : ℕ)
    (hL : Representations.IsSubquotient L (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (ζ : C₂.Weight)
    (hζ : C₂.IsLeviHighestWeight σ ζ)
    (μ ξ₁ ξ₂ : C₂.Weight) (hshift₁ : μ = ξ₁ + C₁.noncompactShift)
    (hshift₂ : μ = ξ₂ + C₂.noncompactShift)
    (hs : ∀ v, Z.action Q₁.gradingInLevi v = ξ₁ C₁.compactGrading • v)
    (heq : (ζ C₁.compactGrading).re = (ξ₂ C₁.compactGrading).re) :
    C₁.HasLeviHighestWeight Z.coaction (ζ - (C₁.noncompactShift - C₂.noncompactShift)) := by
  classical
  let G := C₁.compactGrading
  let t := C₁.tangent G
  have ht : Q₁.leviPair.inclusion t = Q₁.gradingInLevi := C₁.levi_inclusion_tangent_compactGrading
  have hboundarySupport :=
    N.relativeSubquotient_commonCartan_weight_at_gradingEquality C₁ C₂ hu hsum Z L n hL σ hσ ζ hζ
      (fun _ : Unit ↦ G) () rfl (fun _ ↦ ξ₁ G) (fun _ y ↦ ht.symm ▸ hs y)
      μ ξ₁ ξ₂ hshift₁ hshift₂ rfl heq
  obtain ⟨ι, fι, b, w, S, χ, v, hb, hzero, _, _, hχre, hS, htrace, hcoef, hχ⟩ := hboundarySupport
  letI := fι
  have hdet (T : D.h) :
      (R).determinant.differential ((R).parabolicPair.inclusion (C₁.tangent T)) =
        (∑ i ∈ S.val, w T i) + LinearMap.trace ℂ _
          (N.relativeNoncompactRadicalAction C₂.ambientPoints C₂.leviPoints (C₁.tangent T)) :=
    (N.relativeDeterminant_differential_eq_compact_add_noncompact C₂.ambientPoints
      C₂.leviPoints (C₁.tangent T)).trans (congrArg (· + _) (htrace T).symm)
  letI : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hrelativeCoefficient := N.exists_relativeCompactCoefficient_linearMap
    C₁.leviPoints C₂.leviPoints Z σ t ht b (w G) (hb G) hzero S hS v hcoef
  obtain ⟨f, hfv, hcov, hcalc⟩ := hrelativeCoefficient
  have hf : f ≠ 0 := fun he ↦ hfv (LinearMap.congr_fun he v)
  let V := Fin σ.dim → ℂ
  letI := σ.action
  let d₂ := RationalComodule.lieAction (B := B₂) V
  have hneg (α : D.h.root) (hα : (α.1 D.positiveElement).re < 0) :
      α.1 G = 0 ∨ (α.1 G).re < 0 := by
    rcases (C₁.compactRoot_grading_nonpositive α hα).lt_or_eq with hn | hn
    · exact Or.inr hn
    · exact Or.inl (Complex.ext (by simpa using hn) (C₁.compactRoot_grading_real α))
  have hgrade (y : V) : f (d₂ (C₂.tangent G) y) = χ () • f y := by
    have hh := (N.relativeNormalizedInflation_action_tangent Z t (f y)).symm.trans
      (hcalc t (w G) (hb G) y)
    rw [N.relativeCompactType_lieAction_commonCartan C₁ C₂ σ G, ht] at hh
    have hc : Z.action Q₁.gradingInLevi (f y) = ξ₁ G • f y := hs _
    rw [hc,hdet G] at hh
    rw [hχ ()]
    exact grade_of_tensor_equation (V := Z.V) (f y) _ (ξ₁ G) (∑ i ∈ S.val, w G i) _ hh
  have hstable (x : AlgebraicGroupLieAlgebra ℂ B₂) (hx : ⁅C₂.tangent G, x⁆ = 0)
      (y : V) (hy : f y = 0) : f (d₂ x y) = 0 := by
    have hTangentRepresentative := N.exists_relativeCompact_tangent_of_gradingCentralizer C₁ C₂ x hx
    obtain ⟨x₁, rfl⟩ := hTangentRepresentative
    obtain ⟨c, hc⟩ := hcov x₁
    have hh := hc y
    rw [N.relativeCompactType_lieAction_tangent σ x₁, hy, map_zero, smul_zero, zero_add] at hh
    exact hh.symm
  have hchosenHighest := C₂.exists_leviHighestVector_nonzero_of_coefficient
    σ ζ hζ G f hf hneg (χ ()) hχre hgrade hstable
  obtain ⟨v₀, hv₀, hcart, hpos⟩ := hchosenHighest
  let y : Z.V := f v₀
  let «λ» := ζ - (C₁.noncompactShift - C₂.noncompactShift)
  have «hλ» (T : D.h) : Z.action (Q₁.leviPair.inclusion (C₁.tangent T)) y = «λ» T • y := by
    have hh := (N.relativeNormalizedInflation_action_tangent Z (C₁.tangent T) (f v₀)).symm.trans
      (hcalc (C₁.tangent T) (w T) (hb T) v₀)
    have heval := (congrArg f (hcart T)).trans (map_smul f (ζ T) v₀)
    rw [N.relativeCompactType_lieAction_commonCartan C₁ C₂ σ T,heval,hdet T] at hh
    let u := ∑ i ∈ S.val, w T i
    let c := LinearMap.trace ℂ _
      (N.relativeNoncompactRadicalAction C₂.ambientPoints C₂.leviPoints (C₁.tangent T))
    have «hλT» : «λ» T = ζ T - c := by
      change ζ T - (C₁.noncompactShift T - C₂.noncompactShift T) = _
      rw [N.noncompactShift_eq_outer_add_relative C₁ C₂ hu hsum T]
      dsimp only [c]
      abel
    have hh' : Z.action (Q₁.leviPair.inclusion (C₁.tangent T)) y + (u + c) • y =
        u • y + ζ T • y := hh
    rw [«hλT»]
    exact weight_of_tensor_equation (V := Z.V) y _ (ζ T) u c hh'
  have hline (x : AlgebraicGroupLieAlgebra ℂ B₁)
      (hx : Q₁.ambientPair.inclusion x ∈ (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl) :
      ∃ c : ℂ, Z.action (Q₁.leviPair.inclusion x) y = c • y := by
    obtain ⟨c, hc⟩ := hcov x
    have he := (N.relativeNormalizedInflation_action_tangent Z x (f v₀)).symm.trans (hc v₀)
    have hp := hpos ((R).compact.tangent x) ((N.relativeCompact_tangent_ambient x).symm ▸ hx)
    rw [N.relativeCompactType_lieAction_tangent σ x, hp, map_zero, add_zero] at he
    refine ⟨c - (R).determinant.differential ((R).parabolicPair.inclusion x), ?_⟩
    rw [sub_smul]
    exact (eq_sub_iff_add_eq).mpr he
  let k := Q₁.l.comap P.k.incl
  let e := C₁.compactLeviLieEquiv
  let d := Z.action.comp (Q₁.leviPair.inclusion.comp e.symm.toLieHom)
  let P₀ := C₁.compactCartanIntoLevi D.positiveElement
  have hP₀ : e.symm P₀ = C₁.tangent D.positiveElement :=
    e.injective ((e.apply_symm_apply _).trans (C₁.compactLeviLieEquiv_tangent _).symm)
  have hD : d P₀ y = «λ» D.positiveElement • y := by
    change Z.action (Q₁.leviPair.inclusion (e.symm P₀)) y = _
    rw [hP₀]
    exact «hλ» _
  have hzeroPos :
      ((positiveRootSubalgebra D.h D.positiveElement).comap k.incl).toSubmodule ≤
        (d.toLinearMap.flip y).ker := by
    refine C₁.compactLeviPositive_le_eigenspaces.trans (iSup₂_le fun a ha X hX ↦ ?_)
    have hbr : ⁅P₀, X⁆ = a • X := Module.End.mem_eigenspace_iff.mp hX
    have hbr' : ⁅(D.positiveElement : P.k), (X : P.k)⁆ = a • (X : P.k) :=
      congrArg Subtype.val hbr
    have hposX := C₁.compactCartan_positive_eigenspace_le a ha
      (Module.End.mem_eigenspace_iff.mpr hbr')
    have hXamb : Q₁.ambientPair.inclusion (e.symm X) = ((X : P.k) : 𝔤) := by
      rw [← C₁.compactLeviLieEquiv_ambient, e.apply_symm_apply]
    obtain ⟨c, hc⟩ := hline (e.symm X) ⟨(X : P.k), hposX, hXamb.symm⟩
    change d X y = c • y at hc
    have hz : d ⁅P₀, X⁆ y = 0 := by
      rw [d.map_lie, Ring.lie_def]
      change d P₀ (d X y) - d X (d P₀ y) = 0
      simp only [hc, hD, map_smul, smul_smul, mul_comm c, sub_self]
    rw [hbr, map_smul] at hz
    have hcz : a • d X y = 0 := hz
    exact (smul_eq_zero.mp hcz).resolve_left (fun he ↦ by simp [he] at ha)
  letI := Z.coaction
  refine ⟨y, hv₀, ?_, ?_⟩
  · intro T
    change coactComponent (tangentFunctional B₁ (C₁.tangent T)) y = «λ» T • y
    rw [← Z.differential]
    exact «hλ» T
  · intro x hx
    have hposX : e x ∈ (positiveRootSubalgebra D.h D.positiveElement).comap k.incl := by
      obtain ⟨X, hX, he⟩ := hx
      have hbX : (e x : P.k) = X := (show Function.Injective P.k.incl from Subtype.val_injective)
        ((C₁.compactLeviLieEquiv_ambient x).trans he.symm)
      change (e x : P.k) ∈ positiveRootSubalgebra D.h D.positiveElement
      exact hbX.symm ▸ hX
    have hh := hzeroPos hposX
    change Z.action (Q₁.leviPair.inclusion (e.symm (e x))) y = 0 at hh
    change coactComponent (tangentFunctional B₁ x) y = 0
    rw [← Z.differential]
    simpa only [e.symm_apply_apply] using hh

set_option maxHeartbeats 1800000 in
/-- At equality in the fine grading bound, the prescribed coarse
weight occurs in the outer compact type on every chosen Cartan
direction on which the fine inducing action has the prescribed scalar. -/
theorem relativeSubquotient_prescribedWeight_restriction_at_gradingEquality
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (Z : Representations.{u} Q₁.leviPair) (L : Representations.{u} Q₂.leviPair) (n : ℕ)
    (hL : Representations.IsSubquotient L (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (ζ : C₂.Weight) (hζ : C₂.IsLeviHighestWeight σ ζ)
    (μ ξ₁ ξ₂ : C₂.Weight) (hshift₁ : μ = ξ₁ + C₁.noncompactShift)
    (hshift₂ : μ = ξ₂ + C₂.noncompactShift)
    {A : Type*} (H : A → D.h) (a₀ : A) (h₀ : H a₀ = C₁.compactGrading)
    (hs : ∀ a v, Z.action (Q₁.leviPair.inclusion (C₁.tangent (H a))) v = ξ₁ (H a) • v)
    (heq : (ζ (H a₀)).re = (ξ₂ (H a₀)).re) :
    letI := σ.action
    ∃ v : Fin σ.dim → ℂ, v ≠ 0 ∧ ∀ a,
      RationalComodule.lieAction (B := B₂) (Fin σ.dim → ℂ) (C₂.tangent (H a)) v = ξ₂ (H a) • v := by
  have hcommonSupport :=
    N.relativeSubquotient_commonCartan_weight_at_gradingEquality C₁ C₂ hu hsum Z L n hL σ hσ ζ hζ
      H a₀ h₀ (fun a ↦ ξ₁ (H a)) hs μ ξ₁ ξ₂ hshift₁ hshift₂ rfl heq
  obtain ⟨ι, fι, b, w, S, χ, v, _, _, hv, hχv, _, _, _, _, hχ⟩ := hcommonSupport
  refine ⟨v, hv, fun a ↦ (hχv a).trans ?_⟩
  have hx := LinearMap.congr_fun (hshift₁.symm.trans hshift₂) (H a)
  change ξ₁ (H a) + C₁.noncompactShift (H a) = ξ₂ (H a) + C₂.noncompactShift (H a) at hx
  rw [N.noncompactShift_eq_outer_add_relative C₁ C₂ hu hsum] at hx
  have hw := hχ a
  have hv₂ : χ a = ξ₂ (H a) := by
    let tr := LinearMap.trace ℂ _
      (N.relativeNoncompactRadicalAction C₂.ambientPoints C₂.leviPoints (C₁.tangent (H a)))
    apply add_right_cancel (b := C₂.noncompactShift (H a))
    calc
      _ = ξ₁ (H a) + tr + C₂.noncompactShift (H a) := by rw [hw]
      _ = ξ₁ (H a) + (C₂.noncompactShift (H a) + tr) := by abel
      _ = ξ₂ (H a) + C₂.noncompactShift (H a) := hx
  rw [hv₂]

/-- The part of an occurring compact type of maximal fine degree
contains the prescribed coarse weight on the compact Cartan directions
central in the fine Levi, whenever its highest weight attains the fine
grading bound. -/
theorem relativeSubquotient_prescribedWeight_on_fineCenter_at_gradingEquality
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (Z : Representations.{u} Q₁.leviPair) (L : Representations.{u} Q₂.leviPair) (n : ℕ)
    (hL : Representations.IsSubquotient L (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z))
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (ζ : C₂.Weight) (hζ : C₂.IsLeviHighestWeight σ ζ)
    (μ ξ₁ ξ₂ : C₂.Weight) (hshift₁ : μ = ξ₁ + C₁.noncompactShift)
    (hshift₂ : μ = ξ₂ + C₂.noncompactShift)
    (lam : Module.Dual ℂ Q₁.C.h) (hχ : Q₁.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B₁) (hτ : C₁.IsLeviHighestWeight τ ξ₁) (hτocc : τ.Occurs Z.coaction)
    (heq : (ζ C₁.compactGrading).re = (ξ₂ C₁.compactGrading).re) :
    letI := σ.action
    ∃ v : Fin σ.dim → ℂ, v ≠ 0 ∧ ∀ T : D.h,
      Q₁.leviPair.inclusion (C₁.tangent T) ∈ Q₁.leviCenter →
      RationalComodule.lieAction (B := B₂) (Fin σ.dim → ℂ) (C₂.tangent T) v = ξ₂ T • v := by
  let A := {T : D.h // Q₁.leviPair.inclusion (C₁.tangent T) ∈ Q₁.leviCenter}
  have hgrade : Q₁.leviPair.inclusion (C₁.tangent C₁.compactGrading) ∈ Q₁.leviCenter := by
    rw [C₁.levi_inclusion_tangent_compactGrading]
    change ∀ x : Q₁.l, ⁅x, Q₁.gradingInLevi⁆ = 0
    intro x
    rw [← lie_skew]
    apply neg_eq_zero.mpr
    apply Subtype.ext
    exact Q₁.grading_centralizes_levi x
  let a₀ : A := ⟨C₁.compactGrading, hgrade⟩
  have hfineRestriction := N.relativeSubquotient_prescribedWeight_restriction_at_gradingEquality
    C₁ C₂ hu hsum Z L n hL σ hσ ζ hζ μ ξ₁ ξ₂ hshift₁ hshift₂ (Subtype.val : A → D.h) a₀ rfl
    (fun a y ↦ C₁.leviCenter_action_of_occurringHighestWeight Z lam hχ τ ξ₁ hτ hτocc a.val a.property y) heq
  obtain ⟨v, hv, he⟩ := hfineRestriction
  exact ⟨v, hv, fun T hT ↦ he ⟨T, hT⟩⟩

/-- Every occurring outer compact highest weight is at least the
prescribed coarse highest weight on the fine grading. -/
theorem relativeSubquotient_highestWeight_grading_bound
    (hu : Q₂.u ≤ Q₁.u)
    (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
    (Z : Representations.{u} Q₁.leviPair) (L : Representations.{u} Q₂.leviPair) (n : ℕ)
    (hL : Representations.IsSubquotient L (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z))
    (μ ξ₁ ξ₂ ζ : D.h →ₗ[ℂ] ℂ)
    (hshift₁ : μ = ξ₁ + C₁.noncompactShift) (hshift₂ : μ = ξ₂ + C₂.noncompactShift)
    (hs : ∀ v, Z.action Q₁.gradingInLevi v = ξ₁ C₁.compactGrading • v)
    (σ : LeviCompactType B₂) (hσ : σ.Occurs L.coaction) (hζ : C₂.IsLeviHighestWeight σ ζ) :
    (ξ₂ C₁.compactGrading).re ≤ (ζ C₁.compactGrading).re := by
  apply N.relativeSubquotient_weightEvaluation_bound C₁ C₂ hu hsum Z L n hL
    μ ξ₁ ξ₂ hshift₁ hshift₂ hs σ hσ
  rw [N.relativeCompactType_lieAction_commonCartan C₁ C₂ σ C₁.compactGrading]
  exact C₂.leviCompactType_weightEvaluation_of_highestWeight σ ζ hζ
    C₁.compactGrading C₁.compactRoot_grading_nonpositive

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
