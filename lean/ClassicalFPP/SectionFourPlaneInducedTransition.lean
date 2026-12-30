import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialAlgebraicFactors
import ClassicalFPP.SectionFourPlaneInducedEvaluation
import ClassicalFPP.CoinducedSections
import ClassicalFPP.SectionThreeTransition

/-! The real-plane transition on compact induced sections.

The target compact map and its two action coefficients are constructed
from the ambient normalized actions. Only their defining parabolic
restrictions, compact covariance, and the normalization on the source
compact type are used.
-/

noncomputable section
open Representation Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

section Covariance

variable {K W S : Type*} [Group K]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup S] [Module ℂ S]

theorem planeInducedTensorAction_covariant
    (α : Representation ℂ K symmetricTracefree) (τ : Representation ℂ K W)
    (π : Representation ℂ K S) (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S)
    (T : τ.IntertwiningMap π)
    (hΓ : ∀ (g : K) (Y : symmetricTracefree) (s : S),
      π g (Γ Y.val s) = Γ (α g Y).val (π g s)) (g : K) (z : symmetricTracefree ⊗[ℂ] W) :
    planeInducedTensorAction Γ T.toLinearMap ((α.tprod τ) g z) =
      π g (planeInducedTensorAction Γ T.toLinearMap z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul Y w =>
    change Γ (α g Y).val (T (τ g w)) = π g (Γ Y.val (T w))
    exact (congrArg (Γ (α g Y).val) (T.isIntertwining τ π g w)).trans
      (hΓ g Y (T w)).symm

end Covariance

section AbstractRepresentation

variable {K W D V : Type*} [Group K]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]
  [LieModule.IsIrreducible ℂ compactLie W]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
  [AddCommGroup V] [Module ℂ V]

/-- The restriction of the tensor action to the target is a compact intertwiner. -/
def planeRepresentationTargetMap (π : Representation ℂ K V)
    (α : Representation ℂ K symmetricTracefree) (τ : Representation ℂ K W)
    (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ V)
    (T : τ.IntertwiningMap π)
    (hΓ : ∀ (g : K) (Y : symmetricTracefree) (s : V),
      π g (Γ Y.val s) = Γ (α g Y).val (π g s))
    (k : ℕ) (v : W) (τ' : Representation ℂ K (targetSubmodule (k : ℂ) v))
    (hτ' : ∀ g z, (τ' g z).val = (α.tprod τ) g z.val) :
    τ'.IntertwiningMap π :=
  ((planeInducedTensorAction Γ T.toLinearMap).comp
    (targetSubmodule (k : ℂ) v).incl.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _ (by
      intro g z
      change planeInducedTensorAction Γ T.toLinearMap (τ' g z).val = _
      rw [hτ']
      exact planeInducedTensorAction_covariant α τ π Γ T hΓ g z.val)

/-- The normalized real-plane intertwiner has the transition scalar
`(u-κ)/(u+κ)`, where `u=x-t` and `κ=(k+1)/2`. The nonzero target map
is constructed, and both projected-action coefficients are proved. -/
theorem real_plane_exchange_representation
    (π : Representation ℂ K V) (ε : V →ₗ[ℂ] D)
    (hε : ∀ s t : V, (∀ g, ε (π g s) = ε (π g t)) → s = t)
    (α : Representation ℂ K symmetricTracefree) (τ : Representation ℂ K W)
    (Γplus Γminus : Mat →ₗ⁅ℂ⁆ Module.End ℂ V)
    (T : τ.IntertwiningMap π) (x t : ℂ)
    (hPplus : ∀ (Y : planeParabolic) (s : V),
      ε (Γplus Y.val s) =
        normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t Y
          (ε s))
    (hPminus : ∀ (Y : oppositePlaneParabolic) (s : V),
      ε (Γminus Y.val s) =
        normalizedOppositePlaneInducingAction (planeUntwistedAction (D := D)) x t Y
          (ε s))
    (hKplus : ∀ (X : compactLie) (w : W), Γplus X.val (T w) = T ⁅X, w⁆)
    (hKminus : ∀ (X : compactLie) (w : W), Γminus X.val (T w) = T ⁅X, w⁆)
    (hΓplus : ∀ (g : K) (Y : symmetricTracefree) (s : V),
      π g (Γplus Y.val s) = Γplus (α g Y).val (π g s))
    (hΓminus : ∀ (g : K) (Y : symmetricTracefree) (s : V),
      π g (Γminus Y.val s) = Γminus (α g Y).val (π g s))
    (k : ℕ) (hk : 2 ≤ k) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (hv : ε (T v) ≠ 0) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (τ' : Representation ℂ K (targetSubmodule (k : ℂ) v))
    (hτ' : ∀ g z, (τ' g z).val = (α.tprod τ) g z.val)
    (A : V →ₗ[ℂ] V)
    (hA : ∀ Y, A.comp (Γplus Y) = (Γminus Y).comp A)
    (hT : A.comp T.toLinearMap = T.toLinearMap)
    (hregular : x - t + ((k : ℂ) + 1) / 2 ≠ 0) :
    ∃ j : τ'.IntertwiningMap π,
      j ≠ 0 ∧
      (∀ z, ε (j z) =
        detectionEvaluation ((ε).comp T.toLinearMap) z.val) ∧
      A.comp j.toLinearMap =
        ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  let φ := ε.comp T.toLinearMap
  let Dplus := planeRepresentationTargetMap π α τ Γplus T hΓplus k v τ' hτ'
  let Dminus := planeRepresentationTargetMap π α τ Γminus T hΓminus k v τ' hτ'
  let c := x - t + ((k : ℂ) + 1) / 2
  let d := x - t - ((k : ℂ) + 1) / 2
  have hk0 : 0 < k := by omega
  have hp := planeInducedAction_on_target Γplus ε T.toLinearMap x t hPplus hKplus
    k hk0 v P hv vp vm Pp Pm hgen
  have hm := oppositePlaneInducedAction_on_target Γminus ε T.toLinearMap x t hPminus hKminus
    (planeInducedEvaluation_cartan Γplus ε T.toLinearMap x t hPplus hKplus)
    k hk0 v P hv vp vm Pp Pm hgen
  let j : τ'.IntertwiningMap π := c⁻¹ • Dplus
  have hj (z : targetSubmodule (k : ℂ) v) : ε (j z) = detectionEvaluation φ z.val := by
    have he := LinearMap.congr_fun hp z
    change ε (Dplus z) = c • detectionEvaluation φ z.val at he
    change ε (c⁻¹ • Dplus z) = _
    rw [map_smul, he, smul_smul, inv_mul_cancel₀ hregular, one_smul]
  have hplus : Dplus = c • j := by
    change Dplus = c • (c⁻¹ • Dplus)
    rw [smul_smul, mul_inv_cancel₀ hregular, one_smul]
  have hminus : Dminus = d • j := by
    have he (z : targetSubmodule (k : ℂ) v) : ε (Dminus z) = ε ((d • j) z) := by
      have hz := LinearMap.congr_fun hm z
      change ε (Dminus z) = d • detectionEvaluation φ z.val at hz
      change ε (Dminus z) = ε (d • j z)
      rw [map_smul, hj]
      exact hz
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    apply hε
    intro g
    have hg := he (τ' g z)
    rw [Dminus.isIntertwining, (d • j).isIntertwining] at hg
    exact hg
  have hinter : A.comp Dplus.toLinearMap = Dminus.toLinearMap := by
    apply LinearMap.ext
    intro z
    change A (planeInducedTensorAction Γplus T.toLinearMap z.val) =
      planeInducedTensorAction Γminus T.toLinearMap z.val
    have he : A.comp (planeInducedTensorAction Γplus T.toLinearMap) =
        planeInducedTensorAction Γminus T.toLinearMap := by
      exact plane_normalized_action_intertwines
        (Γplus.toLinearMap.comp symmetricTracefree.subtype)
        (Γminus.toLinearMap.comp symmetricTracefree.subtype) A T.toLinearMap
        (fun Y ↦ hA Y.val) hT
    exact LinearMap.congr_fun he z.val
  refine ⟨j, ?_, hj, ?_⟩
  · obtain ⟨z, hz, he⟩ := targetSubmodule_evaluation_ne_zero φ (k := (k : ℂ))
      (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk0)) v hv
    intro hj0
    have hc := hj ⟨z, hz⟩
    rw [hj0] at hc
    exact he (hc.symm.trans (map_zero ε))
  · apply LinearMap.ext
    intro z
    have hi := LinearMap.congr_fun hinter z
    change A (Dplus z) = Dminus z at hi
    rw [hplus, hminus] at hi
    change A (c • j z) = d • j z at hi
    rw [map_smul] at hi
    have he := congrArg (fun s : V ↦ c⁻¹ • s) hi
    rw [smul_smul, inv_mul_cancel₀ hregular, one_smul, smul_smul] at he
    change A (j z) = (d / c) • j z
    simpa only [div_eq_mul_inv, mul_comm] using he

/-- On the two compact multiplicities in the plane exchange, a normalized Lie algebra intertwiner induces injective maps away from the transition zero and pole. -/
theorem algebraic_plane_exchange_multiplicity_injective
    (π : Representation ℂ K V) (ε : V →ₗ[ℂ] D)
    (hε : ∀ s t : V, (∀ g, ε (π g s) = ε (π g t)) → s = t)
    (α : Representation ℂ K symmetricTracefree) (τ : Representation ℂ K W)
    (Γplus Γminus : Mat →ₗ⁅ℂ⁆ Module.End ℂ V)
    (T : τ.IntertwiningMap π) (x t : ℂ)
    (hPplus : ∀ (Y : planeParabolic) (s : V),
      ε (Γplus Y.val s) =
        normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t Y
          (ε s))
    (hPminus : ∀ (Y : oppositePlaneParabolic) (s : V),
      ε (Γminus Y.val s) =
        normalizedOppositePlaneInducingAction (planeUntwistedAction (D := D)) x t Y
          (ε s))
    (hKplus : ∀ (X : compactLie) (w : W), Γplus X.val (T w) = T ⁅X, w⁆)
    (hKminus : ∀ (X : compactLie) (w : W), Γminus X.val (T w) = T ⁅X, w⁆)
    (hΓplus : ∀ (g : K) (Y : symmetricTracefree) (s : V),
      π g (Γplus Y.val s) = Γplus (α g Y).val (π g s))
    (hΓminus : ∀ (g : K) (Y : symmetricTracefree) (s : V),
      π g (Γminus Y.val s) = Γminus (α g Y).val (π g s))
    (k : ℕ) (hk : 2 ≤ k) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (hv : ε (T v) ≠ 0) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (τ' : Representation ℂ K (targetSubmodule (k : ℂ) v))
    (hτ' : ∀ g z, (τ' g z).val = (α.tprod τ) g z.val)
    (A : π.IntertwiningMap π)
    (hA : ∀ Y, A.toLinearMap.comp (Γplus Y) = (Γminus Y).comp A.toLinearMap)
    (hT : A.comp T = T)
    (hregular : x - t + ((k : ℂ) + 1) / 2 ≠ 0)
    (hn : x - t - ((k : ℂ) + 1) / 2 ≠ 0)
    (h₀ : Module.finrank ℂ (τ.IntertwiningMap π) = 1)
    (h₁ : Module.finrank ℂ (τ'.IntertwiningMap π) = 1) :
    Function.Injective (IntertwiningMap.llcomp τ π π A) ∧
      Function.Injective (IntertwiningMap.llcomp τ' π π A) := by
  have hT' : A.toLinearMap.comp T.toLinearMap = T.toLinearMap :=
    congrArg (fun f : τ.IntertwiningMap π ↦ f.toLinearMap) hT
  obtain ⟨j, hj, _, hAj⟩ :=
    real_plane_exchange_representation π ε hε α τ Γplus Γminus T x t
      hPplus hPminus hKplus hKminus hΓplus hΓminus k hk v P hv vp vm Pp Pm hgen
      τ' hτ' A.toLinearMap hA hT' hregular
  have hTne : T ≠ 0 := by
    intro h
    simp [h] at hv
  have hA₀ : A.comp T = (1 : ℂ) • T := by simpa only [one_smul] using hT
  have hA₁ : A.comp j =
      ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • j :=
    (IntertwiningMap.toLinearMap_injective τ' π) hAj
  constructor
  · exact compactPostcomp_injective_of_transition τ π π A T T h₀ hTne hTne
      1 one_ne_zero hA₀
  · apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' j hj).mp h₁ f
    rw [map_smul, ← IntertwiningMap.comp_def, hA₁, smul_smul, smul_eq_zero] at hf
    exact (smul_eq_zero).2
      (Or.inl ((mul_eq_zero.mp (hf.resolve_right hj)).resolve_right (div_ne_zero hn hregular)))

end AbstractRepresentation

section CompactSections

variable {C K W D : Type*} [Group C] [Group K]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  [LieRingModule compactLie W] [LieModule ℂ compactLie W]
  [LieModule.IsIrreducible ℂ compactLie W]
  [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]

private local instance sectionGroup (i : C →* K) (ρ : Representation ℂ C D)
    (S : Subrepresentation (coind i ρ)) : AddCommGroup S.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) _

def planeSectionEvaluation (i : C →* K) (ρ : Representation ℂ C D)
    (S : Subrepresentation (coind i ρ)) : S.toSubmodule →ₗ[ℂ] D where
  toFun s := s.val.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The target action map is an actual compact intertwiner. -/
def planeInducedTargetMap (i : C →* K) (ρ : Representation ℂ C D)
    (S : Subrepresentation (coind i ρ))
    (α : Representation ℂ K symmetricTracefree) (τ : Representation ℂ K W)
    (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule)
    (T : τ.IntertwiningMap S.toRepresentation)
    (hΓ : ∀ (g : K) (Y : symmetricTracefree) (s : S.toSubmodule),
      S.toRepresentation g (Γ Y.val s) = Γ (α g Y).val (S.toRepresentation g s))
    (k : ℕ) (v : W) (τ' : Representation ℂ K (targetSubmodule (k : ℂ) v))
    (hτ' : ∀ g z, (τ' g z).val = (α.tprod τ) g z.val) :
    τ'.IntertwiningMap S.toRepresentation :=
  planeRepresentationTargetMap S.toRepresentation α τ Γ T hΓ k v τ' hτ'

/-- The normalized real-plane intertwiner has the transition scalar
`(u-κ)/(u+κ)`, where `u=x-t` and `κ=(k+1)/2`. The nonzero target map
is constructed, and both projected-action coefficients are proved. -/
theorem real_plane_exchange_transition
    (i : C →* K) (ρ : Representation ℂ C D) (S : Subrepresentation (coind i ρ))
    (α : Representation ℂ K symmetricTracefree) (τ : Representation ℂ K W)
    (Γplus Γminus : Mat →ₗ⁅ℂ⁆ Module.End ℂ S.toSubmodule)
    (T : τ.IntertwiningMap S.toRepresentation) (x t : ℂ)
    (hPplus : ∀ (Y : planeParabolic) (s : S.toSubmodule),
      planeSectionEvaluation i ρ S (Γplus Y.val s) =
        normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t Y
          (planeSectionEvaluation i ρ S s))
    (hPminus : ∀ (Y : oppositePlaneParabolic) (s : S.toSubmodule),
      planeSectionEvaluation i ρ S (Γminus Y.val s) =
        normalizedOppositePlaneInducingAction (planeUntwistedAction (D := D)) x t Y
          (planeSectionEvaluation i ρ S s))
    (hKplus : ∀ (X : compactLie) (w : W), Γplus X.val (T w) = T ⁅X, w⁆)
    (hKminus : ∀ (X : compactLie) (w : W), Γminus X.val (T w) = T ⁅X, w⁆)
    (hΓplus : ∀ (g : K) (Y : symmetricTracefree) (s : S.toSubmodule),
      S.toRepresentation g (Γplus Y.val s) = Γplus (α g Y).val (S.toRepresentation g s))
    (hΓminus : ∀ (g : K) (Y : symmetricTracefree) (s : S.toSubmodule),
      S.toRepresentation g (Γminus Y.val s) = Γminus (α g Y).val (S.toRepresentation g s))
    (k : ℕ) (hk : 2 ≤ k) (v : W)
    (P : compact_sl2.HasPrimitiveVectorWith v (2 * (k : ℂ)))
    (hv : planeSectionEvaluation i ρ S (T v) ≠ 0) (vp vm : D)
    (Pp : plane_sl2.symm.HasPrimitiveVectorWith vp (-((k : ℝ) : ℂ)))
    (Pm : plane_sl2.HasPrimitiveVectorWith vm (-((k : ℝ) : ℂ)))
    (hgen : LieSubmodule.lieSpan ℂ planeLie ({vp, vm} : Set D) = ⊤)
    (τ' : Representation ℂ K (targetSubmodule (k : ℂ) v))
    (hτ' : ∀ g z, (τ' g z).val = (α.tprod τ) g z.val)
    (A : S.toSubmodule →ₗ[ℂ] S.toSubmodule)
    (hA : ∀ Y, A.comp (Γplus Y) = (Γminus Y).comp A)
    (hT : A.comp T.toLinearMap = T.toLinearMap)
    (hregular : x - t + ((k : ℂ) + 1) / 2 ≠ 0) :
    ∃ j : τ'.IntertwiningMap S.toRepresentation,
      j ≠ 0 ∧
      (∀ z, planeSectionEvaluation i ρ S (j z) =
        detectionEvaluation ((planeSectionEvaluation i ρ S).comp T.toLinearMap) z.val) ∧
      A.comp j.toLinearMap =
        ((x - t - ((k : ℂ) + 1) / 2) / (x - t + ((k : ℂ) + 1) / 2)) • j.toLinearMap := by
  exact real_plane_exchange_representation S.toRepresentation (planeSectionEvaluation i ρ S)
    (fun s t hst ↦ by
      apply Subtype.ext
      apply Subtype.ext
      funext g
      have hg := hst g
      change s.val.val (1 * g) = t.val.val (1 * g) at hg
      simpa only [one_mul] using hg)
    α τ Γplus Γminus T x t hPplus hPminus hKplus hKminus hΓplus hΓminus
    k hk v P hv vp vm Pp Pm hgen τ' hτ' A hA hT hregular

end CompactSections

end ClassicalFPP.SectionFour.RealPlane
