import SharedGK.Modules.Basic
import ClassicalFPP.NormalizedCompactRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingManifoldDerivative

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

namespace ClassicalFPP.NormalizedParabolic

attribute [local instance] LieRing.ofAssociativeRing

private local instance coinducedSubmoduleAddCommGroup
    {B G K Y : Type*} [Monoid B] [Monoid G] [Monoid K]
    [AddCommGroup Y] [Module ℂ Y] (i : K →* G) (j : B →* G)
    (σ : Representation ℂ B Y) (S : Subrepresentation ((coind j σ).comp i)) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule

variable {EG HG EB HB EK HK EM HM G M A Y : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  (B K : Subgroup G)
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K] [LieGroup IK ∞ K]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
  [Group M] [TopologicalSpace M] [ChartedSpace HM M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [Module.Finite ℂ Y]
  (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M Y)
  (ρ : A →ₗ[ℝ] ℂ)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- On the fixed compact realization the actual differentiated action is affine
on every complex parameter line, including for non-discrete inducing groups. -/
theorem exists_affine_compactRealization
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    (hm : ContMDiff IB IM ∞ m)
    (hlog : ContMDiff IB 𝓘(ℝ, A) ∞ (fun b ↦ (logA b).toAdd))
    (hδ : IsSmoothFiniteRepresentation (I := IM) inferInstance δ)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k) :
    let C := B.comap K.subtype
    let Q := smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) C.subtype
      (δ.comp (m.comp (K.subtype.subgroupComap B)))
    let P := fun ν ↦ principalSeries IG B K m logA δ ρ ν
    ∃ e : ∀ ν : A →ₗ[ℝ] ℂ, Representation.Equiv (P ν).toRepresentation Q.toRepresentation,
      (∀ ν f u, (e ν f).val.val u = f.val.val (u : G)) ∧
      let D := fun ν ↦ ((e ν).toLinearEquiv.lieConj.toLieHom).comp
        (lieAction IG B K m logA δ ρ ν)
      ∀ (ν₀ η : A →ₗ[ℝ] ℂ) (z : ℂ) (X : ℂ ⊗[ℝ] GroupLieAlgebra IG G),
        D (ν₀ + z • η) X = D ν₀ X + z • (D (ν₀ + η) X - D ν₀ X) := by
  intro C Q P
  choose e he heInv using
    exists_compactRealization IG B K IB IK IM m logA δ ρ hi hm hlog hδ hlogM b k hBK hb hk
  let D := fun ν ↦ ((e ν).toLinearEquiv.lieConj.toLieHom).comp
    (lieAction IG B K m logA δ ρ ν)
  refine ⟨e, he, ?_⟩
  change ∀ ν₀ η z X, D (ν₀ + z • η) X = D ν₀ X + z • (D (ν₀ + η) X - D ν₀ X)
  intro ν₀ η z
  have hpoint (ν : A →ₗ[ℝ] ℂ) (c : ℂ) (X : GroupLieAlgebra IG G)
      (F : Q.toSubmodule) (u : K) :
      (D ν (c ⊗ₜ[ℝ] X) F).val.val u =
        c • rightTranslationDerivative IG X ((e ν).symm F).val.val (u : G) := by
    change (e ν (lieAction IG B K m logA δ ρ ν (c ⊗ₜ[ℝ] X) ((e ν).symm F))).val.val u = _
    rw [he]
    exact differentiatedInducedAction_tmul_apply K.subtype B.subtype
      (inducing m logA δ ρ ν) c X ((e ν).symm F) (u : G)
  have hreal (X : GroupLieAlgebra IG G) (F : Q.toSubmodule) (u : K) :
      (D (ν₀ + z • η) (1 ⊗ₜ[ℝ] X) F).val.val u =
        (D ν₀ (1 ⊗ₜ[ℝ] X) F).val.val u +
          z • ((D (ν₀ + η) (1 ⊗ₜ[ℝ] X) F).val.val u -
            (D ν₀ (1 ⊗ₜ[ℝ] X) F).val.val u) := by
    let h : G → A := fun g ↦ (logA (b g)).toAdd
    let F₀ : G → Y := fun g ↦ δ (m (b g)) (F.val.val (k g))
    have hh : ContMDiff IG 𝓘(ℝ, A) ∞ h := hlog.comp hb
    have hF₀ : ContMDiff IG 𝓘(ℝ, Y) ∞ F₀ := by
      apply (contMDiff_finiteRepresentation_action δ (fun v ↦
        contMDiff_linearMap_finite_orbit inferInstance δ hδ (LinearMap.id) v)).comp
        ((hm.comp hb).prodMk (F.property.1.comp hk))
    have hzero : h (u : G) = 0 := by
      have hu : (b (u : G) : G) ∈ K := by
        have heq : (b (u : G) : G) = (u : G) * (k (u : G) : G)⁻¹ := by
          apply mul_right_cancel (b := (k (u : G) : G))
          simpa only [mul_assoc, inv_mul_cancel, mul_one] using hBK (u : G)
        rw [heq]
        exact K.mul_mem u.property (K.inv_mem (k (u : G)).property)
      let v : C := ⟨⟨b (u : G), hu⟩, (b (u : G)).property⟩
      have hv := DFunLike.congr_fun hlogM v
      change logA (b (u : G)) = 1 at hv
      change (logA (b (u : G))).toAdd = 0
      rw [hv]
      rfl
    have hthree := normalized_exponential_mvfderiv_three_parameters_vector
      IG (ν₀ + ρ) η h F₀ (u : G)
        (hh.mdifferentiableAt (by simp)) (hF₀.mdifferentiableAt (by simp)) hzero
        (mulInvariantVectorField X (u : G)) z
    have hfun (ν : A →ₗ[ℝ] ℂ) : ((e ν).symm F).val.val =
        (fun g ↦ Complex.exp ((ν + ρ) (h g)) • F₀ g) := funext (heInv ν F)
    have hnormalized (w : ℂ) : ν₀ + w • η + ρ = ν₀ + ρ + w • η := by abel
    have hnormalized₁ : ν₀ + η + ρ = ν₀ + ρ + η := by abel
    simp only [hpoint, one_smul]
    rw [rightTranslationDerivative_eq_invariantField (((e (ν₀ + z • η)).symm F).property.1),
      rightTranslationDerivative_eq_invariantField (((e ν₀).symm F).property.1),
      rightTranslationDerivative_eq_invariantField (((e (ν₀ + η)).symm F).property.1)]
    simpa only [hfun, hnormalized, hnormalized₁] using hthree
  intro X
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, sub_self, smul_zero, add_zero]
  | tmul c X =>
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    apply Subtype.ext
    funext u
    change (D (ν₀ + z • η) (c ⊗ₜ[ℝ] X) F).val.val u =
      (D ν₀ (c ⊗ₜ[ℝ] X) F).val.val u +
        z • ((D (ν₀ + η) (c ⊗ₜ[ℝ] X) F).val.val u - (D ν₀ (c ⊗ₜ[ℝ] X) F).val.val u)
    have hscale (ν : A →ₗ[ℝ] ℂ) : (D ν (c ⊗ₜ[ℝ] X) F).val.val u =
        c • (D ν (1 ⊗ₜ[ℝ] X) F).val.val u := by rw [hpoint, hpoint, one_smul]
    rw [hscale, hscale, hscale, hreal]
    module
  | add X Y hX hY => simp only [map_add, hX, hY]; module

end ClassicalFPP.NormalizedParabolic
