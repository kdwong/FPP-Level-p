import SharedGK.Modules.Basic
import ClassicalFPP.SmoothPartIntertwiner
import ClassicalFPP.CompactCoinductionFiniteFibre
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationAction
import LieGroups.Manifold.LocalSections
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Smoothness in the full group of compact-finite induced sections. -/

noncomputable section

open Representation Function
open Langlands.RealCoveringGroups
open scoped Manifold ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ClassicalFPP

private local instance (priority := 2000) coindRealModule {B G V : Type*}
    [Monoid B] [Monoid G] [AddCommGroup V] [Module ℂ V]
    (p : B →* G) (σ : Representation ℂ B V) : Module ℝ (coindV p σ) :=
  Module.restrictScalars ℝ ℂ _

private local instance (priority := 2000) coindRealScalarTower {B G V : Type*}
    [Monoid B] [Monoid G] [AddCommGroup V] [Module ℂ V]
    (p : B →* G) (σ : Representation ℂ B V) : IsScalarTower ℝ ℂ (coindV p σ) :=
  IsScalarTower.restrictScalars ℝ ℂ _

variable {P K G EP EK EG HP HK HG V : Type*} [Group P] [Group K] [Group G]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace P] [TopologicalSpace K] [TopologicalSpace G]
  [TopologicalSpace HP] [TopologicalSpace HK] [TopologicalSpace HG]
  {IP : ModelWithCorners ℝ EP HP} {IK : ModelWithCorners ℝ EK HK} {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HP P] [ChartedSpace HK K] [ChartedSpace HG G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- Smoothness of the inducing orbits of the values at the identity of
compact-finite sections suffices for smoothness on the full group. -/
private theorem contMDiff_coind_of_smooth_evaluations
    (p : P →* G) (k : K →* G) (σ : Representation ℂ P V)
    (hσ : ∀ f : coindV p σ, f ∈ kFiniteVectors ((coind p σ).comp k) →
      ContMDiff IP 𝓘(ℝ, V) ∞ (fun a : P ↦ σ a (f.val 1)))
    (hfac : LieGroups.Manifold.HasContMDiffLocalSections (IP.prod IK) IG ∞
      (fun u : P × K ↦ p u.1 * k u.2))
    (f : coindV p σ)
    (hf : f ∈ smoothLocallyFinitePart IK ((coind p σ).comp k)) :
    ContMDiff IG 𝓘(ℝ, V) ∞ f.val := by
  obtain ⟨S, hfS, hS, hs⟩ := hf
  let : Module.Finite ℂ S.toSubmodule := hS
  let : Module.Free ℂ S.toSubmodule := Module.Free.of_divisionRing ℂ S.toSubmodule
  let w : S.toSubmodule := ⟨f, hfS⟩
  let ev : S.toSubmodule →ₗ[ℂ] V :=
    (LinearMap.proj (1 : G)).comp ((coindV p σ).subtype.comp S.toSubmodule.subtype)
  let b := Module.finBasis ℂ S.toSubmodule
  have hcoeff (i : Fin (Module.finrank ℂ S.toSubmodule)) :
      ContMDiff IK 𝓘(ℝ, ℂ) ∞ (fun a : K ↦ b.repr (S.toRepresentation a w) i) :=
    contMDiff_linearMap_finite_orbit hS S.toRepresentation hs (b.coord i) w
  apply hfac.contMDiff_of_comp
  let m : ℂ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℂ
  have hsum : ContMDiff (IP.prod IK) 𝓘(ℝ, V) ∞
      (fun u : P × K ↦ ∑ i, b.repr (S.toRepresentation u.2 w) i • σ u.1 (ev (b i))) := by
    apply contMDiff_finsetSum
    intro i _
    have hi : (b i).val ∈ kFiniteVectors ((coind p σ).comp k) := ⟨S, (b i).property, hS⟩
    exact ((m.contMDiff.comp (hcoeff i)).comp contMDiff_snd).clm_apply
      ((hσ _ hi).comp contMDiff_fst)
  have he (u : P × K) :
      (∑ i, b.repr (S.toRepresentation u.2 w) i • σ u.1 (ev (b i))) =
        f.val (p u.1 * k u.2) := by
    let L := (σ u.1).comp ev
    change (∑ i, b.repr (S.toRepresentation u.2 w) i • L (b i)) = _
    simp_rw [← map_smul, ← map_sum, b.sum_repr]
    change σ u.1 (f.val (1 * k u.2)) = _
    rw [one_mul, f.property]
  change ContMDiff (IP.prod IK) 𝓘(ℝ, V) ∞ (fun u : P × K ↦ f.val (p u.1 * k u.2))
  rw [← funext he]
  exact hsum

/-- If the inducing orbit maps are smooth and multiplication has smooth
local factorizations, an induced function with a smooth finite-dimensional
compact orbit is smooth on the full group. The coefficient space may be
infinite dimensional. -/
theorem contMDiff_coind_of_mem_smoothLocallyFinitePart
    (p : P →* G) (k : K →* G) (σ : Representation ℂ P V)
    (hσ : ∀ v : V, ContMDiff IP 𝓘(ℝ, V) ∞ (fun a : P ↦ σ a v))
    (hfac : LieGroups.Manifold.HasContMDiffLocalSections (IP.prod IK) IG ∞
      (fun u : P × K ↦ p u.1 * k u.2))
    (f : coindV p σ)
    (hf : f ∈ smoothLocallyFinitePart IK ((coind p σ).comp k)) :
    ContMDiff IG 𝓘(ℝ, V) ∞ f.val :=
  contMDiff_coind_of_smooth_evaluations p k σ (fun f _ ↦ hσ (f.val 1)) hfac f hf

/-- For arbitrary normed complex coefficients, a compact-finite induced
function that is smooth on the full group has a smooth compact orbit.
Continuous scalar evaluations separate vectors in each finite-dimensional
invariant space of such functions. -/
theorem mem_smoothLocallyFinitePart_coind_of_contMDiff
    [LieGroup IG ∞ G]
    (p : P →* G) (k : K →* G) (σ : Representation ℂ P V)
    (hk : ContMDiff IK IG ∞ k)
    (f : coindV p σ) (hf : ContMDiff IG 𝓘(ℝ, V) ∞ f.val)
    (hfK : f ∈ kFiniteVectors ((coind p σ).comp k)) :
    f ∈ smoothLocallyFinitePart IK ((coind p σ).comp k) := by
  let ρ := (coind p σ).comp k
  obtain ⟨U, hfU, hU⟩ := hfK
  let A : Subrepresentation ρ :=
    { toSubmodule :=
      { carrier := {g | ContMDiff IG 𝓘(ℝ, V) ∞ g.val}
        zero_mem' := contMDiff_const
        add_mem' := fun hg hh ↦ hg.add hh
        smul_mem' := fun c g hg ↦
          (ContinuousLinearMap.lsmul ℝ ℂ c : V →L[ℝ] V).contMDiff.comp hg }
      apply_mem_toSubmodule := fun a g hg ↦ hg.comp (contMDiff_id.mul contMDiff_const) }
  let S := U ⊓ A
  have hSU : S.toSubmodule ≤ U.toSubmodule :=
    show S ≤ U from inf_le_left
  let i : S.toSubmodule →ₗ[ℂ] U.toSubmodule := Submodule.inclusion hSU
  let : FiniteDimensional ℂ U.toSubmodule := hU
  let : AddCommGroup S.toSubmodule :=
    Submodule.addCommGroup (R := ℂ) (M := coindV p σ) S.toSubmodule
  have hS : Module.Finite ℂ S.toSubmodule :=
    FiniteDimensional.of_injective (K := ℂ) (V := S.toSubmodule) (V₂ := U.toSubmodule)
      i (Submodule.inclusion_injective hSU)
  let : Module.Finite ℂ S.toSubmodule := hS
  let : Module.Free ℂ S.toSubmodule := Module.Free.of_divisionRing ℂ S.toSubmodule
  let b := Module.finBasis ℂ S.toSubmodule
  refine ⟨S, ⟨hfU, hf⟩, hS, ?_⟩
  apply (isSmoothFiniteRepresentation_iff_contMDiff (I := IK) hS
    S.toRepresentation b.equivFun).mpr
  intro w
  let L (j : G × (V →L[ℂ] ℂ)) : S.toSubmodule →ₗ[ℂ] ℂ :=
    j.2.toLinearMap.comp ((LinearMap.proj j.1).comp ((coindV p σ).subtype.comp S.toSubmodule.subtype))
  have hker : (⨅ j, LinearMap.ker (L j)) ≤ ⊥ := by
    intro u hu
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change u.val.val x = 0
    by_contra hn
    obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℂ (u.val.val x) (norm_ne_zero_iff.mpr hn)
    have hz : ℓ (u.val.val x) = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hu (x, ℓ))
    exact hn (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp (hℓ.symm.trans hz)))
  apply contMDiff_pi_space.mpr
  intro j
  let l := b.coord j
  change ContMDiff IK 𝓘(ℝ, ℂ) ∞ (fun a : K ↦ l (S.toRepresentation a w))
  have hl : l ∈ Submodule.span ℂ (Set.range L) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker (hker.trans bot_le)
  refine Submodule.span_induction (p := fun m _ ↦
    ContMDiff IK 𝓘(ℝ, ℂ) ∞ (fun a : K ↦ m (S.toRepresentation a w)))
    ?_ ?_ ?_ ?_ hl
  · rintro _ ⟨⟨x, ℓ⟩, rfl⟩
    have hw : ContMDiff IG 𝓘(ℝ, V) ∞ w.val.val := w.property.2
    exact (ℓ.restrictScalars ℝ).contMDiff.comp (hw.comp (contMDiff_const.mul hk))
  · exact contMDiff_const
  · exact fun _ _ _ _ hm hn ↦ hm.add hn
  · intro c m _ hm
    let C : ℂ →L[ℝ] ℂ :=
      ((c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ).toContinuousLinearMap
    exact C.contMDiff.comp hm

/-- Smooth local factorizations identify the two conditions of smoothness
on the full group and smoothness of the finite-dimensional compact orbit. -/
theorem mem_smoothLocallyFinitePart_coind_iff
    [LieGroup IG ∞ G]
    (p : P →* G) (k : K →* G) (σ : Representation ℂ P V)
    (hk : ContMDiff IK IG ∞ k)
    (hσ : ∀ v : V, ContMDiff IP 𝓘(ℝ, V) ∞ (fun a : P ↦ σ a v))
    (hfac : LieGroups.Manifold.HasContMDiffLocalSections (IP.prod IK) IG ∞
      (fun u : P × K ↦ p u.1 * k u.2))
    (f : coindV p σ) :
    f ∈ smoothLocallyFinitePart IK ((coind p σ).comp k) ↔
      ContMDiff IG 𝓘(ℝ, V) ∞ f.val ∧ f ∈ kFiniteVectors ((coind p σ).comp k) := by
  constructor
  · intro hf
    have hglobal := contMDiff_coind_of_mem_smoothLocallyFinitePart p k σ hσ hfac f hf
    obtain ⟨U, hfU, hU, _⟩ := hf
    exact ⟨hglobal, ⟨U, hfU, hU⟩⟩
  · rintro ⟨hf, hfK⟩
    exact mem_smoothLocallyFinitePart_coind_of_contMDiff p k σ hk f hf hfK

section Restriction

omit [TopologicalSpace P] [TopologicalSpace K] in
/-- The smooth compact-finite part of equivariant sections with normed,
possibly infinite-dimensional coefficients. -/
def smoothCompactFiniteSections [LieGroup IG ∞ G]
    (p : P →* G) (k : K →* G) (σ : Representation ℂ P V) :
    Subrepresentation ((coind p σ).comp k) where
  toSubmodule :=
    { carrier := {f | ContMDiff IG 𝓘(ℝ, V) ∞ f.val ∧
        f ∈ kFiniteVectors ((coind p σ).comp k)}
      zero_mem' := ⟨contMDiff_const, (kFiniteVectors _).toSubmodule.zero_mem⟩
      add_mem' := fun hf hg ↦
        ⟨hf.1.add hg.1, (kFiniteVectors _).toSubmodule.add_mem hf.2 hg.2⟩
      smul_mem' := fun c _ hf ↦
        ⟨((ContinuousLinearMap.lsmul ℝ ℂ c : V →L[ℝ] V).contMDiff.comp hf.1),
          (kFiniteVectors _).toSubmodule.smul_mem c hf.2⟩ }
  apply_mem_toSubmodule a _ hf :=
    ⟨hf.1.comp contMDiff_mul_right, (kFiniteVectors _).apply_mem_toSubmodule a hf.2⟩

section Homomorphisms

variable {C : Type*} [Group C]
  (p : P →* G) (k : K →* G) (j : C →* P) (i : C →* K)
  (hcomm : ∀ c, p (j c) = k (i c)) (σ : Representation ℂ P V)

private def restrictCoinducedHom :
    IntertwiningMap ((coind p σ).comp k) (coind i (σ.comp j)) where
  toLinearMap :=
    { toFun f := ⟨fun u ↦ f.val (k u), fun c u ↦ by
        change f.val (k (i c * u)) = σ (j c) (f.val (k u))
        rw [map_mul, ← hcomm]
        exact f.property (j c) (k u)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  isIntertwining' a := by
    ext f u
    exact congrArg f.val (k.map_mul u a).symm

private theorem restrictCoinducedHom_bijective
    (hC : ∀ (a : P) (u : K), p a = k u → ∃ c, j c = a ∧ i c = u)
    (hPK : ∀ g : G, ∃ a : P, ∃ u : K, p a * k u = g) :
    Bijective (restrictCoinducedHom p k j i hcomm σ) := by
  let R := restrictCoinducedHom p k j i hcomm σ
  constructor
  · intro f f' h
    apply Subtype.ext
    funext g
    obtain ⟨a, u, rfl⟩ := hPK g
    rw [f.property a (k u), f'.property a (k u)]
    exact congrArg (σ a) (congrArg (fun b : coindV i (σ.comp j) ↦ b.val u) h)
  · classical
    choose a u h using hPK
    intro F
    have hvalue (a₁ a₂ : P) (u₁ u₂ : K) (he : p a₁ * k u₁ = p a₂ * k u₂) :
        σ a₁ (F.val u₁) = σ a₂ (F.val u₂) := by
      have hd : p (a₁⁻¹ * a₂) = k (u₁ * u₂⁻¹) := by
        apply mul_right_cancel (b := k u₂)
        simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one]
        rw [← he, inv_mul_cancel_left]
      obtain ⟨c, hcP, hcK⟩ := hC _ _ hd
      have hP : a₁ * j c = a₂ := by rw [hcP, mul_inv_cancel_left]
      have hK : i c * u₂ = u₁ := by rw [hcK, inv_mul_cancel_right]
      calc
        _ = σ a₁ (F.val (i c * u₂)) := congrArg (fun x ↦ σ a₁ (F.val x)) hK.symm
        _ = σ a₁ (σ (j c) (F.val u₂)) := congrArg (σ a₁) (F.property c u₂)
        _ = _ := by rw [← Module.End.mul_apply, ← map_mul, hP]
    let f : coindV p σ := ⟨fun g ↦ σ (a g) (F.val (u g)), fun b g ↦ by
      have he : p (a (p b * g)) * k (u (p b * g)) = p (b * a g) * k (u g) := by
        rw [h, map_mul, mul_assoc, h]
      exact (hvalue _ _ _ _ he).trans (by rw [map_mul, Module.End.mul_apply])⟩
    refine ⟨f, Subtype.ext (funext fun v ↦ ?_)⟩
    change σ (a (k v)) (F.val (u (k v))) = F.val v
    have he : p (a (k v)) * k (u (k v)) = p 1 * k v := by rw [h, map_one, one_mul]
    simpa only [map_one, Module.End.one_apply] using hvalue _ _ _ _ he

include hcomm in
/-- The compact restriction isomorphism requires smooth inducing orbit maps
only for the vectors finite under the common compact inducing group. -/
theorem exists_smoothCompactFinite_restriction_of_finite_inducing [LieGroup IG ∞ G]
    (hC : ∀ (a : P) (u : K), p a = k u → ∃ c, j c = a ∧ i c = u)
    (hk : ContMDiff IK IG ∞ k)
    (hσ : ∀ v ∈ kFiniteVectors (σ.comp j), ContMDiff IP 𝓘(ℝ, V) ∞ (fun a : P ↦ σ a v))
    (hfac : LieGroups.Manifold.HasContMDiffLocalSections (IP.prod IK) IG ∞
      (fun u : P × K ↦ p u.1 * k u.2)) :
    let S := smoothCompactFiniteSections (IG := IG) p k σ
    let T := smoothLocallyFinitePart IK (coind i (σ.comp j))
    ∃ e : Representation.Equiv S.toRepresentation T.toRepresentation,
      ∀ f u, (e f).val.val u = f.val.val (k u) := by
  dsimp only
  let R := restrictCoinducedHom p k j i hcomm σ
  have he (f : coindV p σ) (hf : f ∈ kFiniteVectors ((coind p σ).comp k)) :
      ContMDiff IP 𝓘(ℝ, V) ∞ (fun a : P ↦ σ a (f.val 1)) := by
    have hv := coinduced_value_mem_kFiniteVectors i (R f) (map_mem_kFiniteVectors R hf) 1
    change f.val (k 1) ∈ kFiniteVectors (σ.comp j) at hv
    rw [map_one] at hv
    exact hσ _ hv
  have hs : smoothCompactFiniteSections (IG := IG) p k σ =
      smoothLocallyFinitePart IK ((coind p σ).comp k) := by
    ext f
    constructor
    · rintro ⟨hf, hK⟩
      exact mem_smoothLocallyFinitePart_coind_of_contMDiff p k σ hk f hf hK
    · intro hf
      refine ⟨contMDiff_coind_of_smooth_evaluations p k σ he hfac f hf, ?_⟩
      obtain ⟨U, hU, hfin, _⟩ := hf
      exact ⟨U, hU, hfin⟩
  rw [hs]
  have hPK (g : G) : ∃ a : P, ∃ u : K, p a * k u = g := by
    obtain ⟨⟨a, u⟩, h⟩ := hfac.surjective g
    exact ⟨a, u, h⟩
  have hR := restrictCoinducedHom_bijective p k j i hcomm σ hC hPK
  let F := ClassicalFPP.smoothPartIntertwiner IK R
  have hF : Bijective F := by
    constructor
    · intro f g h
      exact Subtype.ext (hR.1 (congrArg Subtype.val h))
    · intro g
      obtain ⟨f, hf⟩ := hR.2 g.val
      have hf' := (smoothPart_iff_of_injective (I := IK) R hR.1 f).mp
        (hf.symm ▸ g.property)
      exact ⟨⟨f, hf'⟩, Subtype.ext hf⟩
  exact ⟨F.ofBijective hF, fun _ _ ↦ rfl⟩

include hcomm in
/-- Suppose that the common inducing group covers the pairs with equal
images in the ambient group. The restriction isomorphism then holds for
the original parabolic and compact homomorphisms, with their own real
Lie-group structures. -/
theorem exists_smoothCompactFinite_restriction_of_localSections [LieGroup IG ∞ G]
    (hC : ∀ (a : P) (u : K), p a = k u → ∃ c, j c = a ∧ i c = u)
    (hk : ContMDiff IK IG ∞ k)
    (hσ : ∀ v : V, ContMDiff IP 𝓘(ℝ, V) ∞ (fun a : P ↦ σ a v))
    (hfac : LieGroups.Manifold.HasContMDiffLocalSections (IP.prod IK) IG ∞
      (fun u : P × K ↦ p u.1 * k u.2)) :
    let S := smoothCompactFiniteSections (IG := IG) p k σ
    let T := smoothLocallyFinitePart IK (coind i (σ.comp j))
    ∃ e : Representation.Equiv S.toRepresentation T.toRepresentation,
      ∀ f u, (e f).val.val u = f.val.val (k u) :=
  exists_smoothCompactFinite_restriction_of_finite_inducing p k j i hcomm σ hC hk
    (fun v _ ↦ hσ v) hfac

end Homomorphisms

variable (IP' : ModelWithCorners ℝ EP HP) (IK' : ModelWithCorners ℝ EK HK)
  (IG' : ModelWithCorners ℝ EG HG) [LieGroup IG' ∞ G]
  (P' K' : Subgroup G) [ChartedSpace HP P'] [ChartedSpace HK K']

/-- Restriction to the compact subgroup identifies the compact-finite smooth
sections on the full group with the smooth locally finite part of coinduction
from the compact intersection. -/
theorem exists_smoothFiniteCoinduced_restriction_of_localSections
    (σ : Representation ℂ P' V)
    (hk : ContMDiff IK' IG' ∞ K'.subtype)
    (hσ : ∀ v : V, ContMDiff IP' 𝓘(ℝ, V) ∞ (fun a : P' ↦ σ a v))
    (hfac : LieGroups.Manifold.HasContMDiffLocalSections (IP'.prod IK') IG' ∞
      (fun u : P' × K' ↦ (u.1 : G) * (u.2 : G))) :
    let S := smoothCompactFiniteSections (IG := IG') P'.subtype K'.subtype σ
    let T := smoothLocallyFinitePart IK'
      (coind (P'.comap K'.subtype).subtype (σ.comp (K'.subtype.subgroupComap P')))
    ∃ e : Representation.Equiv S.toRepresentation T.toRepresentation,
      ∀ f k, (e f).val.val k = f.val.val (k : G) := by
  refine exists_smoothCompactFinite_restriction_of_localSections
    P'.subtype K'.subtype (K'.subtype.subgroupComap P') (P'.comap K'.subtype).subtype
    (fun _ ↦ rfl) σ ?_ hk hσ hfac
  intro a u e
  exact ⟨⟨u, show (u : G) ∈ P' from (congrArg (· ∈ P') e).mp a.property⟩, Subtype.ext e.symm, rfl⟩

end Restriction

end ClassicalFPP
