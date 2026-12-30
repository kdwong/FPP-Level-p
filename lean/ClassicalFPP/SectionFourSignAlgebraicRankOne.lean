import ClassicalFPP.SectionFourTrivialAlgebraicRankOne
import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.OrdinaryCompactLeviRestriction

/-! The low-weight rank-one calculation for algebraic pair morphisms. -/

noncomputable section

open CategoryTheory Module ClassicalFPP.SectionFour.RealPlane
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

/-- The low degrees needed for a two-line exchange. The end degrees at
rank one are contained in the same sets, with the given parity. -/
def signRankOneCompactIndices (a : ℤ) : Set ℤ :=
  if a = 0 then {-1, 0, 1} else {-1, 0}

/-- The algebraic rank-one operator at positive exponent is uniquely
determined by its inducing evaluation on the normalizing compact line.
This compares the normalized Knapp--Stein operator with a separately
constructed algebraic rank-one morphism. -/
theorem signRankOne_morphism_unique_of_normalized_evaluation
    {X X' : Representations.{u} P} (A₁ A₂ : X ⟶ X') (j : planeLie →ₗ⁅ℂ⁆ g)
    (a : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) (u : ℝ) (hu : 0 < u)
    (ε : X.V →ₗ[ℂ] ℂ) (ε' : X'.V →ₗ[ℂ] ℂ)
    (hp : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε.comp (X.action (j Y)) = (((u : ℂ) + 1) * Y.val 0 0) • ε) :
    let H := X.action (j planeH)
    let H' := X'.action (j planeH)
    let w (r : ℤ) := ((a + 2 * r : ℤ) : ℂ)
    (⨆ r : ℤ, H.eigenspace (w r)) = ⊤ →
    (∀ r : ℤ, Function.Bijective (ε.comp (H.eigenspace (w r)).subtype)) →
    Function.Injective (ε'.comp (H'.eigenspace (w 0)).subtype) →
    (∀ x ∈ H.eigenspace (w 0), ε' (Representations.linearMap A₁ x) = ε' (Representations.linearMap A₂ x)) →
    A₁ = A₂ := by
  intro H H' w hspan hev hev' hnorm
  obtain ⟨e, he, hH⟩ := exists_rankOneCompact_basis_of_evaluation a H ε hspan hev
  let Γ := X.action.comp j
  let Γ' := X'.action.comp j
  obtain ⟨hE, hF⟩ := rankOneCompact_actions_of_upper_triangular_evaluation a u e Γ ε he hH hp
  let z := e (rankOneCompactWeightVector 0)
  have hz : z ∈ H.eigenspace (w 0) := by
    apply Module.End.mem_eigenspace_iff.mpr
    have h := LinearMap.congr_fun hH (rankOneCompactWeightVector 0)
    change H (e (rankOneCompactWeightVector 0)) =
      e (rankOneCompactCartan a (rankOneCompactWeightVector 0)) at h
    rw [rankOneCompactCartan_weightVector, map_smul] at h
    exact h
  have hz' (A : X ⟶ X') : Representations.linearMap A z ∈ H'.eigenspace (w 0) := by
    apply Module.End.mem_eigenspace_iff.mpr
    have h : Representations.linearMap A (H z) = H' (Representations.linearMap A z) :=
      (Representations.morphism_intertwines A).1 (j planeH) z
    rw [← h, Module.End.mem_eigenspace_iff.mp hz, map_smul]
  have hn : Representations.linearMap A₁ z = Representations.linearMap A₂ z := by
    have h : (⟨Representations.linearMap A₁ z, hz' A₁⟩ : H'.eigenspace (w 0)) =
        ⟨Representations.linearMap A₂ z, hz' A₂⟩ := hev' (hnorm z hz)
    exact congrArg Subtype.val h
  have hstep (A : X ⟶ X') (Y : planeLie) (B : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))
      (hB : (Γ Y).comp e.toLinearMap = e.toLinearMap.comp B) :
      ((Representations.linearMap A).comp e.toLinearMap).comp B =
        (Γ' Y).comp ((Representations.linearMap A).comp e.toLinearMap) := by
    apply LinearMap.ext
    intro v
    change Representations.linearMap A (e (B v)) =
      X'.action (j Y) (Representations.linearMap A (e v))
    have hv : X.action (j Y) (e v) = e (B v) := LinearMap.congr_fun hB v
    exact (congrArg (fun x : X.V ↦ Representations.linearMap A x) hv.symm).trans
      ((Representations.morphism_intertwines A).1 (j Y) (e v))
  have hAe := rankOneCompact_hom_eq_of_lowest a ha u hu (Γ' planeE) (Γ' planeF)
    ((Representations.linearMap A₁).comp e.toLinearMap) ((Representations.linearMap A₂).comp e.toLinearMap)
    (hstep A₁ planeE _ hE) (hstep A₂ planeE _ hE)
    (hstep A₁ planeF _ hF) (hstep A₂ planeF _ hF) hn
  apply Representations.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := e.surjective x
  exact LinearMap.congr_fun hAe v

/-- The normalized algebraic rank-one morphism is injective on the
specified compact eigenspaces. The hypotheses are written in terms of
parabolic evaluation and the one-dimensional compact weight spaces. -/
theorem signRankOne_injOn_of_parabolicEvaluation
    {X X' : Representations.{u} P} (A₁ : X ⟶ X') (j : planeLie →ₗ⁅ℂ⁆ g)
    (a : ℤ) (ha : a = 0 ∨ a = 1) (u : ℝ) (hu : 1 < u)
    (ε : X.V →ₗ[ℂ] ℂ) (ε' : X'.V →ₗ[ℂ] ℂ)
    (hp : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε.comp (X.action (j Y)) = (((u : ℂ) + 1) * Y.val 0 0) • ε)
    (hp' : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε'.comp (X'.action (j Y)) = ((-(u : ℂ) + 1) * Y.val 0 0) • ε') :
    let H := X.action (j planeH)
    let H' := X'.action (j planeH)
    let w (r : ℤ) := ((a + 2 * r : ℤ) : ℂ)
    (⨆ r : ℤ, H.eigenspace (w r)) = ⊤ →
    (⨆ r : ℤ, H'.eigenspace (w r)) = ⊤ →
    (∀ r : ℤ, Function.Bijective (ε.comp (H.eigenspace (w r)).subtype)) →
    (∀ r : ℤ, Function.Bijective (ε'.comp (H'.eigenspace (w r)).subtype)) →
    (∀ x ∈ H.eigenspace (w 0), ε' (Representations.linearMap A₁ x) = ε x) →
    Set.InjOn (Representations.linearMap A₁)
      ((⨆ r ∈ signRankOneCompactIndices a, H.eigenspace (w r)) : Submodule ℂ X.V) := by
  intro H H' w hspan hspan' hev hev' hn
  obtain ⟨e, he, hH⟩ := exists_rankOneCompact_basis_of_evaluation a H ε hspan hev
  obtain ⟨f, hf, hH'⟩ := exists_rankOneCompact_basis_of_evaluation a H' ε' hspan' hev'
  let W (r : ℤ) := rankOneCompactWeightVector r
  have hweight (r : ℤ) : e (W r) ∈ H.eigenspace (w r) := by
    apply Module.End.mem_eigenspace_iff.mpr
    have h := LinearMap.congr_fun hH (W r)
    change H (e (W r)) = e (rankOneCompactCartan a (W r)) at h
    simpa only [W, rankOneCompactCartan_weightVector, map_smul] using h
  have hweight' (r : ℤ) : f (W r) ∈ H'.eigenspace (w r) := by
    apply Module.End.mem_eigenspace_iff.mpr
    have h := LinearMap.congr_fun hH' (W r)
    change H' (f (W r)) = f (rankOneCompactCartan a (W r)) at h
    simpa only [W, rankOneCompactCartan_weightVector, map_smul] using h
  let A := Representations.linearMap A₁
  have hnorm : A (e (W 0)) = f (W 0) := by
    have hmem : A (e (W 0)) ∈ H'.eigenspace (w 0) := by
      apply Module.End.mem_eigenspace_iff.mpr
      have h := Module.End.mem_eigenspace_iff.mp (hweight 0)
      have hA : A (H (e (W 0))) = H' (A (e (W 0))) :=
        (Representations.morphism_intertwines A₁).1 (j planeH) (e (W 0))
      rw [← hA, h, map_smul]
    have hε : ε' (A (e (W 0))) = ε' (f (W 0)) := by
      rw [hn _ (hweight 0), he, hf]
    have hvec : (⟨A (e (W 0)), hmem⟩ : H'.eigenspace (w 0)) = ⟨f (W 0), hweight' 0⟩ :=
      (hev' 0).injective hε
    exact congrArg Subtype.val hvec
  have hu₀ : (u : ℂ) + 1 ≠ 0 := by exact_mod_cast (show u + 1 ≠ 0 by linarith)
  have hu₁ : (u : ℂ) ≠ 1 := by exact_mod_cast hu.ne'
  have hu₂ : (u : ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by linarith)
  let U := Submodule.span ℂ (rankOneCompactWeightVector '' signRankOneCompactIndices a)
  have hU : Set.InjOn A (e '' (U : Set (ℤ →₀ ℂ))) :=
    rankOneCompact_wall_injOn a ha (u : ℂ) hu₀ hu₁ hu₂ e f
      (X.action.comp j) (X'.action.comp j) ε ε' he hf hH hH' hp hp' A
      (fun Y ↦ LinearMap.ext ((Representations.morphism_intertwines A₁).1 (j Y))) hnorm
  apply hU.mono
  change (⨆ r ∈ signRankOneCompactIndices a, H.eigenspace (w r)) ≤ U.map e.toLinearMap
  refine iSup₂_le fun r hr x hx ↦ ?_
  have hε : (⟨x, hx⟩ : H.eigenspace (w r)) = ε x • ⟨e (W r), hweight r⟩ := by
    apply (hev r).injective
    change ε x = ε (ε x • e (W r))
    rw [map_smul, he, smul_eq_mul, mul_one]
  refine ⟨ε x • W r, U.smul_mem _ (Submodule.subset_span ⟨r, hr, rfl⟩), ?_⟩
  exact (e.map_smul _ _).trans (congrArg Subtype.val hε).symm

/-- Injectivity on the allowed weights implies injectivity on the local
compact multiplicity. Compact covariance here is the algebraic coaction
identity and its differential. -/
theorem signRankOne_compactMultiplicity_injective
    {X X' : Representations.{u} P} (A₁ : X ⟶ X')
    (h : AlgebraicGroupLieAlgebra ℂ A) (a : ℤ)
    {T : Type*} [AddCommGroup T] [Module ℂ T] (c : TauCeti.Comodule ℂ A T) :
    letI := c
    letI := X.coaction
    let D : Module.End ℂ T := TauCeti.Comodule.coactComponent (tangentFunctional A h) (M := T)
    let H := X.action (P.inclusion h)
    let w (r : ℤ) := ((a + 2 * r : ℤ) : ℂ)
    (⨆ r ∈ signRankOneCompactIndices a, D.eigenspace (w r)) = ⊤ →
    Set.InjOn (Representations.linearMap A₁)
      ((⨆ r ∈ signRankOneCompactIndices a, H.eigenspace (w r)) : Submodule ℂ X.V) →
    ∀ f g : TauCeti.Comodule.Hom ℂ A T X.V,
      (∀ v, Representations.linearMap A₁ (f v) = Representations.linearMap A₁ (g v)) → f = g := by
  intro D H w hspan hA f g hfg
  letI := c
  letI := X.coaction
  let U := ⨆ r ∈ signRankOneCompactIndices a, H.eigenspace (w r)
  have hmem (F : TauCeti.Comodule.Hom ℂ A T X.V) (v : T) : F v ∈ U := by
    have hFD (x : T) : F (D x) = H (F x) := by
      rw [show H = TauCeti.Comodule.coactComponent (tangentFunctional A h) from X.differential h]
      change F (LinearMap.tensorComponent (tangentFunctional A h) (c.coact x)) =
        LinearMap.tensorComponent (tangentFunctional A h) (X.coact (F x))
      rw [← F.map_coact_apply x, LinearMap.tensorComponent_map, LinearMap.comp_id]
      rfl
    have hle : (⨆ r ∈ signRankOneCompactIndices a, D.eigenspace (w r)) ≤ U.comap F.toLinearMap := by
      refine iSup₂_le fun r hr x hx ↦ ?_
      apply Submodule.mem_iSup_of_mem r
      apply Submodule.mem_iSup_of_mem hr
      apply Module.End.mem_eigenspace_iff.mpr
      change H (F x) = w r • F x
      rw [← hFD, Module.End.mem_eigenspace_iff.mp hx, map_smul]
    have hv : v ∈ (⊤ : Submodule ℂ T) := Submodule.mem_top
    exact hle (hspan.symm ▸ hv)
  apply TauCeti.Comodule.Hom.ext
  intro v
  exact hA (hmem f v) (hmem g v) (hfg v)

/-- The low-weight injectivity test for the actual normalized rank-one
morphism requires only source evaluation on the contributing weights.
The evaluation may take values in an arbitrary spectator fibre.
The kernel is stable under the two noncompact root operators. Each
non-normalizing weight in the stated range reaches the normalizing
weight by one such operator with nonzero evaluated coefficient. -/
theorem signRankOne_compactMultiplicity_injective_of_sourceEvaluation
    {X X' : Representations.{u} P} (A₁ : X ⟶ X') (j : planeLie →ₗ⁅ℂ⁆ g)
    (d : AlgebraicGroupLieAlgebra ℂ A) (hj : P.inclusion d = j planeH)
    (a : ℤ) (ha : a = 0 ∨ a = 1) (u : ℝ) (hu : 1 < u)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ε : X.V →ₗ[ℂ] W) (ε' : X'.V →ₗ[ℂ] W)
    (hp : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε.comp (X.action (j Y)) = (((u : ℂ) + 1) * Y.val 0 0) • ε)
    {T : Type*} [AddCommGroup T] [Module ℂ T] (c : TauCeti.Comodule ℂ A T) :
    letI := c
    letI := X.coaction
    let C : Module.End ℂ T := TauCeti.Comodule.coactComponent (tangentFunctional A d) (M := T)
    let H := X.action (j planeH)
    let w (r : ℤ) := ((a + 2 * r : ℤ) : ℂ)
    (⨆ k : ℤ, ⨆ _ : -2 ≤ k ∧ k ≤ 2, C.eigenspace (k : ℂ)) = ⊤ →
    (∀ (f : TauCeti.Comodule.Hom ℂ A T X.V) (k : ℤ),
      ∀ x ∈ C.eigenspace (k : ℂ), ε (f x) = 0 → f x = 0) →
    (∀ (f : TauCeti.Comodule.Hom ℂ A T X.V) (k : ℤ), k % 2 ≠ a →
      ∀ x ∈ C.eigenspace (k : ℂ), f x = 0) →
    (∀ x ∈ H.eigenspace (w 0), ε' (Representations.linearMap A₁ x) = ε x) →
    ∀ f g : TauCeti.Comodule.Hom ℂ A T X.V,
      (∀ v, Representations.linearMap A₁ (f v) = Representations.linearMap A₁ (g v)) → f = g := by
  intro C H w hspan hev hparity hnorm f g hfg
  letI := c
  letI := X.coaction
  let Γ := X.action.comp j
  let L := Representations.linearMap A₁
  have hbase (x : X.V) (hx : x ∈ H.eigenspace (w 0)) (hk : L x = 0) : ε x = 0 := by
    rw [← hnorm x hx, hk, map_zero]
  have hstable (Y : planeLie) (x : X.V) (hx : L x = 0) : L (Γ Y x) = 0 := by
    have hi : L (X.action (j Y) x) = X'.action (j Y) (L x) :=
      (Representations.morphism_intertwines A₁).1 (j Y) x
    exact hi.trans (by rw [hx, map_zero])
  have hshift (Y : planeLie) (b c : ℂ) (hY : ⁅planeH, Y⁆ = c • Y)
      (x : X.V) (hx : x ∈ H.eigenspace b) : Γ Y x ∈ H.eigenspace (b + c) := by
    apply Module.End.mem_eigenspace_iff.mpr
    have h := LinearMap.congr_fun (congrArg Γ hY) x
    simp only [LieHom.map_lie, map_smul, Ring.lie_def, Module.End.mul_eq_comp,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
    change H (Γ Y x) - Γ Y (H x) = c • Γ Y x at h
    rw [Module.End.mem_eigenspace_iff.mp hx, map_smul, sub_eq_iff_eq_add, ← add_smul] at h
    simpa only [add_comm c b] using h
  have hE := plane_sl2.lie_h_e_smul ℂ
  have hF : ⁅planeH, planeF⁆ = (-2 : ℂ) • planeF := by
    simpa only [neg_smul] using (plane_sl2.lie_lie_smul_f ℂ)
  have hnonzero : ((u : ℂ) - 1) / 2 ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hu))
  have hnonzero' : (u : ℂ) / 2 ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    exact_mod_cast (show u ≠ 0 by linarith)
  have hker (r : ℤ) (hr : r ∈ signRankOneCompactIndices a) (x : X.V)
      (hx : x ∈ H.eigenspace (w r)) (hk : L x = 0) : ε x = 0 := by
    have hcoeff := rankOne_evaluated_root_actions_on_fibre (u : ℂ) (w r) Γ ε hp x
      (Module.End.mem_eigenspace_iff.mp hx)
    have hzero : ε x = 0 := by
      rcases ha with ha | ha
      · have hr' : r = -1 ∨ r = 0 ∨ r = 1 := by
          simpa [signRankOneCompactIndices, ha] using hr
        rcases hr' with rfl | rfl | rfl
        · have hc : w (-1) + 2 = w 0 := by norm_num [w, ha]
          have h := hbase (Γ planeE x) (hc ▸ hshift planeE (w (-1)) 2 hE x hx)
            (hstable planeE x hk)
          have hc' : ((u : ℂ) + w (-1) + 1) / 2 = ((u : ℂ) - 1) / 2 := by
            norm_num [w, ha] <;> ring
          rw [hc'] at hcoeff
          have h' := hcoeff.1.symm.trans h
          exact (smul_eq_zero.mp h').resolve_left hnonzero
        · exact hbase x hx hk
        · have hc : w 1 + (-2) = w 0 := by norm_num [w, ha]
          have h := hbase (Γ planeF x) (hc ▸ hshift planeF (w 1) (-2) hF x hx)
            (hstable planeF x hk)
          have hc' : ((u : ℂ) - w 1 + 1) / 2 = ((u : ℂ) - 1) / 2 := by
            norm_num [w, ha] <;> ring
          rw [hc'] at hcoeff
          have h' := hcoeff.2.symm.trans h
          exact (smul_eq_zero.mp h').resolve_left hnonzero
      · have hr' : r = -1 ∨ r = 0 := by simpa [signRankOneCompactIndices, ha] using hr
        rcases hr' with rfl | rfl
        · have hc : w (-1) + 2 = w 0 := by norm_num [w, ha]
          have h := hbase (Γ planeE x) (hc ▸ hshift planeE (w (-1)) 2 hE x hx)
            (hstable planeE x hk)
          have hc' : ((u : ℂ) + w (-1) + 1) / 2 = (u : ℂ) / 2 := by
            norm_num [w, ha] <;> ring
          rw [hc'] at hcoeff
          have h' := hcoeff.1.symm.trans h
          exact (smul_eq_zero.mp h').resolve_left hnonzero'
        · exact hbase x hx hk
    exact hzero
  let F := f + (-1 : ℂ) • g
  have hF (v : T) : F v = f v - g v := by
    change f v + (-1 : ℂ) • g v = f v - g v
    rw [neg_one_smul, sub_eq_add_neg]
  have hFD (v : T) : F (C v) = H (F v) := by
    change F (C v) = X.action (j planeH) (F v)
    rw [← hj, show X.action (P.inclusion d) =
      TauCeti.Comodule.coactComponent (tangentFunctional A d) from X.differential d]
    change F (LinearMap.tensorComponent (tangentFunctional A d) (c.coact v)) =
      LinearMap.tensorComponent (tangentFunctional A d) (X.coact (F v))
    rw [← F.map_coact_apply v, LinearMap.tensorComponent_map, LinearMap.comp_id]
    rfl
  have hle : (⨆ k : ℤ, ⨆ _ : -2 ≤ k ∧ k ≤ 2, C.eigenspace (k : ℂ)) ≤ F.toLinearMap.ker := by
    refine iSup₂_le fun k hk v hv ↦ LinearMap.mem_ker.mpr ?_
    by_cases hm : k % 2 = a
    · let r := (k - a) / 2
      have hkr : a + 2 * r = k := by dsimp [r]; omega
      have hr : r ∈ signRankOneCompactIndices a := by
        rcases ha with ha | ha <;> simp [signRankOneCompactIndices, ha] <;> omega
      have hw : w r = (k : ℂ) := congrArg (fun t : ℤ ↦ (t : ℂ)) hkr
      refine hev F k v hv (hker r hr (F v) ?_ ?_)
      · apply Module.End.mem_eigenspace_iff.mpr
        rw [hw, ← hFD, Module.End.mem_eigenspace_iff.mp hv, map_smul]
      · rw [hF, map_sub, hfg v, sub_self]
    · exact hparity F k hm v hv
  ext v
  have hv : v ∈ (⊤ : Submodule ℂ T) := Submodule.mem_top
  have hz : F v = 0 := LinearMap.mem_ker.mp (hle (hspan.symm ▸ hv))
  exact sub_eq_zero.mp ((hF v).symm.trans hz)

end ClassicalFPP.SectionFour

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour ClassicalFPP.RationalComodule

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]

/-- The rank-one upper triangular evaluation identity follows from the
ordinary algebraic inducing differential, including the half-density. -/
theorem parameterEvaluation_rankOne_upperTriangular
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
    (e : Z.V ≃ₗ[ℂ] ℂ) (ξ : Module.Dual ℂ N.parabolicData.parabolic)
    (hξ : ∀ x z, e (Z.action (N.parabolicData.projection x) z) = ξ x * e z)
    (j : planeLie →ₗ⁅ℂ⁆ g)
    (hj : ∀ Y : planeLie, Y.val 1 0 = 0 → j Y ∈ N.parabolicData.parabolic)
    (u : ℂ) (hχ : ∀ (Y : planeLie) (hY : Y.val 1 0 = 0),
      let x : N.parabolicData.parabolic := ⟨j Y, hj Y hY⟩
      ξ x + (N.halfDensity.differential x + χ.differential x) = (u + 1) * Y.val 0 0) :
    let X := (N.parameterFunctor χ hP).obj Z
    let ε := e.toLinearMap.comp (N.parameterEvaluation hP χ Z)
    ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε.comp (X.action (j Y)) = ((u + 1) * Y.val 0 0) • ε := by
  intro X ε Y hY
  apply LinearMap.ext
  intro v
  let x : N.parabolicData.parabolic := ⟨j Y, hj Y hY⟩
  let ev := N.parameterEvaluation hP χ Z
  change e (ev (X.action x.val v)) = ((u + 1) * Y.val 0 0) * e (ev v)
  rw [N.parameterEvaluation_action hP χ Z x v, map_add, map_smul, hξ, smul_eq_mul,
    ← add_mul, hχ Y hY]

/-- When the active rank-one projection acts trivially on the fixed
spectators, the actual ordinary evaluation has the required
vector-valued upper triangular character. -/
theorem parameterEvaluation_rankOne_upperTriangular_fibre
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
    (j : planeLie →ₗ⁅ℂ⁆ g)
    (hj : ∀ Y : planeLie, Y.val 1 0 = 0 → j Y ∈ N.parabolicData.parabolic)
    (hZ : ∀ (Y : planeLie) (hY : Y.val 1 0 = 0) (z : Z.V),
      Z.action (N.parabolicData.projection ⟨j Y, hj Y hY⟩) z = 0)
    (u : ℂ) (hχ : ∀ (Y : planeLie) (hY : Y.val 1 0 = 0),
      let x : N.parabolicData.parabolic := ⟨j Y, hj Y hY⟩
      N.halfDensity.differential x + χ.differential x = (u + 1) * Y.val 0 0) :
    let X := (N.parameterFunctor χ hP).obj Z
    let ε := N.parameterEvaluation hP χ Z
    ∀ Y : planeLie, Y.val 1 0 = 0 →
      ε.comp (X.action (j Y)) = ((u + 1) * Y.val 0 0) • ε := by
  intro X ε Y hY
  apply LinearMap.ext
  intro v
  let x : N.parabolicData.parabolic := ⟨j Y, hj Y hY⟩
  change ε (X.action x.val v) = ((u + 1) * Y.val 0 0) • ε v
  rw [N.parameterEvaluation_action hP χ Z x v, hZ Y hY, zero_add, hχ Y hY]

/-- At an end or two-line wall, the normalized local map is injective
on restricted compact multiplicities of degrees at most two. The
inducing evaluation and the normalizing identity take values in the
entire inducing fibre, so the result includes arbitrary spectator
factors. -/
theorem parameterEvaluation_rankOneFactor_injective
    (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)
    (hχ : (χ.value : B) = 1) (hA : AlgebraicPointsSeparate A)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (T₁ : ℂˣ →* WithConv (A →ₐ[ℂ] ℂ))
    (hcover : ∀ k : WithConv (A →ₐ[ℂ] ℂ), ∃ (b : B →ₐ[ℂ] ℂ) (z : ℂˣ),
      k = WithConv.toConv (b.comp N.parabolicData.compact.coordinate.toAlgHom) * T₁ z)
    (b : B →ₐ[ℂ] ℂ) (hb : (T₁ (-1)).ofConv = b.comp N.parabolicData.compact.coordinate.toAlgHom)
    (a : ℤ) (ha : a = 0 ∨ a = 1)
    (hparity : ∀ w, atPoint b Z.coaction w = (-1 : ℂ) ^ a • w)
    (j : planeLie →ₗ⁅ℂ⁆ g) (d : AlgebraicGroupLieAlgebra ℂ A) (hd : P.inclusion d = j planeH)
    (t : ℝ) (ht : 1 < t)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V) :
    let X := (N.parameterFunctor χ hP).obj Z
    let ε := N.parameterEvaluation hP χ Z
    let C : Module.End ℂ V := letI := c; TauCeti.Comodule.coactComponent (tangentFunctional A d) (M := V)
    (∀ Y : planeLie, Y.val 1 0 = 0 →
      ε.comp (X.action (j Y)) = (((t : ℂ) + 1) * Y.val 0 0) • ε) →
    (⨆ k : ℤ, ⨆ _ : -2 ≤ k ∧ k ≤ 2, C.eigenspace (k : ℂ)) = ⊤ →
    (∀ (k : ℤ) (v : V), v ∈ C.eigenspace (k : ℂ) → ∀ z : ℂˣ,
      atPoint (T₁ z).ofConv c v = (z : ℂ) ^ k • v) →
    ∀ {X' : Representations.{u} P} (F : X ⟶ X') (ε' : X'.V →ₗ[ℂ] Z.V),
      (∀ x ∈ (X.action (j planeH)).eigenspace (a : ℂ),
        ε' (Representations.linearMap F x) = ε x) →
      letI := c
      letI := X.coaction
      ∀ f g : TauCeti.Comodule.Hom ℂ A V X.V,
        (∀ v, Representations.linearMap F (f v) = Representations.linearMap F (g v)) → f = g := by
  intro X ε C hp hC hweights X' F ε' hnorm
  letI := c
  letI := X.coaction
  have hev (k : ℤ) := N.parameterEvaluation_circleWeight_injective_of_compact_factorization
    hP χ Z hχ hA hspan T₁ hcover (fun z ↦ (z : ℂ) ^ k)
  have hweight (f : TauCeti.Comodule.Hom ℂ A V X.V)
      (k : ℤ) (v : V) (hv : v ∈ C.eigenspace (k : ℂ)) (z : ℂˣ) :
      atPoint (T₁ z).ofConv X.coaction (f v) = (z : ℂ) ^ k • f v := by
    have hn := atPoint_natural (T₁ z).ofConv (c := c) (d := X.coaction)
      f.toLinearMap f.map_coact v
    exact hn.trans
      ((congrArg (fun w : V ↦ f w) (hweights k v hv z)).trans
        (f.toLinearMap.map_smul ((z : ℂ) ^ k) v))
  refine signRankOne_compactMultiplicity_injective_of_sourceEvaluation
    F j d hd a ha t ht ε ε' hp c hC ?_ ?_ ?_
  · intro f k v hv h
    exact hev k (hweight f k v hv) (by intro z; rw [map_zero, smul_zero])
      (by simpa only [map_zero] using h)
  · intro f k hk v hv
    have hsign : ((-1 : ℂ) ^ k) ≠ (-1 : ℂ) ^ a := by
      rcases ha with rfl | rfl
      · have hn : ¬ Even k := fun he ↦ hk (Int.even_iff.mp he)
        rw [neg_one_zpow_eq_ite, if_neg hn]
        norm_num
      · have he : Even k := Int.even_iff.mpr (by omega)
        rw [neg_one_zpow_eq_ite, if_pos he]
        norm_num
    exact N.parameterEvaluation_circleWeight_eq_zero_of_parity hP χ Z
      hχ T₁ (fun z ↦ (z : ℂ) ^ k) (hev k) b hb _ hparity
      (by simpa only [Units.val_neg, Units.val_one] using hsign) _ (hweight f k v hv)
  · simpa using hnorm

end ClassicalFPP.OrdinaryInduction.NormalizedData
