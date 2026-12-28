import ClassicalFPP.NilradicalCohomologyFiltration
import ClassicalFPP.CompactRelativeTangentTrace
import ClassicalFPP.OppositeInducedCompactFreeness

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (P.k.comap Q.u.incl).toSubmodule
local notation "R" => Q.noncompactRadicalDegree

/-- The transverse quotient is identified with the noncompact summand of the nilradical. -/
def transverseRadicalEquivNoncompact : T ≃ₗ[ℂ] Q.noncompactRadicalSubspace :=
  (N).toSubmodule.quotientEquivOfIsCompl _ Q.isCompl_radical_compact_noncompact

theorem transverseRadical_finrank : Module.finrank ℂ T = R :=
  (Q.transverseRadicalEquivNoncompact).finrank_eq

/-- The inclusion of the noncompact summand gives a section of the transverse quotient. -/
def transverseRadicalSection : T →ₗ[ℂ] Q.u :=
  Q.noncompactRadicalSubspace.subtype.comp Q.transverseRadicalEquivNoncompact.toLinearMap

@[simp] theorem transverseRadicalSection_mkQ (t : T) :
    (N).toSubmodule.mkQ (Q.transverseRadicalSection t) = t :=
  Submodule.mk_quotientEquivOfIsCompl_apply Q.isCompl_radical_compact_noncompact t

/-- The compact nilradical acts on the transverse quotient by trace-free endomorphisms. -/
theorem compactRadical_quotientAdjoint_trace_eq_zero (x : N) :
    LinearMap.trace ℂ T (quotientAdjointLieHom (N) x) = 0 := by
  let j : Q.u →ₗ⁅ℂ⁆ Q.q := LieSubalgebra.inclusion Q.radical_le_parabolic
  have e : LieAlgebra.ad ℂ Q.u (x : Q.u) = Q.radicalAction (j x) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact (Q.radical_lie (j x) y).symm
  have h := trace_quotientAdjoint_add (N) x
  rw [Q.compactRadical_ad_trace_eq_zero x, zero_add, e,
    Q.trace_radicalAction_eq_zero (j x) x.val.property] at h
  exact h

variable (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)

local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation "E" => Q.nilradicalCochainEval hB X
local notation "F" => Q.nilradicalCochainFiltration hB X
local notation "L" => (⋀[ℂ]^R T)

set_option maxHeartbeats 850000 in
/-- On the top transverse exterior degree the coefficient action is solely
the action on values, because the determinant line has zero nilradical action. -/
theorem compactRadicalCochainCoefficient_top_apply (x : N) (f : L →ₗ[ℂ] X.V) (t : L) :
    Q.compactRadicalCochainCoefficient X R x f t = X.action (Q.u.incl x) (f t) := by
  change X.action (Q.u.incl x) (f t) -
    f (exteriorAction (quotientAdjointLieHom (N) x) R t) = _
  have he (r : ℕ) (hr : r = Module.finrank ℂ T) (v : ⋀[ℂ]^r T) :
      exteriorAction (quotientAdjointLieHom (N) x) r v = 0 := by
    subst r
    exact (topExteriorAction_eq_trace (quotientAdjointLieHom (N) x) v).trans (by
      simp only [Q.compactRadical_quotientAdjoint_trace_eq_zero, zero_smul])
  rw [he R Q.transverseRadical_finrank.symm t, map_zero, sub_zero]

set_option maxHeartbeats 800000 in
/-- The filtration vanishes strictly above the dimension of the noncompact radical. -/
theorem nilradicalCochainFiltration_eq_bot_above (n p : ℕ) (hp : R < p) :
    F n p = ⊥ := by
  have hbot (p : ℕ) (hn : n < p) : F n p = ⊥ := by
    change (transverseCochainFiltration (N).toSubmodule n p).comap (E n).toLinearMap = ⊥
    rw [transverseCochainFiltration_eq_bot_of_gt _ hn]
    exact LinearMap.ker_eq_bot.mpr (E n).injective
  have h (k : ℕ) : ∀ p, n < p + k → R < p → F n p = ⊥ := by
    induction k with
    | zero =>
        intro p hn _
        exact hbot p (by simpa only [Nat.add_zero] using hn)
    | succ k ih =>
        intro p hn hp
        by_cases hnp : n < p
        · exact hbot p hnp
        have hnext : F n (p + 1) = ⊥ := ih (p + 1) (by omega) (by omega)
        obtain ⟨a, ha⟩ : ∃ a, n = a + p := ⟨n - p, by omega⟩
        subst n
        apply le_antisymm ?_ bot_le
        intro z hz
        have hq : Module.finrank ℂ T < p := by rwa [Q.transverseRadical_finrank]
        let _ : FiniteDimensional ℂ (⋀[ℂ]^p T) :=
          Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower p)
        let _ : Subsingleton (⋀[ℂ]^p T) :=
          (Module.finrank_eq_zero_iff_of_free ℂ _).mp (by
            rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hq])
        have hm : mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection
            a p (E (a + p) z) = 0 := by
          apply AlternatingMap.ext
          intro v
          apply LinearMap.ext
          intro t
          rw [show t = 0 from Subsingleton.elim _ _, map_zero, AlternatingMap.zero_apply,
            LinearMap.zero_apply]
        have hz' := (Q.nilradicalMixedRestriction_eq_zero_iff hB X Q.transverseRadicalSection
          (Q.transverseRadicalSection_mkQ) a p hz).mp hm
        rw [hnext] at hz'
        exact hz'
  exact h (n + 1) p (by omega) hp

include hB in
private theorem topMixedRestriction_detects_zero (a : ℕ) (f : Cochain Q.u X.V (a + R))
    (hf : f ∈ transverseCochainFiltration (N).toSubmodule (a + R) R)
    (hm : mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection a R f = 0) :
    f = 0 := by
  let z := (E (a + R)).symm f
  have e : E (a + R) z = f := (E (a + R)).apply_symm_apply f
  have hz : z ∈ F (a + R) R := show E (a + R) z ∈ _ from e.symm ▸ hf
  have hz' := (Q.nilradicalMixedRestriction_eq_zero_iff hB X Q.transverseRadicalSection
    Q.transverseRadicalSection_mkQ a R hz).mp
    ((congrArg (fun g ↦ mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection
      a R g) e).trans hm)
  rw [Q.nilradicalCochainFiltration_eq_bot_above hB X _ _ (Nat.lt_succ_self _), Submodule.mem_bot] at hz'
  exact e.symm.trans (by rw [hz', map_zero])

private theorem differential_zero_apply {W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] (ρ : W →ₗ[ℂ] Module.End ℂ V)
    (b : W →ₗ[ℂ] W →ₗ[ℂ] W) (f : Cochain W V 0) (v : Fin 1 → W) :
    differential ρ b 0 f v = ρ (v 0) (f 0) := by
  change actionDifferential ρ f v = _
  rw [actionDifferential_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul,
    show (0 : Fin 1).removeNth v = 0 from Subsingleton.elim _ _]

set_option maxHeartbeats 700000 in
private theorem topCompactCoboundary_zero_iff (f : Cochain N (L →ₗ[ℂ] X.V) 0) :
    differential (Q.compactRadicalCochainCoefficient X R).toLinearMap
        (LieAlgebra.ad ℂ N).toLinearMap 0 f = 0 ↔
      ∀ (x : N) (t : L), X.action (Q.u.incl x) (f 0 t) = 0 := by
  let δ := differential (Q.compactRadicalCochainCoefficient X R).toLinearMap
    (LieAlgebra.ad ℂ N).toLinearMap 0 f
  have h (v : Fin 1 → N) (t : L) :
      δ v t = X.action (Q.u.incl (v 0)) (f 0 t) :=
    (congrArg (fun M : L →ₗ[ℂ] X.V ↦ M t)
      (differential_zero_apply (Q.compactRadicalCochainCoefficient X R).toLinearMap
        (LieAlgebra.ad ℂ N).toLinearMap f v)).trans
      (Q.compactRadicalCochainCoefficient_top_apply X (v 0) (f 0) t)
  change δ = 0 ↔ _
  constructor
  · intro hz x t
    exact (h (fun _ ↦ x) t).symm.trans
      (congrArg (fun f : Cochain N (L →ₗ[ℂ] X.V) 1 ↦ f (fun _ ↦ x) t) hz)
  · intro hz
    apply AlternatingMap.ext
    intro v
    apply LinearMap.ext
    intro t
    exact (h v t).trans (hz (v 0) t)

set_option maxHeartbeats 1200000 in
/-- In total degree equal to the noncompact dimension, a cochain in the
top filtration term is closed exactly when its determinant coefficient
takes values invariant under the compact nilradical. -/
theorem topNilradicalCycle_iff (z : ((J).term (0 + R)).V) (hz : z ∈ F (0 + R) R) :
    (J).d (0 + R) z = 0 ↔
      ∀ (x : N) (t : L), X.action (Q.u.incl x)
        (mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection
          0 R (E (0 + R) z) 0 t) = 0 := by
  let e : Cochain Q.u X.V (0 + R + 1) ≃ₗ[ℂ] Cochain Q.u X.V (1 + R) :=
    AlternatingMap.domDomCongrₗ ℂ (finCongr (Nat.add_right_comm 0 1 R).symm)
  let w := E (0 + R + 1) ((J).d (0 + R) z)
  let f := mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection 0 R (E (0 + R) z)
  have hδ : mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection 1 R (e w) =
      differential (Q.compactRadicalCochainCoefficient X R).toLinearMap
        (LieAlgebra.ad ℂ N).toLinearMap 0 f :=
    Q.nilradicalDifferential_mixedRestriction hB X Q.transverseRadicalSection
      Q.transverseRadicalSection_mkQ 0 R hz
  change (J).d (0 + R) z = 0 ↔ ∀ (x : N) (t : L), X.action (Q.u.incl x) (f 0 t) = 0
  refine Iff.trans ?_ (Q.topCompactCoboundary_zero_iff X f)
  rw [← hδ]
  constructor
  · intro h
    have hw : w = 0 := (congrArg (fun t ↦ E (0 + R + 1) t) h).trans (map_zero _)
    let M := mixedCochainRestriction (V := X.V) (N).incl.toLinearMap Q.transverseRadicalSection 1 R
    have h₁ : e w = 0 := (congrArg (fun v ↦ e v) hw).trans (map_zero _)
    exact (congrArg (fun v ↦ M v) h₁).trans (map_zero _)
  · intro hm
    have hw : w ∈ transverseCochainFiltration (N).toSubmodule (0 + R + 1) R :=
      Q.nilradicalDifferential_mem_filtration hB X (0 + R) R hz
    have hw' : e w ∈ transverseCochainFiltration (N).toSubmodule (1 + R) R :=
      domDomCongr_mem_transverseCochainFiltration (N).toSubmodule _ hw
    have hz' := Q.topMixedRestriction_detects_zero hB X 1 (e w) hw' hm
    apply (E (0 + R + 1)).injective
    apply e.injective
    exact hz'.trans ((congrArg (fun v ↦ e v) (map_zero (E (0 + R + 1)))).trans (map_zero _)).symm

set_option maxHeartbeats 800000 in
/-- A determinant coefficient taking values in compact nilradical invariants
gives a closed cochain in the top filtration term. -/
theorem exists_topNilradicalCycle (f : L →ₗ[ℂ] X.V)
    (hf : ∀ (x : N) (t : L), X.action (Q.u.incl x) (f t) = 0) :
    ∃ z : ((J).term (0 + R)).V, z ∈ F (0 + R) R ∧ (J).d (0 + R) z = 0 ∧
      mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection 0 R
        (E (0 + R) z) 0 = f := by
  let g : Cochain N (L →ₗ[ℂ] X.V) 0 := AlternatingMap.constOfIsEmpty ℂ N (Fin 0) f
  obtain ⟨z, hz, hzg⟩ := Q.exists_nilradicalCochain_of_mixedRestriction hB X
    Q.transverseRadicalSection Q.transverseRadicalSection_mkQ 0 R g
  have e := congrArg (fun u : Cochain N (L →ₗ[ℂ] X.V) 0 ↦ u 0) hzg
  change _ = f at e
  refine ⟨z, hz, (Q.topNilradicalCycle_iff hB X z hz).mpr ?_, e⟩
  intro x t
  exact (congrArg (fun v : L →ₗ[ℂ] X.V ↦ X.action (Q.u.incl x) (v t)) e).trans (hf x t)

end ClassicalFPP.ProperThetaStableParabolic
