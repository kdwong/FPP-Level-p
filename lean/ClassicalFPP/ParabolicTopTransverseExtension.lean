import ClassicalFPP.ParabolicNormalizedTopCohomology
import ClassicalFPP.TopTransverseCochainNaturality
import ClassicalFPP.TransverseCochainGradeIso

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1000000

open CategoryTheory CochainComplex.HomComplex LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (hB : AlgebraicPointsSeparate B)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "R" => Q.noncompactRadicalDegree
local notation "L" => ⋀[ℂ]^R T
local notation "b" => (LieAlgebra.ad ℂ Q.u).toLinearMap
local notation "bN" => (LieAlgebra.ad ℂ N).toLinearMap
local notation "j" => LieSubalgebra.inclusion Q.radical_le_parabolic
local notation "s" => Q.transverseRadicalSection
local notation "h" => Q.transverseRadicalSection_mkQ
local notation:max "F" U:arg n:arg c:arg => transverseCochainFiltration (V := U) (N).toSubmodule n c
local notation:max "res" U:arg a:arg c:arg => mixedCochainRestriction (V := U) (N).incl.toLinearMap (s) a c

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

private theorem transverseFiltration_eq_bot_above (n c : ℕ) (hc : R < c) :
    F V n c = ⊥ := by
  have hbot (p : ℕ) (hn : n < p) : F V n p = ⊥ :=
    transverseCochainFiltration_eq_bot_of_gt _ hn
  have hvan (k : ℕ) : ∀ p, n < p + k → R < p → F V n p = ⊥ := by
    induction k with
    | zero => intro p hn _; exact hbot p (by simpa using hn)
    | succ k ih =>
        intro p hn hp
        by_cases hnp : n < p
        · exact hbot p hnp
        have hnext : F V n (p + 1) = ⊥ := ih (p + 1) (by omega) (by omega)
        obtain ⟨a, ha⟩ : ∃ a, n = a + p := ⟨n - p, by omega⟩
        subst n
        apply le_antisymm ?_ bot_le
        intro z hz
        have hq : Module.finrank ℂ T < p := by rwa [Q.transverseRadical_finrank]
        letI : FiniteDimensional ℂ (⋀[ℂ]^p T) :=
          Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower p)
        letI : Subsingleton (⋀[ℂ]^p T) :=
          (Module.finrank_eq_zero_iff_of_free ℂ _).mp (by
            rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hq])
        have hm : res V a p z = 0 := by
          apply AlternatingMap.ext
          intro v
          apply LinearMap.ext
          intro t
          rw [show t = 0 from Subsingleton.elim _ _, map_zero, AlternatingMap.zero_apply,
            LinearMap.zero_apply]
        have hz' := (mem_next_transverseCochainFiltration_iff (N).toSubmodule (s) (h) hz).mpr hm
        rw [hnext] at hz'
        exact hz'
  exact hvan (n + 1) c (by omega) hc

/-- In top transverse degree, mixed restriction identifies the filtration
subspace itself with the cochains on the compact positive nilradical. -/
def parabolicTopTransverseRestriction (a : ℕ) :
    F V (a + R) R ≃ₗ[ℂ] LieCochain.Cochain N (L →ₗ[ℂ] V) a := by
  let e : F V (a + R) R →ₗ[ℂ] LieCochain.Cochain N (L →ₗ[ℂ] V) a :=
    (res V a R).comp (F V (a + R) R).subtype
  refine LinearEquiv.ofBijective e ⟨(injective_iff_map_eq_zero e).mpr ?_, ?_⟩
  · intro x hx
    have hx' := (mem_next_transverseCochainFiltration_iff (N).toSubmodule (s) (h)
      x.property).mpr hx
    rw [Q.transverseFiltration_eq_bot_above (a + R) (R + 1) (Nat.lt_succ_self _)] at hx'
    exact Subtype.ext ((Submodule.mem_bot ℂ).mp hx')
  · intro f
    obtain ⟨x, hx⟩ := (transverseCochainGradeRestriction_bijective (V := V)
      (N).toSubmodule (s) (h) a R).surjective f
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨y, hx⟩

/-- Extend a cochain with top transverse determinant coefficient to the full nilradical. -/
def parabolicTopTransverseExtension (a : ℕ) :
    LieCochain.Cochain N (L →ₗ[ℂ] V) a →ₗ[ℂ] LieCochain.Cochain Q.u V (a + R) :=
  (F V (a + R) R).subtype.comp (Q.parabolicTopTransverseRestriction (V := V) a).symm.toLinearMap

local notation:max "extₙ" a:arg => Q.parabolicTopTransverseExtension a

theorem parabolicTopTransverseExtension_restrict (a : ℕ) (f : LieCochain.Cochain N (L →ₗ[ℂ] V) a) :
    res V a R (extₙ a f) = f :=
  (Q.parabolicTopTransverseRestriction a).apply_symm_apply f

/-- Postcomposition on values commutes with transverse extension. -/
theorem parabolicTopTransverseExtension_postcompose
    {V' : Type u} [AddCommGroup V'] [Module ℂ V'] (p : V →ₗ[ℂ] V')
    (a : ℕ) (f : LieCochain.Cochain N (L →ₗ[ℂ] V) a) :
    p.compAlternatingMap (extₙ a f) = extₙ a (mixedCochainPostcompose p a f) := by
  let x := (Q.parabolicTopTransverseRestriction (V := V) a).symm f
  let y := p.compAlternatingMap x.val
  let z := (Q.parabolicTopTransverseRestriction (V := V') a).symm
    (mixedCochainPostcompose p a f)
  have hy : y ∈ F V' (a + R) R := by
    intro v hv
    change p (x.val v) = 0
    rw [x.property v hv, map_zero]
  suffices eq : (⟨y, hy⟩ : F V' (a + R) R) = z from congrArg Subtype.val eq
  apply (Q.parabolicTopTransverseRestriction a).injective
  change res V' a R y = res V' a R z.val
  refine Eq.trans ?_ (Q.parabolicTopTransverseExtension_restrict a (mixedCochainPostcompose p a f)).symm
  have hx : res V a R x.val = f := Q.parabolicTopTransverseExtension_restrict a f
  rw [← hx]
  apply AlternatingMap.ext
  intro v
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro t
  simp [y, mixedCochainRestriction_apply, mixedCochainPostcompose]

/-- The alternating-map extension agrees with the extension on an ambient
coefficient after forgetting the Levi action. -/
theorem parabolicTopTransverseExtension_agrees_ambient
    (X : Representations.{u} Q.ambientPair) (a : ℕ)
    (f : LieCochain.Cochain N (L →ₗ[ℂ] X.V) a) :
    Q.parabolicTopTransverseExtension a f = Q.extendTransverseCochain hB X a f := by
  let y := Q.extendTransverseCochain hB X a f
  have hy : y ∈ F X.V (a + R) R :=
    Q.topTransverseCochainExtension_mem hB X a f
  change ((Q.parabolicTopTransverseRestriction a).symm f).val = y
  suffices he : (Q.parabolicTopTransverseRestriction (V := X.V) a).symm f =
      (⟨y, hy⟩ : F X.V (a + R) R) from congrArg Subtype.val he
  apply (Q.parabolicTopTransverseRestriction a).injective
  exact ((Q.parabolicTopTransverseRestriction a).apply_symm_apply f).trans
    (Q.topTransverseCochainExtension_restrict hB X a f).symm

variable (W : Representations.{u} Q.parabolicPair)

local notation "ρ" => W.action.comp (j)
local notation "ρN" => (ρ).comp (N).incl
local notation "σ" => mixedQuotientCochainAction (N) (LieHom.id : N →ₗ⁅ℂ⁆ N) (ρ) R

/-- The top transverse determinant line is trivial under the compact
positive nilradical. The action on its Hom space is the action on values. -/
theorem parabolicTopTransverseAction_apply (x : N) (f : L →ₗ[ℂ] W.V) (v : L) :
    (σ) x f v = (ρN) x (f v) := by
  change (ρN) x (f v) - f (exteriorAction (quotientAdjointLieHom (N) x) R v) = _
  have hz (r : ℕ) (hr : r = Module.finrank ℂ T) (v' : ⋀[ℂ]^r T) :
      exteriorAction (quotientAdjointLieHom (N) x) r v' = 0 := by
    subst r
    rw [topExteriorAction_eq_trace, Q.compactRadical_quotientAdjoint_trace_eq_zero, zero_smul]
  rw [hz R Q.transverseRadical_finrank.symm v, map_zero, sub_zero]

/-- Extension of the top transverse term commutes with the differential. -/
theorem parabolicTopTransverseExtension_d (a : ℕ) (f : LieCochain.Cochain N (L →ₗ[ℂ] W.V) a) :
    (differential (ρ).toLinearMap b (a + R) (extₙ a f)).domDomCongr
        (finCongr (Nat.add_right_comm a 1 R).symm) =
      extₙ (a + 1) (differential (σ).toLinearMap bN a f) := by
  let x := (Q.parabolicTopTransverseRestriction (V := W.V) a).symm f
  let y := (differential (ρ).toLinearMap b (a + R) x.val).domDomCongr
    (finCongr (Nat.add_right_comm a 1 R).symm)
  let z := (Q.parabolicTopTransverseRestriction (V := W.V) (a + 1)).symm
    (differential (σ).toLinearMap bN a f)
  have hy : y ∈ F W.V (a + 1 + R) R :=
    domDomCongr_mem_transverseCochainFiltration _ _
      (differential_mem_transverseCochainFiltration (N).toSubmodule (ρ).toLinearMap b
        (fun x y ↦ (lie_skew y x).symm) (fun hx hy ↦ (N).lie_mem hx hy) x.property)
  suffices eq : (⟨y, hy⟩ : F W.V (a + 1 + R) R) = z from congrArg Subtype.val eq
  apply (Q.parabolicTopTransverseRestriction (a + 1)).injective
  change res W.V (a + 1) R y = res W.V (a + 1) R z.val
  rw [show z.val = extₙ (a + 1) (differential (σ).toLinearMap bN a f) from rfl,
    Q.parabolicTopTransverseExtension_restrict]
  have hδ := mixedCochainRestriction_quotient_differential (N) (LieHom.id : N →ₗ⁅ℂ⁆ N) (ρ) (s)
    (h) a R x.val x.property
  exact hδ.trans (congrArg _ (Q.parabolicTopTransverseExtension_restrict a f))

private def topVolumeCoefficient (φ : Module.Dual ℂ L) : W.V →ₗ[ℂ] (L →ₗ[ℂ] W.V) where
  toFun := φ.smulRight
  map_add' := fun x y ↦ LinearMap.ext fun t ↦ smul_add (φ t) x y
  map_smul' := fun c x ↦ LinearMap.ext fun t ↦ smul_comm (φ t) c x

private theorem topVolumeCoefficient_intertwines (φ : Module.Dual ℂ L) (x : N) (w : W.V) :
    Q.topVolumeCoefficient W φ ((ρN) x w) = (σ) x (Q.topVolumeCoefficient W φ w) := by
  apply LinearMap.ext
  intro t
  exact ((Q.parabolicTopTransverseAction_apply W x (Q.topVolumeCoefficient W φ w) t).trans
    (map_smul ((ρN) x) (φ t) w)).symm

/-- A fixed transverse volume form supplies the mixed coefficient
of a compact nilradical cochain. -/
def parabolicTopTransverseVolumeMap (φ : Module.Dual ℂ L) (a : ℕ) :
    LieCochain.Cochain N W.V a →ₗ[ℂ] LieCochain.Cochain N (L →ₗ[ℂ] W.V) a :=
  (Q.topVolumeCoefficient W φ).compAlternatingMapₗ ℂ

/-- Adjoining a fixed transverse volume form intertwines the compact
differential with the mixed differential. -/
theorem parabolicTopTransverseVolumeMap_d (φ : Module.Dual ℂ L) (a : ℕ)
    (f : LieCochain.Cochain N W.V a) :
    Q.parabolicTopTransverseVolumeMap W φ (a + 1)
        (differential (ρN).toLinearMap bN a f) =
      differential (σ).toLinearMap bN a (Q.parabolicTopTransverseVolumeMap W φ a f) :=
  differential_postcompose (ρN).toLinearMap (σ).toLinearMap bN
    (fun x y ↦ (lie_skew y x).symm) (Q.topVolumeCoefficient W φ)
    (Q.topVolumeCoefficient_intertwines W φ) a f

end ClassicalFPP.ProperThetaStableParabolic
