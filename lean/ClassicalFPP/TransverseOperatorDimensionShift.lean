import ClassicalFPP.TransverseInvariantOperator
import ClassicalFPP.OppositeInducedNilradicalResolution
import ClassicalFPP.ParabolicConjugation

noncomputable section

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (hB : AlgebraicPointsSeparate B)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (P.k.comap Q.u.incl).toSubmodule
local notation "R" => Q.noncompactRadicalDegree
local notation "L" => (⋀[ℂ]^R T)
local notation "m" => Module.finrank ℂ Q.u
local notation:max "ρ" X:arg => ((Representations.action X).comp Q.u.incl).toLinearMap
local notation "b" => (LieAlgebra.ad ℂ Q.u).toLinearMap
local notation:max "d" X:arg n:arg => differential (Q.compactRadicalCochainCoefficient X R).toLinearMap
  (LieAlgebra.ad ℂ N).toLinearMap n
local notation:max "D" X:arg n:arg => differential (ρ X) b n
local notation:max "C" X:arg t:arg => Cochain Q.u (Langlands.HarishChandra.GK.V X) t
local notation:max "M" X:arg t:arg => Cochain N (L →ₗ[ℂ] (Langlands.HarishChandra.GK.V X)) t

/-- Coboundaries in alternating-cochain coordinates, including degree zero. -/
def nilradicalCoboundarySpace (X : Representations.{u} Q.ambientPair) :
    (t : ℕ) → Submodule ℂ (C X t)
  | 0 => ⊥
  | t + 1 => LinearMap.range (D X t)

local notation:max "Bnd" X:arg t:arg => Q.nilradicalCoboundarySpace X t

private theorem nilradicalCoboundarySpace_reindex (X : Representations.{u} Q.ambientPair)
    {s t : ℕ} (h : s = t) (f : C X s) :
    f.domDomCongr (finCongr h) ∈ Bnd X t ↔ f ∈ Bnd X s := by
  subst t
  simp

private theorem ambientRadicalDifferential_postcompose {X Y : Representations.{u} Q.ambientPair}
    (q : X ⟶ Y) (n : ℕ) (f : C X n) :
    (Representations.linearMap q).compAlternatingMap (D X n f) =
      D Y n ((Representations.linearMap q).compAlternatingMap f) :=
  differential_postcompose (ρ X) (ρ Y) b (fun x y ↦ (lie_skew y x).symm)
    (Representations.linearMap q) (fun x v ↦ (Representations.morphism_intertwines q).1 (Q.u.incl x) v) n f

private theorem nilradicalCoboundarySpace_postcompose {X Y : Representations.{u} Q.ambientPair}
    (q : X ⟶ Y) {t : ℕ} {f : C X t} (hf : f ∈ Bnd X t) :
    (Representations.linearMap q).compAlternatingMap f ∈ Bnd Y t := by
  cases t with
  | zero =>
    change f ∈ (⊥ : Submodule ℂ (C X 0)) at hf
    rw [Submodule.mem_bot] at hf
    subst f
    change (Representations.linearMap q).compAlternatingMapₗ ℂ («M» := Q.u) (ι := Fin 0) 0 ∈ Bnd Y 0
    rw [map_zero]
    exact (Bnd Y 0).zero_mem
  | succ t =>
    obtain ⟨g, rfl⟩ := hf
    exact ⟨(Representations.linearMap q).compAlternatingMap g,
      (Q.ambientRadicalDifferential_postcompose q t g).symm⟩

private theorem oppositeInducedResolutionTerm_mem_boundaries
    (X : Representations.{u} Q.ambientPair) {t : ℕ} (ht : t < m)
    (f : C (Q.oppositeInducedResolutionTerm X) t)
    (hf : D (Q.oppositeInducedResolutionTerm X) t f = 0) :
    f ∈ Bnd (Q.oppositeInducedResolutionTerm X) t := by
  have h := Q.oppositeInducedResolutionTerm_cochains_exact X
  cases t with
  | zero => exact (Submodule.mem_bot ℂ).mpr (h.2 ht (hf.trans (map_zero _).symm))
  | succ t => exact (h.1 t ht f).mp hf

private theorem compactRadicalDifferential_square_zero
    (X : Representations.{u} Q.ambientPair) (n : ℕ) (f : M X n) :
    d X (n + 1) (d X n f) = 0 := by
  let α := Q.compactRadicalCochainCoefficient X R
  refine differential_square_zero α.toLinearMap (LieAlgebra.ad ℂ N).toLinearMap
    (fun x y ↦ (lie_skew y x).symm) ?_ (fun x y z ↦ leibniz_lie x y z) n f
  intro x y v
  change α x (α y v) = α ⁅x, y⁆ v + α y (α x v)
  exact sub_eq_iff_eq_add.mp (LinearMap.congr_fun (α.map_lie x y).symm v)

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
  (a : fixedEnvelopingSubalgebra P.adjoint P.preservesBracket)

local notation:max "Diff" X:arg n:arg => Q.transverseOperatorDifference hB hA hc a X n
local notation:max "MP" q:arg n:arg => mixedCochainPostcompose (Representations.linearMap q) n
local notation:max "CP" q:arg => (Representations.linearMap q).compAlternatingMap

set_option maxHeartbeats 1300000 in
/-- The comparison in one lower degree follows from that in the next
degree by an opposite induced resolution term. -/
theorem transverseOperatorDifference_step (n : ℕ) (hn : n + R < m)
    (H : ∀ (W : Representations.{u} Q.ambientPair) (g : M W (n + 1)),
      d W (n + 1) g = 0 → Diff W (n + 1) g ∈ Bnd W (n + 1 + R))
    (X : Representations.{u} Q.ambientPair) (f : M X n) (hf : d X n f = 0) :
    Diff X n f ∈ Bnd X (n + R) := by
  let Y := Q.oppositeInducedResolutionTerm X
  have hcover₀ := Q.exists_oppositeInducedResolutionSurjection X
  obtain ⟨q, hq⟩ := hcover₀
  let W := (Representations.linearKernel q).asGK
  let j : W ⟶ Y := Representations.kernelInclusion q
  have hj : Function.Injective (Representations.linearMap j) := Representations.kernelInclusion_injective q
  have hqj : Function.Exact (Representations.linearMap j) (Representations.linearMap q) :=
    LinearMap.exact_iff.mpr (Representations.range_kernelInclusion q).symm
  have hlift₀ := mixedCochainPostcompose_surjective (Representations.linearMap q) hq n f
  obtain ⟨y, hy⟩ := hlift₀
  have h₀ : MP q (n + 1) (d Y n y) = 0 :=
    (Q.compactRadicalDifferential_postcompose (X := Y) (Y := X) (Representations.linearMap q)
      (fun x v ↦ (Representations.morphism_intertwines q).1 (Q.u.incl x) v) n y).trans
      ((congrArg (d X n) hy).trans hf)
  have hker₀ := (mixedCochainPostcompose_exact _ _ hj hqj (n + 1) _).mp h₀
  obtain ⟨w, hw⟩ := hker₀
  have hwz : d W (n + 1) w = 0 := by
    apply mixedCochainPostcompose_injective _ hj (n + 2)
    exact (Q.compactRadicalDifferential_postcompose (X := W) (Y := Y) (Representations.linearMap j)
      (fun x v ↦ (Representations.morphism_intertwines j).1 (Q.u.incl x) v) (n + 1) w).trans
        ((congrArg (d Y (n + 1)) hw).trans
          ((Q.compactRadicalDifferential_square_zero Y n y).trans (map_zero _).symm))
  let r := finCongr (Nat.add_right_comm n 1 R).symm
  let eW := AlternatingMap.domDomCongrₗ ℂ («R» := ℂ) («M» := Q.u) («N» := W.V) r
  let eY := AlternatingMap.domDomCongrₗ ℂ («R» := ℂ) («M» := Q.u) («N» := Y.V) r
  have hbW := H W w hwz
  have heW : eW.symm (Diff W (n + 1) w) ∈ Bnd W (n + R + 1) :=
    (Q.nilradicalCoboundarySpace_reindex W (Nat.add_right_comm n 1 R).symm
      (eW.symm (Diff W (n + 1) w))).mp (by
        change eW (eW.symm (Diff W (n + 1) w)) ∈ Bnd W (n + 1 + R)
        rwa [eW.apply_symm_apply])
  obtain ⟨v, hv⟩ := heW
  have hδ : D Y (n + R) (Diff Y n y) = CP j (D W (n + R) v) := by
    apply eY.injective
    have hW : eW (D W (n + R) v) = Diff W (n + 1) w :=
      (congrArg eW hv).trans (eW.apply_symm_apply _)
    calc
      _ = Diff Y (n + 1) (d Y n y) :=
        Q.transverseOperatorDifference_differential hB hA hc a Y n y
      _ = Diff Y (n + 1) (MP j (n + 1) w) := congrArg (Diff Y (n + 1)) hw.symm
      _ = CP j (Diff W (n + 1) w) :=
        (Q.transverseOperatorDifference_postcompose hB hA hc a j (n + 1) w).symm
      _ = CP j (eW (D W (n + R) v)) := congrArg (fun z ↦ CP j z) hW.symm
      _ = _ := rfl
  have hcycle : D Y (n + R) (Diff Y n y - CP j v) = 0 :=
    (map_sub (D Y (n + R)) _ _).trans (sub_eq_zero.mpr
      (hδ.trans (Q.ambientRadicalDifferential_postcompose j (n + R) v)))
  have hbY := Q.oppositeInducedResolutionTerm_mem_boundaries X hn _ hcycle
  have hp := Q.nilradicalCoboundarySpace_postcompose q hbY
  have hpj : CP q (CP j v) = 0 := by
    apply AlternatingMap.ext
    intro z
    change Representations.linearMap q (Representations.linearMap j (v z)) = 0
    exact (hqj _).mpr ⟨v z, rfl⟩
  have hqDiff : CP q (Diff Y n y) = Diff X n f :=
    (Q.transverseOperatorDifference_postcompose hB hA hc a q n y).trans
      (congrArg (Diff X n) hy)
  have he : CP q (Diff Y n y - CP j v) = Diff X n f :=
    (map_sub ((Representations.linearMap q).compAlternatingMapₗ ℂ) (Diff Y n y) (CP j v)).trans
      ((congrArg₂ (· - ·) hqDiff hpj).trans (sub_zero _))
  exact (congrArg (fun z ↦ z ∈ Bnd X (n + R)) he).mp hp

end ClassicalFPP.ProperThetaStableParabolic
namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

/-- A proper parabolic has positive nilradical dimension. -/
theorem positiveRadical_finrank_pos : 0 < Module.finrank ℂ Q.u := by
  by_contra! h
  letI : Subsingleton Q.u :=
    (Module.finrank_eq_zero_iff_of_free ℂ Q.u).mp (Nat.eq_zero_of_le_zero h)
  let c := complexificationConjugation g₀
  have hor : Q.oppositeRadical.toSubmodule = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply (Submodule.mem_bot ℂ).mpr
    have hcx : c x = 0 := congrArg Subtype.val
      (Subsingleton.elim (⟨c x, Q.conjugation_mem_radical hx⟩ : Q.u) 0)
    have he := congrArg c hcx
    simpa only [c, complexificationConjugation_involutive, map_zero] using he
  have hq := Q.isCompl_parabolic_oppositeRadical.sup_eq_top
  rw [hor, sup_bot_eq] at hq
  apply Q.proper
  apply LieSubalgebra.toSubmodule_injective
  exact hq

variable (hB : AlgebraicPointsSeparate B)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
  (a : fixedEnvelopingSubalgebra P.adjoint P.preservesBracket)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (P.k.comap Q.u.incl).toSubmodule
local notation "R" => Q.noncompactRadicalDegree
local notation "L" => (⋀[ℂ]^R T)
local notation "m" => Module.finrank ℂ Q.u
local notation:max "M" X:arg t:arg => Cochain N (L →ₗ[ℂ] (Langlands.HarishChandra.GK.V X)) t
local notation:max "d" X:arg n:arg => differential (Q.compactRadicalCochainCoefficient X R).toLinearMap
  (LieAlgebra.ad ℂ N).toLinearMap n
local notation:max "Diff" X:arg n:arg => Q.transverseOperatorDifference hB hA hc a X n
local notation:max "Bnd" X:arg t:arg => Q.nilradicalCoboundarySpace X t
local notation "ξ" => (Q.cohomologicalFixedEnvelopingProjection hA hB hc a).val
local notation:max "op" X:arg t:arg => Q.nilradicalEnvelopingCochainOperator hB X ξ t

set_option maxHeartbeats 550000 in
private theorem projectedOperator_sub_mem_top_boundaries
    (X : Representations.{u} Q.ambientPair) {t : ℕ} (ht : t = m) (g : Cochain Q.u X.V t) :
    op X t g - ((UniversalEnvelopingAlgebra.lift ℂ X.action) a.val).compAlternatingMap g ∈
      Bnd X t := by
  subst t
  let e := Q.nilradicalCochainEval hB X m
  let p := (UniversalEnvelopingAlgebra.lift ℂ X.action) a.val
  have hj : m = m - 1 + 1 := (Nat.sub_add_cancel Q.positiveRadical_finrank_pos).symm
  have hb : op X m g - p.compAlternatingMap (e (e.symm g)) ∈ Bnd X m :=
    (Q.nilradicalCoboundarySpace_reindex X hj
      (op X m g - p.compAlternatingMap (e (e.symm g)))).mp
      (Q.topNilradicalCochain_cohomologicalProjection_sub_mem_range hB X hA hc a hj (e.symm g))
  exact (congrArg (fun v ↦ op X m g - p.compAlternatingMap v ∈ Bnd X m)
    (e.apply_symm_apply g)).mp hb

private theorem transverseOperatorDifference_top (n : ℕ) (hn : n + R = m)
    (X : Representations.{u} Q.ambientPair) (f : M X n) :
    Diff X n f ∈ Bnd X (n + R) :=
  Q.projectedOperator_sub_mem_top_boundaries hB hA hc a X hn (Q.extendTransverseCochain hB X n f)

/-- In every degree of the compact nilradical complex the relative
Harish–Chandra action on the extended cocycle and the extension of
the invariant enveloping action represent the same class. -/
theorem transverseOperatorDifference_mem_coboundaries (n : ℕ) (hn : n + R ≤ m)
    (X : Representations.{u} Q.ambientPair) (f : M X n) (hf : d X n f = 0) :
    Diff X n f ∈ Bnd X (n + R) := by
  have descend (k : ℕ) : ∀ i : ℕ, m = i + R + k →
      ∀ (W : Representations.{u} Q.ambientPair) (g : M W i),
        d W i g = 0 → Diff W i g ∈ Bnd W (i + R) := by
    induction k with
    | zero =>
      intro i hi W g _
      exact Q.transverseOperatorDifference_top hB hA hc a i (by omega) W g
    | succ k ih =>
      intro i hi W g hg
      exact Q.transverseOperatorDifference_step hB hA hc a i (by omega)
        (ih (i + 1) (by omega)) W g hg
  exact descend (m - (n + R)) n (by omega) X f hf

/-- The operator comparison applies in the degree of nilradical
cohomology used to recover a Levi constituent from an ambient module. -/
theorem transverseOperatorDifference_degree_zero
    (X : Representations.{u} Q.ambientPair) (f : M X 0) (hf : d X 0 f = 0) :
    Diff X 0 f ∈ Bnd X (0 + R) := by
  have h := (N).toSubmodule.finrank_quotient_add_finrank
  rw [Q.transverseRadical_finrank] at h
  exact Q.transverseOperatorDifference_mem_coboundaries hB hA hc a 0 (by omega) X f hf

end ClassicalFPP.ProperThetaStableParabolic
