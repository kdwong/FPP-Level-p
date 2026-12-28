import ClassicalFPP.BottomLayerGradingScalar
import ClassicalFPP.CompactChamberHalfSum
import ClassicalFPP.CompactLowestTypeCost
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.ParabolicLeviDerivedCharacter
import ClassicalFPP.LeviChamberProjection
import ClassicalFPP.CompactRootPairingSign
import ClassicalFPP.LowestTypeChamberGrading
import ClassicalFPP.InvariantEnvelopingProjection
import ClassicalFPP.LieEigenvalueCoset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Defs
import TauCeti.Algebra.Lie.Submodule.Atom

noncomputable section

set_option quotPrecheck false

open ClassicalFPP.RationalComodule LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "ω" => Q.rhoU.comp C.includeCompact

private theorem levi_ad_eigenspaces_span_of_root_values
    (T : D.h) {ι : Type*} (w : ι → ℂ) (hzero : ∃ i, w i = 0)
    (hroot : ∀ α : Q.C.h.root, ∃ i, w i = C.root α T) :
    (⨆ i : ι, (LieAlgebra.ad ℂ Q.l (j (C.includeCompact T))).eigenspace (w i)) = ⊤ := by
  let E := LieAlgebra.ad ℂ Q.l (j (C.includeCompact T))
  let S := ⨆ i : ι, E.eigenspace (w i)
  have hle : Q.l.toSubmodule ≤ S.map Q.l.incl.toLinearMap := by
    rw [Q.levi_space]
    refine sup_le (fun x hx ↦ ?_) (iSup_le fun α ↦ iSup_le fun hα x hx ↦ ?_)
    · obtain ⟨i, hi⟩ := hzero
      let H : Q.C.h := ⟨x, hx⟩
      refine ⟨j H, Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.mpr ?_), rfl⟩
      rw [hi]
      apply Subtype.ext
      change ⁅(C.includeCompact T : 𝔤), x⁆ = ((0 : ℂ) • x)
      rw [zero_smul]
      exact congrArg Subtype.val (LieModule.IsTrivial.trivial (C.includeCompact T) H)
    · have hxl : x ∈ Q.l := by
        change x ∈ Q.l.toSubmodule
        rw [Q.levi_space]
        exact Submodule.mem_sup.mpr
          ⟨0, zero_mem _, x, Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα hx),
            zero_add x⟩
      obtain ⟨i, hi⟩ := hroot α
      refine ⟨⟨x, hxl⟩, Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.mpr ?_), rfl⟩
      rw [hi]
      exact Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace hx (C.includeCompact T))
  refine top_unique (fun x _ ↦ ?_)
  obtain ⟨z, hz, he⟩ := hle x.property
  exact (Subtype.ext he : z = x) ▸ hz

private theorem levi_ad_eigenspaces_real_span (T : D.h) (Y : P.kReal)
    (hT : ((T : P.k) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀)) :
    (⨆ a : ℂ, ⨆ (_ : a.im = 0),
      (LieAlgebra.ad ℂ Q.l (j (C.includeCompact T))).eigenspace a) = ⊤ := by
  let w : {a : ℂ // a.im = 0} → ℂ := Subtype.val
  have htop := C.levi_ad_eigenspaces_span_of_root_values T w ⟨⟨0, Complex.zero_im⟩, rfl⟩
    (fun α ↦ ⟨⟨C.root α T, C.isRealWeight_root α T Y hT⟩, rfl⟩)
  refine top_unique (htop ▸ iSup_le fun a ↦ ?_)
  exact le_iSup_of_le a.val (le_iSup_of_le a.property le_rfl)

/-- On each projected full coroot, two compact Levi highest weights
in an irreducible module differ by a half integer. -/
theorem exists_halfInteger_projectedCoroot_difference
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (τ σ : LeviCompactType B) (ξ η : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hη : C.IsLeviHighestWeight σ η)
    (hτ : τ.Occurs Z.coaction) (hσ : σ.Occurs Z.coaction) (β : Q.C.h.root) :
    ∃ m : ℤ, (η - ξ) (C.projectCompact (Q.C.rootSystem.coroot β)) = (1 / 2 : ℂ) * (m : ℂ) := by
  let T := C.projectCompact (Q.C.rootSystem.coroot β)
  let H := j (C.includeCompact T)
  letI : LieRingModule Q.l Z.V := LieRingModule.compLieHom Z.V Z.action
  letI : LieModule ℂ Q.l Z.V := LieModule.compLieHom Z.V Z.action
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  letI : LieModule.IsIrreducible ℂ Q.l Z.V :=
    Z.lieIrreducible_of_connected C.leviPoints C.leviConnected hZ
  let w := fun m : ℤ ↦ (1 / 2 : ℂ) * (m : ℂ)
  have hroot (α : Q.C.h.root) : ∃ m : ℤ, w m = C.root α T := by
    let R := Q.C.rootSystem
    refine ⟨R.pairingIn ℤ α β + R.pairingIn ℤ (C.thetaRootPerm α) β, ?_⟩
    change _ = ((C.root α).comp C.projectCompact) (R.coroot β)
    rw [C.root_comp_projectCompact, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    change _ = (1 / 2 : ℂ) * (R.pairing α β + R.pairing (C.thetaRootPerm α) β)
    rw [← R.algebraMap_pairingIn ℤ, ← R.algebraMap_pairingIn ℤ]
    norm_num [w]
  have hspan := C.levi_ad_eigenspaces_span_of_root_values T w ⟨0, by simp [w]⟩ hroot
  obtain ⟨v, hv, hξv⟩ := C.exists_leviWeightVector_of_occurs Z τ ξ hξ hτ
  obtain ⟨u, hu, hηu⟩ := C.exists_leviWeightVector_of_occurs Z σ η hη hσ
  obtain ⟨m, hm⟩ := eigenvalue_mem_coset_of_irreducible H (1 / 2) (ξ T) (η T)
    hspan v u hv hu (hξv T) (hηu T)
  exact ⟨m, by rw [LinearMap.sub_apply, hm, add_sub_cancel_left]⟩

/-- Two compact Levi weights occurring in the same irreducible module
have a real difference on the imaginary compact Cartan. -/
theorem isRealWeight_sub_of_occurring_leviHighestWeights
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (τ σ : LeviCompactType B) (ξ η : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hη : C.IsLeviHighestWeight σ η)
    (hτ : τ.Occurs Z.coaction) (hσ : σ.Occurs Z.coaction) :
    C.IsRealWeight (η - ξ) := by
  intro T Y hT
  letI : LieRingModule Q.l Z.V := LieRingModule.compLieHom Z.V Z.action
  letI : LieModule ℂ Q.l Z.V := LieModule.compLieHom Z.V Z.action
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  letI : LieModule.IsIrreducible ℂ Q.l Z.V :=
    Z.lieIrreducible_of_connected C.leviPoints C.leviConnected hZ
  let H := j (C.includeCompact T)
  let E := LieAlgebra.ad ℂ Q.l H
  let F := Z.action H
  let I := {z : ℂ | z.im = (ξ T).im}
  let W := ⨆ z ∈ I, F.eigenspace z
  have hW (z : ℂ) (hz : z ∈ I) : F.eigenspace z ≤ W :=
    le_iSup_of_le z (le_iSup_of_le hz le_rfl)
  let K : Submodule ℂ Q.l :=
    { carrier := {x | W ≤ W.comap (Z.action x)}
      zero_mem' := by intro v _; simpa only [Submodule.mem_comap, map_zero, LinearMap.zero_apply]
        using W.zero_mem
      add_mem' := by
        intro x y hx hy v hv
        change (Z.action (x + y)) v ∈ W
        rw [map_add, LinearMap.add_apply]
        exact W.add_mem (hx hv) (hy hv)
      smul_mem' := by
        intro c x hx v hv
        change Z.action (c • x) v ∈ W
        rw [map_smul, LinearMap.smul_apply]
        exact W.smul_mem c (hx hv) }
  have hK : (⊤ : Submodule ℂ Q.l) ≤ K := by
    rw [← C.levi_ad_eigenspaces_real_span T Y hT]
    refine iSup₂_le fun a ha x hx ↦ ?_
    change W ≤ W.comap (Z.action x)
    refine iSup₂_le fun b hb v hv ↦ ?_
    have hx' : ⁅H, x⁆ = a • x := Module.End.mem_eigenspace_iff.mp hx
    have hv' : ⁅H, v⁆ = b • v := Module.End.mem_eigenspace_iff.mp hv
    change ⁅x, v⁆ ∈ W
    apply hW (a + b) (show (a + b).im = (ξ T).im by rw [Complex.add_im, ha, zero_add]; exact hb)
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H, ⁅x, v⁆⁆ = (a + b) • ⁅x, v⁆
    rw [leibniz_lie, hx', hv', smul_lie, lie_smul, add_smul]
  let W' : LieSubmodule ℂ Q.l Z.V :=
    { W with lie_mem := fun {x _} hv ↦ hK (show x ∈ (⊤ : Submodule ℂ Q.l) from Submodule.mem_top) hv }
  obtain ⟨v, hv, hξv⟩ := C.exists_leviWeightVector_of_occurs Z τ ξ hξ hτ
  have hvW : v ∈ W' := hW (ξ T) rfl (Module.End.mem_eigenspace_iff.mpr (hξv T))
  have he : W' = ⊤ := by
    have hspan : LieSubmodule.lieSpan ℂ Q.l ({v} : Set Z.V) = ⊤ :=
      TauCeti.lieSpan_singleton_eq_top_of_ne_zero hv
    have hw' : LieSubmodule.lieSpan ℂ Q.l ({v} : Set Z.V) ≤ W' :=
      LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hvW)
    exact top_unique (hspan ▸ hw')
  obtain ⟨w, hw, hηw⟩ := C.exists_leviWeightVector_of_occurs Z σ η hη hσ
  rw [LinearMap.sub_apply, Complex.sub_im, sub_eq_zero]
  by_contra hn
  have hd : Disjoint (F.eigenspace (η T)) W := F.eigenspaces_iSupIndep.disjoint_biSup hn
  exact hw (Submodule.disjoint_def.mp hd w (Module.End.mem_eigenspace_iff.mpr (hηw T))
    (show w ∈ W' from he.symm ▸ LieSubmodule.mem_top w))

private def rhoUDualCartan : Q.C.h :=
  (Module.evalEquiv ℂ Q.C.h).symm (C.form.form Q.rhoU)

private theorem apply_rhoUDualCartan (a : Module.Dual ℂ Q.C.h) :
    a C.rhoUDualCartan = C.form.form Q.rhoU a :=
  Module.apply_evalEquiv_symm_apply ℂ Q.C.h a _

private theorem compact_rhoUDual_mem_leviCenter :
    j (C.includeCompact (C.projectCompact C.rhoUDualCartan)) ∈ Q.leviCenter := by
  let H := C.includeCompact (C.projectCompact C.rhoUDualCartan)
  have hα (α : Q.C.h.root) (hα : (α.1 Q.grading).re = 0) : α.1 H = 0 := by
    have ht : ((C.thetaRootPerm α).1 Q.grading).re = 0 := by
      rw [C.thetaRootPerm_grade, hα]
    have h := LinearMap.congr_fun (C.root_comp_projectCompact α) C.rhoUDualCartan
    change α.1 H = (1 / 2 : ℂ) *
      (Q.C.rootSystem.root α C.rhoUDualCartan +
        Q.C.rootSystem.root (C.thetaRootPerm α) C.rhoUDualCartan) at h
    rwa [C.apply_rhoUDualCartan, C.apply_rhoUDualCartan,
      C.form_rhoU_root_eq_zero α hα, C.form_rhoU_root_eq_zero _ ht, add_zero, mul_zero] at h
  let E := LieAlgebra.ad ℂ 𝔤 (H : 𝔤)
  have hk : Q.l.toSubmodule ≤ LinearMap.ker E := by
    rw [Q.levi_space]
    refine sup_le (fun x hx ↦ ?_) (iSup_le fun α ↦ iSup_le fun hα' x hx ↦ ?_)
    · change ⁅(H : 𝔤), x⁆ = 0
      exact congrArg Subtype.val (LieModule.IsTrivial.trivial H (⟨x, hx⟩ : Q.C.h))
    · change ⁅(H : 𝔤), x⁆ = 0
      have he : ⁅(H : 𝔤), x⁆ = α.1 H • x :=
        IsKilling.lie_eq_smul_of_mem_rootSpace hx H
      exact he.trans (by rw [hα α hα', zero_smul])
  apply (mem_maxTrivSubmodule ℂ Q.l Q.l (j H)).mpr
  intro x
  apply Subtype.ext
  change ⁅(x : 𝔤), (H : 𝔤)⁆ = 0
  have hx : ⁅(H : 𝔤), (x : 𝔤)⁆ = 0 := hk x.property
  rw [← lie_skew, hx, neg_zero]

/-- The restricted nilradical half-sum pairs equally with all occurring
compact Levi highest weights in a fixed irreducible module. -/
theorem weightForm_sub_rhoU_eq_zero_of_occurring_leviHighestWeights
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ σ : LeviCompactType B) (ξ η : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hη : C.IsLeviHighestWeight σ η)
    (hτ : τ.Occurs Z.coaction) (hσ : σ.Occurs Z.coaction) :
    D.weightForm (η - ξ) ω = 0 := by
  let T := C.projectCompact C.rhoUDualCartan
  let z : Q.leviCenter := ⟨j (C.includeCompact T), C.compact_rhoUDual_mem_leviCenter⟩
  have hscalar := (Q.hasLeviInfinitesimalCharacter_restrictions Z lam hχ).2 z
  obtain ⟨v, hv, hξv⟩ := C.exists_leviWeightVector_of_occurs Z τ ξ hξ hτ
  obtain ⟨w, hw, hηw⟩ := C.exists_leviWeightVector_of_occurs Z σ η hη hσ
  have hc (a : ℂ) (u : Z.V) (hu : u ≠ 0)
      (he : Z.action (z : Q.l) u = a • u) : a = lam (Q.leviCenterCartanInclusion z) := by
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp (by rw [sub_smul, ← he, hscalar u, sub_self])).resolve_right hu
  have ht : η T = ξ T := (hc _ w hw (hηw T)).trans (hc _ v hv (hξv T)).symm
  rw [C.form_agrees _ _ (C.isRealWeight_sub_of_occurring_leviHighestWeights Z hZ τ σ ξ η hξ hη hτ hσ)
    C.isRealWeight_rhoU, C.rhoU_comp_compact_projection]
  have he : C.form.form ((η - ξ).comp C.projectCompact) Q.rhoU =
      C.form.form Q.rhoU ((η - ξ).comp C.projectCompact) := by
    simpa only [RingHom.id_apply] using C.form.symm.eq ((η - ξ).comp C.projectCompact) Q.rhoU
  rw [he, ← C.apply_rhoUDualCartan, LinearMap.comp_apply,
    LinearMap.sub_apply, ht, sub_self, Complex.zero_re]

/-- The squared Vogan norm for the compact Levi. -/
abbrev leviCost (ξ : C.Weight) : ℝ :=
  D.weightForm (ξ + 2 • C.leviRhoCompact) (ξ + 2 • C.leviRhoCompact)

/-- The ordinary compact Levi norm attains a minimum on the compact
types of an irreducible inducing module with an occurring highest
weight. The projected full coroots give discrete coordinates. -/
theorem exists_isLeviLowest_of_occurring_highestWeight
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    (τ : LeviCompactType B) (ξ : C.Weight) (hξ : C.IsLeviHighestWeight τ ξ)
    (hτ : τ.Occurs Z.coaction) :
    ∃ (σ : LeviCompactType B) (η : C.Weight), C.IsLeviLowest Z σ η := by
  classical
  let Φ := Q.C.h.root
  let B₀ := D.weightForm
  let S : Set C.Weight := {η | C.leviCost η ≤ C.leviCost ξ ∧
    ∃ σ : LeviCompactType B, σ.Occurs Z.coaction ∧ C.IsLeviHighestWeight σ η}
  have hS : S.Nonempty := ⟨ξ, le_rfl, τ, hτ, hξ⟩
  have hcoset (η : S) (α : Φ) :
      ∃ m : ℤ, (η.val - ξ) (C.projectCompact (Q.C.rootSystem.coroot α)) =
        (1 / 2 : ℂ) * (m : ℂ) := by
    obtain ⟨σ, hσ, hη⟩ := η.property.2
    exact C.exists_halfInteger_projectedCoroot_difference Z hZ τ σ ξ η hξ hη hτ hσ α
  choose m hm using hcoset
  let ξ₀ := ξ + (2 : ℕ) • C.leviRhoCompact
  let v (α : Φ) := C.root α
  let b (α : Φ) := C.leviCost ξ + B₀ (v α) (v α) + 2 * |B₀ ξ₀ (v α)|
  let c (α : Φ) := C.restrictedRootCorootScale α
  have hc (α : Φ) : 0 < c α := C.restrictedRootCorootScale_pos α
  have hN (α : Φ) : ∃ N : ℕ, b α / c α < (N : ℝ) := exists_nat_gt _
  choose N hN using hN
  have hnonneg (z : C.Weight) : 0 ≤ B₀ z z := by
    by_cases hz : z = 0
    · simp [B₀, hz]
    · exact (D.positive z hz).le
  have hbound (η : S) (α : Φ) : m η α ∈ Set.Icc (-(N α : ℤ)) (N α : ℤ) := by
    obtain ⟨σ, hσ, hη⟩ := η.property.2
    let y := η.val + (2 : ℕ) • C.leviRhoCompact
    have hy : B₀ y y ≤ C.leviCost ξ := η.property.1
    have heq : y - ξ₀ = η.val - ξ := by dsimp only [y, ξ₀]; abel
    have hplus := hnonneg (y + v α)
    have hminus := hnonneg (y - v α)
    dsimp only [B₀] at hplus hminus
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, D.symmetric.eq (v α) y]
      at hplus hminus
    have hb₀ : -(b α) ≤ 2 * B₀ (η.val - ξ) (v α) ∧
        2 * B₀ (η.val - ξ) (v α) ≤ b α := by
      rw [← heq, map_sub, LinearMap.sub_apply]
      dsimp only [b, B₀] at *
      constructor <;> linarith [le_abs_self (D.weightForm ξ₀ (v α)),
        neg_abs_le (D.weightForm ξ₀ (v α))]
    have hr := C.isRealWeight_sub_of_occurring_leviHighestWeights Z hZ τ σ ξ η hξ hη hτ hσ
    have hp := C.weightForm_root_eq_coroot (η.val - ξ) hr α
      (C.realWeight_extension_coroot_real _ hr α)
    change B₀ (η.val - ξ) (v α) = c α *
      (((η.val - ξ).comp C.projectCompact) (Q.C.rootSystem.coroot α)).re at hp
    rw [LinearMap.comp_apply, hm η α] at hp
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num [Complex.ofReal_div]] at hp
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, mul_zero, sub_zero] at hp
    have he : 2 * B₀ (η.val - ξ) (v α) = c α * (m η α : ℝ) := by rw [hp]; ring
    rw [he, mul_comm (c α)] at hb₀
    have hhi := (div_lt_iff₀ (hc α)).mp (hN α)
    have hlo' : (-(N α : ℝ)) * c α < (m η α : ℝ) * c α := by
      rw [neg_mul]
      linarith [hb₀.1]
    have hhi' : (m η α : ℝ) * c α < (N α : ℝ) * c α := hb₀.2.trans_lt hhi
    exact ⟨by exact_mod_cast ((mul_lt_mul_iff_left₀ (hc α)).mp hlo').le,
      by exact_mod_cast ((mul_lt_mul_iff_left₀ (hc α)).mp hhi').le⟩
  letI (α : Φ) : Finite (Set.Icc (-(N α : ℤ)) (N α : ℤ)) :=
    (Set.finite_Icc _ _).to_subtype
  let f (η : S) (α : Φ) : Set.Icc (-(N α : ℤ)) (N α : ℤ) := ⟨m η α, hbound η α⟩
  have hinj : Function.Injective f := by
    intro η ζ he
    apply Subtype.ext
    let l := (η.val - ζ.val).comp C.projectCompact
    have hzero (α : Φ) : l (Q.C.rootSystem.coroot α) = 0 := by
      have hm' : m η α = m ζ α := congrArg Subtype.val (congrFun he α)
      have hη := hm η α
      have hζ := hm ζ α
      rw [hm'] at hη
      change (η.val - ζ.val) (C.projectCompact (Q.C.rootSystem.coroot α)) = 0
      simp only [LinearMap.sub_apply] at hη hζ ⊢
      exact sub_eq_zero.mpr (sub_left_inj.mp (hη.trans hζ.symm))
    have hk : Submodule.span ℂ (Set.range Q.C.rootSystem.coroot) ≤ l.ker := by
      rw [Submodule.span_le]
      rintro _ ⟨α, rfl⟩
      exact LinearMap.mem_ker.mpr (hzero α)
    rw [RootPairing.IsRootSystem.span_coroot_eq_top] at hk
    apply LinearMap.ext
    intro H
    have hz (H' : Q.C.h) : l H' = 0 := LinearMap.mem_ker.mp (hk Submodule.mem_top)
    have h := hz (C.includeCompact H)
    change (η.val - ζ.val) (C.projectCompact (C.includeCompact H)) = 0 at h
    rw [C.projectCompact_include, LinearMap.sub_apply] at h
    exact sub_eq_zero.mp h
  haveI : Finite S := Finite.of_injective f hinj
  have hs : S.Finite := Set.toFinite S
  obtain ⟨η, hη, hmin⟩ := Set.exists_min_image S C.leviCost hs hS
  obtain ⟨σ, hσ, hη'⟩ := hη.2
  refine ⟨σ, η, hσ, hη', fun σ' η' hσ' hη'' ↦ ?_⟩
  by_cases hc' : C.leviCost η' ≤ C.leviCost ξ
  · exact hmin η' ⟨hc', σ', hσ', hη''⟩
  · exact hη.1.trans (le_of_not_ge hc')

/-- The difference of ordinary squared norms separates into the grading
term and the difference of the squared residual norms. -/
theorem leviCost_sub_eq_grading_add_residual (ξ ζ nu : C.Weight) :
    let x := ξ + 2 • C.leviRhoCompact - nu
    let y := ζ + 2 • C.leviRhoCompact - nu
    C.leviCost ζ - C.leviCost ξ =
      2 * D.weightForm (ζ - ξ) nu + (D.weightForm y y - D.weightForm x x) := by
  let a := ξ + 2 • C.leviRhoCompact
  let b := ζ + 2 • C.leviRhoCompact
  have he : ζ - ξ = b - a := by dsimp only [a, b]; abel
  change D.weightForm b b - D.weightForm a a =
    2 * D.weightForm (ζ - ξ) nu +
      (D.weightForm (b - nu) (b - nu) - D.weightForm (a - nu) (a - nu))
  rw [he]
  simp only [map_sub, LinearMap.sub_apply, D.symmetric.eq nu a, D.symmetric.eq nu b]
  ring

/-- The ordinary squared norm is the projected squared norm plus a
half-sum term and the squared norm of the residual shifted weight. -/
theorem leviCost_eq_of_projectedParameter
    (ξ nu : C.Weight) (hnu : C.IsLeviLambdaA ξ nu) :
    let roots := fun α : Q.C.h.root ↦ (α.1 Q.grading).re = 0
    let d := ξ + 2 • C.leviRhoCompact - nu
    C.leviCost ξ = D.weightForm nu nu + 2 * D.weightForm nu (C.rho roots) + D.weightForm d d := by
  let roots := fun α : Q.C.h.root ↦ (α.1 Q.grading).re = 0
  let x := ξ + 2 • C.leviRhoCompact
  let d := x - nu
  have hp := (C.projection_weightForm_support roots (x - C.rho roots) nu hnu.2).1
  have hd : D.weightForm nu d = D.weightForm nu (C.rho roots) := by
    change D.weightForm nu (x - nu) = _
    rw [map_sub] at hp ⊢
    linarith
  have hcost : C.leviCost ξ = D.weightForm nu nu + 2 * D.weightForm nu d + D.weightForm d d := by
    change D.weightForm x x = _
    simp only [d, map_sub, LinearMap.sub_apply, D.symmetric.eq x nu]
    ring
  change C.leviCost ξ = D.weightForm nu nu + 2 * D.weightForm nu (C.rho roots) + D.weightForm d d
  rw [hcost, hd]

/-- On the occurring compact Levi highest weights of an irreducible
module, the bottom-layer shift preserves the difference of squared
Vogan norms. -/
theorem shifted_cost_sub_eq_levi_cost_sub
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) (lam : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ σ : LeviCompactType B) (ξ η : C.Weight)
    (hξ : C.IsLeviHighestWeight τ ξ) (hη : C.IsLeviHighestWeight σ η)
    (hτ : τ.Occurs Z.coaction) (hσ : σ.Occurs Z.coaction) :
    D.cost (η + C.noncompactShift) - D.cost (ξ + C.noncompactShift) =
      C.leviCost η - C.leviCost ξ := by
  let x := ξ + (2 : ℕ) • C.leviRhoCompact
  let y := η + (2 : ℕ) • C.leviRhoCompact
  let s := (2 : ℕ) • (ω)
  have hx : ξ + C.noncompactShift + (2 : ℕ) • D.rho = x + s :=
    sub_eq_iff_eq_add.mp (C.shifted_compact_weight_eq _ ξ rfl).symm
  have hy : η + C.noncompactShift + (2 : ℕ) • D.rho = y + s :=
    sub_eq_iff_eq_add.mp (C.shifted_compact_weight_eq _ η rfl).symm
  have hdiff : y - x = η - ξ := by dsimp only [x, y]; abel
  have horth := C.weightForm_sub_rhoU_eq_zero_of_occurring_leviHighestWeights
    Z hZ lam hχ τ σ ξ η hξ hη hτ hσ
  have hs : D.weightForm (y - x) s = 0 := by
    rw [hdiff]
    change D.weightForm (η - ξ) ((2 : ℕ) • (ω)) = 0
    rw [map_nsmul, horth, nsmul_zero]
  have he : D.weightForm y s = D.weightForm x s := by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hs
    exact hs
  change D.weightForm _ _ - D.weightForm _ _ = D.weightForm y y - D.weightForm x x
  rw [hx, hy]
  simp only [map_add, LinearMap.add_apply]
  rw [D.symmetric.eq s y, D.symmetric.eq s x, he]
  ring

end ClassicalFPP.BottomLayerCartan
