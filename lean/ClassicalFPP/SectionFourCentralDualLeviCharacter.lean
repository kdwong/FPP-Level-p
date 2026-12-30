import ClassicalFPP.SectionFourCentralDualChamber
import ClassicalFPP.SectionFourParabolicCartanProjectionTransport
import ClassicalFPP.SectionFourCentralCommonRootCoordinates
import ClassicalFPP.PositiveRootSubalgebraSigns
import ClassicalFPP.RootGradingTransportComplex
import ClassicalFPP.SectionFourNativeChamberCharacter

/-! Transport of the normalized Levi infinitesimal character across
the ordered dual and the change of positive chamber. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable (r : ℕ)
local notation "P" => originalSymplecticCartanPair r
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀

private local instance : IsKilling ℝ g₀ := isKilling_sp
private local instance : IsKilling ℂ g := isKilling_complexification

variable (μ : Fin r → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (hc' : signedContent (dualWeight μ) ≠ 0)

local notation "μ'" => dualWeight μ
local notation "hμ'" => dualWeight_antitone μ hμ
local notation "Q" => originalContentParabolic r μ hμ hc
local notation "Q'" => originalContentParabolic r μ' hμ' hc'
local notation "H" => originalNativeFullCartan r
local notation "ιCartan" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "ιCartan'" => LieSubalgebra.inclusion (Q').cartan_le_levi
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ucenter" => envelopingCenterMapOfLieEquiv
local notation "T" => centralDualFineLeviLie r μ
local notation "F" => (centralDualFineLeviEquivalence r μ).functor

private theorem dualLevi_cartan_transport
    {L₁ L₂ D₁ D₂ W : Type}
    [LieRing L₁] [LieAlgebra ℂ L₁] [LieRing L₂] [LieAlgebra ℂ L₂]
    [LieRing D₁] [LieAlgebra ℂ D₁] [LieModule.IsTrivial D₁ D₁]
    [LieRing D₂] [LieAlgebra ℂ D₂] [LieModule.IsTrivial D₂ D₂]
    [AddCommGroup W] [Module ℂ W]
    (j₁ : D₁ →ₗ⁅ℂ⁆ L₁) (j₂ : D₂ →ₗ⁅ℂ⁆ L₂)
    (N₁ : LieSubalgebra ℂ L₁) (N₂ : LieSubalgebra ℂ L₂)
    (a t : L₂ ≃ₗ⁅ℂ⁆ L₁) (e : D₂ ≃ₗ⁅ℂ⁆ D₁)
    (hs : j₂.comp e.symm.toLieHom = a.symm.toLieHom.comp j₁)
    (hn : ∀ x : N₁, a.symm x.val ∈ N₂) (hz : ucenter a = ucenter t)
    (η ρ₁ : Module.Dual ℂ D₁) (ρ₂ : Module.Dual ℂ D₂) (hr : ρ₁.comp e.toLinearMap = ρ₂)
    (d : L₁ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (p : Subalgebra.center ℂ (U L₁) →ₐ[ℂ] U D₁)
    (hp : ∀ z : Subalgebra.center ℂ (U L₁), z.val - umap j₁ (p z) ∈ Submodule.span ℂ {u : U L₁ |
      ∃ (x : N₁) (v : U L₁), u = ι ℂ (x : L₁) * v})
    (hχ : HasInfinitesimalCharacter d ((cartanEnvelopingEvaluation (η + ρ₁)).comp p)) :
    ∃ q : Subalgebra.center ℂ (U L₂) →ₐ[ℂ] U D₂,
      (∀ z : Subalgebra.center ℂ (U L₂), z.val - umap j₂ (q z) ∈ Submodule.span ℂ {u : U L₂ |
        ∃ (x : N₂) (v : U L₂), u = ι ℂ (x : L₂) * v}) ∧
      HasInfinitesimalCharacter (d.comp t.toLieHom)
        ((cartanEnvelopingEvaluation (η.comp e.toLinearMap + ρ₂)).comp q) := by
  refine ⟨(umap e.symm.toLieHom).comp (p.comp (ucenter a)), ?_, ?_⟩
  · intro z
    have h := envelopingMap_mem_positive_left_span a.symm.toLieHom N₁ N₂ hn (hp (ucenter a z))
    have hi : umap a.symm.toLieHom (ucenter a z).val = z.val :=
      (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ a).symm_apply_apply z.val
    have hc : (umap a.symm.toLieHom).comp (umap j₁) = (umap j₂).comp (umap e.symm.toLieHom) := by
      rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp,
        ← TauCeti.UniversalEnvelopingAlgebra.map_comp, hs]
    rw [map_sub, hi, show umap a.symm.toLieHom (umap j₁ (p (ucenter a z))) =
        umap j₂ (umap e.symm.toLieHom (p (ucenter a z))) from
          DFunLike.congr_fun hc (p (ucenter a z))] at h
    exact h
  · have he : (cartanEnvelopingEvaluation (η.comp e.toLinearMap + ρ₂)).comp
        (umap e.symm.toLieHom) = cartanEnvelopingEvaluation (η + ρ₁) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      change cartanEnvelopingEvaluation _ (umap e.symm.toLieHom (ι ℂ x)) =
        cartanEnvelopingEvaluation _ (ι ℂ x)
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, cartanEnvelopingEvaluation_ι,
        cartanEnvelopingEvaluation_ι, ← hr]
      change η (e (e.symm x)) + ρ₁ (e (e.symm x)) = η x + ρ₁ x
      rw [e.apply_symm_apply]
    rw [← AlgHom.comp_assoc, he, hz, ← AlgHom.comp_assoc]
    exact HasInfinitesimalCharacter.comp_lieEquiv t hχ

private theorem dualLevi_pair_character
    {A₀ B₁ B₂ 𝔰 : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing 𝔰] [LieAlgebra ℝ 𝔰] [FiniteDimensional ℝ 𝔰]
    [IsSemisimple ℝ 𝔰] [IsKilling ℂ (ℂ ⊗[ℝ] 𝔰)]
    [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
    {D : CartanPair A₀ 𝔰} [D.pairCoordinates.Presentation] (R : ProperThetaStableParabolic D B₁) [R.ambientPair.Presentation]
    (S : ProperThetaStableParabolic D B₂) [S.ambientPair.Presentation]
    (a t : S.l ≃ₗ⁅ℂ⁆ R.l) (e : S.C.h ≃ₗ⁅ℂ⁆ R.C.h)
    (hi : (LieSubalgebra.inclusion S.cartan_le_levi).comp e.symm.toLieHom =
      a.symm.toLieHom.comp (LieSubalgebra.inclusion R.cartan_le_levi))
    (hn : ∀ x : R.leviPositiveRootSubalgebra, a.symm x.val ∈ S.leviPositiveRootSubalgebra)
    (hz : ucenter a = ucenter t) (hr : R.rhoL.comp e.toLinearMap = S.rhoL)
    (Z : Representations.{0} R.leviPair) (Y : Representations.{0} S.leviPair)
    (hy : ∀ χ, HasInfinitesimalCharacter (Z.action.comp t.toLieHom) χ →
      HasInfinitesimalCharacter Y.action χ)
    (ν : Module.Dual ℂ R.C.h) (hχ : R.HasLeviInfinitesimalCharacter Z ν) :
    S.HasLeviInfinitesimalCharacter Y (ν.comp e.toLinearMap) := by
  obtain ⟨p, hp, hZ⟩ := hχ
  obtain ⟨q, hq, hY⟩ := dualLevi_cartan_transport
    (LieSubalgebra.inclusion R.cartan_le_levi) (LieSubalgebra.inclusion S.cartan_le_levi)
    R.leviPositiveRootSubalgebra S.leviPositiveRootSubalgebra
    a t e hi hn hz ν R.rhoL S.rhoL hr Z.action p hp hZ
  exact ⟨q, hq, hy _ hY⟩

open ClassicalFPP.RationalComodule in
private theorem dualLevi_equivalence_action
    {B₁ B₂ 𝔤₁ 𝔤₂ : Type}
    [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
    [LieRing 𝔤₁] [LieAlgebra ℂ 𝔤₁] [LieRing 𝔤₂] [LieAlgebra ℂ 𝔤₂]
    (R : GKCoordinates B₁ 𝔤₁) [R.Presentation] (S : GKCoordinates B₂ 𝔤₂) [S.Presentation]
    (hsep : AlgebraicPointsSeparate B₂) (φ : B₁ ≃ₐc[ℂ] B₂) (t : 𝔤₂ ≃ₗ⁅ℂ⁆ 𝔤₁)
    (Z : Representations.{0} R)
    (hi : ∀ z, t (S.inclusion z) = R.inclusion (coordinateTangentMap φ.toBialgHom z))
    (ha : ∀ (p : B₂ →ₐ[ℂ] ℂ) (x : 𝔤₂),
      t (atPoint p S.adjoint x) = atPoint (p.comp φ.toAlgEquiv.toAlgHom) R.adjoint (t x)) :
    ∀ χ, HasInfinitesimalCharacter (Z.action.comp t.toLieHom) χ →
      HasInfinitesimalCharacter
        (((pairCoordinateEquivalenceOfIso R S hsep φ t hi ha).functor.obj Z).action) χ :=
  fun _ h ↦ h

/-- The Lie equivalence determining the character may differ from the
one defining the transported action by an automorphism acting trivially
on the centre. The PBW congruence uses the specified positive systems. -/
theorem centralDualFine_character_of_chamber
    (a : (Q').l ≃ₗ⁅ℂ⁆ (Q).l) (e : H ≃ₗ⁅ℂ⁆ H)
    (hCartan : (ιCartan').comp e.symm.toLieHom = a.symm.toLieHom.comp (ιCartan))
    (hPositive : ∀ x : (Q).leviPositiveRootSubalgebra,
      a.symm x.val ∈ (Q').leviPositiveRootSubalgebra)
    (hCentre : ucenter a = ucenter T)
    (hRho : (Q).rhoL.comp e.toLinearMap = (Q').rhoL)
    (Z : Representations.{0} (Q).leviPair) (initialParameter : Module.Dual ℂ H)
    (hχ : (Q).HasLeviInfinitesimalCharacter Z initialParameter) :
    (Q').HasLeviInfinitesimalCharacter ((F).obj Z) (initialParameter.comp e.toLinearMap) := by
  refine dualLevi_pair_character Q Q' a T e hCartan hPositive hCentre hRho
    Z ((F).obj Z) ?_ initialParameter hχ
  unfold centralDualFineLeviEquivalence
  exact dualLevi_equivalence_action
    (originalGradedLeviPair r (signedContent μ)) (originalGradedLeviPair r (signedContent μ'))
    (compactLeviComplexAlgebraicPointsSeparate r (signedContent μ'))
    (centralDualFineCoordinate r μ) T Z _ _

/-- The data of the chamber comparison for the actual two fine Levis.
Only the Cartan equations, positive roots, and the action on the centre
enter the transport of the infinitesimal character. -/
structure CentralDualFineChamber where
  levi : (Q').l ≃ₗ⁅ℂ⁆ (Q).l
  cartan : H ≃ₗ⁅ℂ⁆ H
  cartan_square : (ιCartan').comp cartan.symm.toLieHom = levi.symm.toLieHom.comp (ιCartan)
  positive : ∀ x : (Q).leviPositiveRootSubalgebra,
    levi.symm x.val ∈ (Q').leviPositiveRootSubalgebra
  centre : ucenter levi = ucenter T
  rhoL : (Q).rhoL.comp cartan.toLinearMap = (Q').rhoL
  rhoU : (Q).rhoU.comp cartan.toLinearMap = (Q').rhoU
  permutation : Equiv.Perm (Fin r)
  grading : ∀ i, |signedContent μ' i| = |signedContent μ (permutation i)|
  absoluteWeight : ∀ (γ : Module.Dual ℂ H) i,
    |((originalNativeFullWeightBasis r).repr (γ.comp cartan.toLinearMap) i).re| =
      |((originalNativeFullWeightBasis r).repr γ (permutation i)).re|

private theorem fineDual_half_sums
    {A₀ B₁ B₂ 𝔰 : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing 𝔰] [LieAlgebra ℝ 𝔰] [FiniteDimensional ℝ 𝔰]
    [IsSemisimple ℝ 𝔰] [IsKilling ℂ (ℂ ⊗[ℝ] 𝔰)]
    [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
    {D : CartanPair A₀ 𝔰} [D.pairCoordinates.Presentation] (R : ProperThetaStableParabolic D B₁) [R.ambientPair.Presentation]
    (S : ProperThetaStableParabolic D B₂) [S.ambientPair.Presentation]
    (e : R.C.h ≃ₗ⁅ℂ⁆ S.C.h) (k : R.C.h.root ≃ S.C.h.root)
    (hk : ∀ α X, (k α).1 (e X) = α.1 X)
    (hg : e R.grading = S.grading)
    (ho : ∀ β : S.C.h.root, 0 < (β.1 (e R.C.positiveElement)).re ↔
      0 < (β.1 S.C.positiveElement).re) :
    R.rhoL.comp e.symm.toLinearMap = S.rhoL ∧
    R.rhoU.comp e.symm.toLinearMap = S.rhoU := by
  classical
  have hpos (α : R.C.h.root) : R.C.rootBase.IsPos α ↔ S.C.rootBase.IsPos (k α) := by
    rw [R.C.rootBase_isPos_iff α, S.C.rootBase_isPos_iff (k α), ← ho (k α), hk]
  have hgr (α : R.C.h.root) : ((k α).1 S.grading).re = (α.1 R.grading).re := by
    rw [← hg, hk]
  constructor
  · apply LinearMap.ext
    intro Y
    obtain ⟨X, rfl⟩ := e.surjective Y
    change R.rhoL (e.symm (e X)) = S.rhoL (e X)
    rw [e.symm_apply_apply]
    simp only [ProperThetaStableParabolic.rhoL, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.sum_apply, Finset.sum_filter]
    apply congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z)
    apply Fintype.sum_equiv k
    intro α
    rw [← hpos α, hgr α]
    by_cases hα : R.C.rootBase.IsPos α ∧ (α.1 R.grading).re = 0
    · simp only [if_pos hα]
      exact (hk α X).symm
    · simp only [if_neg hα, LinearMap.zero_apply]
  · apply LinearMap.ext
    intro Y
    obtain ⟨X, rfl⟩ := e.surjective Y
    change R.rhoU (e.symm (e X)) = S.rhoU (e X)
    rw [e.symm_apply_apply]
    simp only [ProperThetaStableParabolic.rhoU, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.sum_apply, Finset.sum_filter]
    apply congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z)
    apply Fintype.sum_equiv k
    intro α
    rw [hgr α]
    by_cases hα : 0 < (α.1 R.grading).re
    · simp only [if_pos hα]
      exact (hk α X).symm
    · simp only [if_neg hα, LinearMap.zero_apply]

/-- The ordered dual with its corrected grading and positive system. -/
def centralDualFineChamber_of_root_order
    (a : (Q').l ≃ₗ⁅ℂ⁆ (Q).l) (A : g ≃ₗ⁅ℂ⁆ g)
    (hA : ∀ X : (Q).l, (a.symm X : g) = A (X : g))
    (hMap : (H).map A.toLieHom = H)
    (hGrade : (A.ofSubalgebras H H hMap) (Q).grading = (Q').grading)
    (hOrder : ∀ β : (H).root, 0 < (β.1 ((A.ofSubalgebras H H hMap) (Q).C.positiveElement)).re ↔
      0 < (β.1 (Q').C.positiveElement).re)
    (hCentre : ucenter a = ucenter T)
    (σ : Equiv.Perm (Fin r))
    (hLabel : ∀ i, |signedContent μ' i| = |signedContent μ (σ i)|)
    (hWeight : ∀ (γ : Module.Dual ℂ H) i,
      |((originalNativeFullWeightBasis r).repr
        (γ.comp (A.ofSubalgebras H H hMap).symm.toLinearMap) i).re| =
      |((originalNativeFullWeightBasis r).repr γ (σ i)).re|) :
    CentralDualFineChamber r μ hμ hc hc' := by
  classical
  let E := A.ofSubalgebras H H hMap
  let hk₀ := exists_rootEquiv_with_weights H H A hMap
  have hρ := fineDual_half_sums Q Q' E hk₀.choose hk₀.choose_spec.1 hGrade hOrder
  refine ⟨a, E.symm, ?_, ?_, hCentre, hρ.1, hρ.2, σ, hLabel, hWeight⟩
  · apply LieHom.ext
    intro X
    apply Subtype.ext
    change (E X : g) = (a.symm ((ιCartan) X) : g)
    rw [hA]
    rfl
  · intro X
    change ((a.symm X.val : (Q').l) : g) ∈ positiveRootSubalgebra H (Q').C.positiveElement
    rw [hA]
    have h := positiveRootSubalgebra_comap_of_complex_lieEquiv A H H hMap (Q).C.positiveElement
    rw [(positiveRootSubalgebra_eq_iff_root_signs H (E (Q).C.positiveElement)
      (Q').C.positiveElement).mpr hOrder] at h
    exact (congrArg (fun N : LieSubalgebra ℂ g ↦ (X.val : g) ∈ N) h).mp X.property

/-- Transport and restore the character on the same inducing module.
The grading labels and the absolute restored coordinates have the same
permutation. -/
theorem centralDualFine_restored_character
    (X : CentralDualFineChamber r μ hμ hc hc')
    (Z : Representations.{0} (Q).leviPair) (initialParameter : Module.Dual ℂ H)
    (hχ : (Q).HasLeviInfinitesimalCharacter Z initialParameter) :
    ∃ (initialParameter' : Module.Dual ℂ H) (σ : Equiv.Perm (Fin r)),
      (Q').HasLeviInfinitesimalCharacter ((F).obj Z) initialParameter' ∧
      (∀ i, |signedContent μ' i| = |signedContent μ (σ i)|) ∧
      ∀ i, |((originalNativeFullWeightBasis r).repr
        (initialParameter' + (show Module.Dual ℂ H from (Q').rhoU)) i).re| =
        |((originalNativeFullWeightBasis r).repr
          (initialParameter + (show Module.Dual ℂ H from (Q).rhoU)) (σ i)).re| := by
  refine ⟨initialParameter.comp X.cartan.toLinearMap, X.permutation,
    centralDualFine_character_of_chamber r μ hμ hc hc' X.levi X.cartan X.cartan_square
      X.positive X.centre X.rhoL Z initialParameter hχ, X.grading, ?_⟩
  intro i
  let ρ : Module.Dual ℂ H := (Q).rhoU
  let ρ' : Module.Dual ℂ H := (Q').rhoU
  have hρ : ρ.comp X.cartan.toLinearMap = ρ' := X.rhoU
  have hsum : initialParameter.comp X.cartan.toLinearMap + ρ' =
      (initialParameter + ρ).comp X.cartan.toLinearMap := by
    rw [← hρ, LinearMap.add_comp]
  exact (congrArg (fun z : Module.Dual ℂ H ↦
    |((originalNativeFullWeightBasis r).repr z i).re|) hsum).trans
      (X.absoluteWeight (initialParameter + ρ) i)

private theorem fineDual_center_comp {L M : Type}
    [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
    (f : L ≃ₗ⁅ℂ⁆ L) (t : L ≃ₗ⁅ℂ⁆ M)
    (hf : ∀ z : Subalgebra.center ℂ (U L), umap f.toLieHom z.val = z.val) :
    ucenter (f.symm.trans t) = ucenter t := by
  have hfix (z : Subalgebra.center ℂ (U L)) : ucenter f z = z := Subtype.ext (hf z)
  apply AlgHom.ext
  intro z
  have hfix' : ucenter f.symm z = z :=
    (hfix _).symm.trans (envelopingCenterMapOfLieEquiv_symm_apply f z)
  apply Subtype.ext
  change umap (t.toLieHom.comp f.symm.toLieHom) z.val = umap t.toLieHom z.val
  rw [TauCeti.UniversalEnvelopingAlgebra.map_comp, AlgHom.comp_apply]
  exact congrArg (umap t.toLieHom) (congrArg Subtype.val hfix')

private theorem fineDual_weight_abs
    (e : H ≃ₗ⁅ℂ⁆ H) (σ : Equiv.Perm (Fin r)) (ε : Fin r → Bool)
    (he : ∀ (X : H) (i : Fin r), originalNativeFullCartanCoordinates r (e X) i =
      if ε i then -originalNativeFullCartanCoordinates r X (σ i)
      else originalNativeFullCartanCoordinates r X (σ i))
    (γ : Module.Dual ℂ H) (i : Fin r) :
    |((originalNativeFullWeightBasis r).repr (γ.comp e.symm.toLinearMap) i).re| =
      |((originalNativeFullWeightBasis r).repr γ (σ i)).re| := by
  let C := originalNativeFullCartanCoordinates r
  let u (j : Fin r) := C.symm (Pi.single j 1)
  let b : ℂ := if ε i then -1 else 1
  have hunit : e (u (σ i)) = b • u i := by
    apply C.injective
    funext j
    rw [he, map_smul]
    simp only [u, C, LinearEquiv.apply_symm_apply, Pi.smul_apply]
    by_cases hj : j = i
    · subst j
      cases hε : ε i <;> simp [b, hε]
    · have hs := σ.injective.ne hj
      simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hs]
  let ψ := γ.comp e.symm.toLinearMap
  have hψ : ψ (e (u (σ i))) = γ (u (σ i)) := congrArg γ (e.symm_apply_apply _)
  rw [hunit, map_smul, smul_eq_mul] at hψ
  rw [nativeWeight_repr, nativeWeight_repr]
  change |(ψ (u i)).re| = |(γ (u (σ i))).re|
  rw [← hψ]
  cases hε : ε i <;> simp [b, hε]


private theorem fineDual_comp_cartan
    {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] (D : LieSubalgebra ℂ 𝔤)
    (J G : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (R V : D ≃ₗ[ℂ] D)
    (hR : ∀ X : D, J X.val = (R X).val) (hG : ∀ X : D, G X.val = (V X).val)
    (hRR : ∀ X : D, R (R X) = X) :
    ∃ h : D.map (J.symm.trans G).toLieHom = D,
      ∀ X : D, (J.symm.trans G).ofSubalgebras D D h X = (R.trans V) X := by
  have hJ (X : D) : J.symm X.val = (R X).val := by
    apply J.injective
    change J (J.symm X.val) = J (R X).val
    exact (J.apply_symm_apply X.val).trans
      ((hR (R X)).trans (congrArg Subtype.val (hRR X))).symm
  have he (X : D) : (J.symm.trans G) X.val = ((R.trans V) X).val :=
    (congrArg G (hJ X)).trans (hG (R X))
  have hm : D.map (J.symm.trans G).toLieHom = D := by
    apply SetLike.ext
    intro X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact (congrArg (fun Z : 𝔤 ↦ Z ∈ D) (he ⟨Y, hY⟩)).mpr ((R.trans V) ⟨Y, hY⟩).property
    · intro hX
      obtain ⟨Y, hY⟩ := (R.trans V).surjective ⟨X, hX⟩
      exact ⟨Y.val, Y.property, (he Y).trans (congrArg Subtype.val hY)⟩
  exact ⟨hm, fun X ↦ Subtype.ext (he X)⟩

private theorem fineDual_comp_levi
    {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] (L₁ L₂ : LieSubalgebra ℂ 𝔤)
    (J G : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (t : L₂ ≃ₗ⁅ℂ⁆ L₁) (f : L₂ ≃ₗ⁅ℂ⁆ L₂)
    (ht : ∀ X : L₁, (t.symm X).val = J.symm X.val)
    (hf : ∀ X : L₂, (f X).val = G X.val) (X : L₁) :
    ((f.symm.trans t).symm X).val = (J.symm.trans G) X.val :=
  (hf (t.symm X)).trans (congrArg G (ht X))

private theorem fineDual_reflected_parameters
    (e : H ≃ₗ⁅ℂ⁆ H) (V : H ≃ₗ[ℂ] H)
    (he : ∀ X : H, e X = V (originalSignedCartanEquiv r Fin.revPerm (fun _ ↦ false) X))
    (v : Fin r → ℝ) :
    e (originalNativeFullCartanParameter r v) =
      V (originalNativeFullCartanParameter r (fun i ↦ -v i.rev)) :=
  (he (originalNativeFullCartanParameter r v)).trans
    (congrArg V (originalSignedCartanEquiv_parameter r Fin.revPerm (fun _ ↦ false) v))

private theorem fineDual_reflected_chamber
    (e : H ≃ₗ⁅ℂ⁆ H)
    (he : ∀ v : Fin r → ℝ, e (originalNativeFullCartanParameter r v) =
      originalSignedCartanEquiv r (fineSitePartnerPerm μ' hμ') (fineSiteCorrectionSign μ')
        (originalNativeFullCartanParameter r (fun i ↦ -v i.rev))) :
    e (originalNativeFullCartanParameter r (signedContent μ)) =
      originalNativeFullCartanParameter r (signedContent μ') ∧
    ∀ β : (H).root,
      0 < (β.1 (e (originalNativeFullCartanParameter r (originalLowestPositiveVector μ)))).re ↔
        0 < (β.1 (originalNativeFullCartanParameter r (originalLowestPositiveVector μ'))).re := by
  constructor
  · have hs : (fun i : Fin r ↦ -signedContent μ i.rev) = signedContent μ' :=
      (funext (dualWeight_signedContent μ)).symm
    rw [he, hs, originalSignedCartanEquiv_parameter, funext (fineSiteCorrection_grading μ' hμ')]
  · intro β
    rw [he (originalLowestPositiveVector μ)]
    exact fineSiteCorrection_dual_positive_roots μ hμ β

private theorem fineDual_reflected_row
    (e : H ≃ₗ⁅ℂ⁆ H) (σ₀ : Equiv.Perm (Fin r)) (ε₀ : Fin r → Bool)
    (he : ∀ X : H, e X = originalSignedCartanEquiv r σ₀ ε₀
      (originalSignedCartanEquiv r Fin.revPerm (fun _ ↦ false) X))
    (X : H) (i : Fin r) :
    originalNativeFullCartanCoordinates r (e X) i =
      if ε₀ i then -originalNativeFullCartanCoordinates r X (σ₀ i).rev
      else originalNativeFullCartanCoordinates r X (σ₀ i).rev := by
  rw [he X, originalSignedCartanEquiv_coordinates, originalSignedCartanEquiv_coordinates]
  let z := originalNativeFullCartanCoordinates r X (σ₀ i).rev
  change (if ε₀ i then -z else -(-z)) = (if ε₀ i then -z else z)
  rw [neg_neg]

/-- The chamber comparison for the actual reflected fine Levi. Its
correction exchanges exactly the tied signed sites. -/
theorem centralDualFineChamber_exists :
    Nonempty (CentralDualFineChamber r μ hμ hc hc') := by
  classical
  obtain ⟨G, f, hfG, hG, hf⟩ := fineTiedSite_conjugation_cartan μ' hμ'
  let σ₀ := fineSitePartnerPerm μ' hμ'
  let ε₀ := fineSiteCorrectionSign μ'
  let V := originalSignedCartanEquiv r σ₀ ε₀
  let R := originalSignedCartanEquiv r Fin.revPerm (fun _ ↦ false)
  let J := centralDualOrderedLie r
  let A := J.symm.trans G
  let a : (Q').l ≃ₗ⁅ℂ⁆ (Q).l := f.symm.trans T
  let C := originalNativeFullCartanCoordinates r
  let σ : Equiv.Perm (Fin r) := σ₀.trans Fin.revPerm
  have hRR (X : H) : R (R X) = X := by
    apply C.injective
    simp only [C, R, originalSignedCartanEquiv_coordinates]
    funext i
    simp [signedCoordinateChange]
  obtain ⟨hMap, hE₀⟩ := fineDual_comp_cartan H J G R V centralDualOrdered_cartan hG hRR
  let e := A.ofSubalgebras H H hMap
  have hE (X : H) : e X = V (R X) := hE₀ X
  have hA : ∀ X : (Q).l, (a.symm X : g) = A (X : g) :=
    fineDual_comp_levi (Q).l (Q').l J G T f (fun _ ↦ rfl) hfG
  have hParam := fineDual_reflected_parameters r e V hE
  have hChamber := fineDual_reflected_chamber r μ hμ e hParam
  have hCentre : ucenter a = ucenter T := fineDual_center_comp f T hf
  have hrow := fineDual_reflected_row r e σ₀ ε₀ hE
  have hLabel (i : Fin r) : |signedContent μ' i| = |signedContent μ (σ i)| := by
    rw [← fineSiteCorrection_grading μ' hμ' i]
    change abs (if ε₀ i then signedContent μ' (σ₀ i) else -signedContent μ' (σ₀ i)) =
      |signedContent μ (σ₀ i).rev|
    rw [dualWeight_signedContent μ (σ₀ i)]
    split <;> simp only [abs_neg, neg_neg]
  have hWeight := fineDual_weight_abs r e σ ε₀ hrow
  exact ⟨centralDualFineChamber_of_root_order r μ hμ hc hc' a A hA hMap hChamber.1 hChamber.2
    hCentre σ hLabel hWeight⟩

end ClassicalFPP.SectionFour
