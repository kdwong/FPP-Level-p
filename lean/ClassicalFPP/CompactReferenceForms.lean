import ClassicalFPP.CompactLieMatrixUnitarity
import ClassicalFPP.CartanHermitianForm
import ClassicalFPP.CompactLieReductive
import ClassicalFPP.LeviCartanTriangular
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.InvariantEnvelopingMultiplicity
import ClassicalFPP.FiniteIsotypicSchur
import ClassicalFPP.RationalConnectedSesquilinearForm
import ClassicalFPP.LeviChamberHalfSum
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section

open CategoryTheory LieAlgebra LieModule Matrix
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups Langlands.RootData
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.CartanPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]

local notation "𝒜" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "𝔨" => P.k
local notation "𝔨₀" => P.kReal
local notation "U" => UniversalEnvelopingAlgebra ℂ (𝔨)

private def compactComplexification : ℂ ⊗[ℝ] 𝔨₀ ≃ₗ⁅ℂ⁆ 𝔨 :=
  LieEquiv.ofInjective (complexificationLieHom P.kReal.incl)
    (injective_complexification_of_injective P.kReal.incl.toLinearMap Subtype.val_injective)

private abbrev compactRealElement (Y : 𝔨₀) : 𝔨 :=
  P.compactComplexification ((1 : ℂ) ⊗ₜ[ℝ] Y)

private theorem compactRealElement_center (Y : 𝔨₀)
    (hY : Y ∈ LieAlgebra.center ℝ 𝔨₀) :
    P.compactRealElement Y ∈ LieAlgebra.center ℂ 𝔨 := by
  apply (mem_maxTrivSubmodule ℂ 𝔨 𝔨 _).mpr
  intro X
  obtain ⟨z, rfl⟩ := P.compactComplexification.surjective X
  change ⁅P.compactComplexification z, P.compactComplexification ((1 : ℂ) ⊗ₜ[ℝ] Y)⁆ = 0
  rw [← P.compactComplexification.map_lie z ((1 : ℂ) ⊗ₜ[ℝ] Y)]
  suffices ⁅z, (1 : ℂ) ⊗ₜ[ℝ] Y⁆ = 0 by rw [this, map_zero]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [add_lie, hx, hy, add_zero]
  | tmul a x =>
      change (a * 1) ⊗ₜ[ℝ] ⁅x, Y⁆ = 0
      rw [(mem_maxTrivSubmodule ℝ 𝔨₀ 𝔨₀ Y).mp hY x, TensorProduct.tmul_zero]

/-- The enveloping algebra of a connected compact Lie pair acts on each
irreducible finite-dimensional module through the full endomorphism algebra. -/
theorem compactEnveloping_action_surjective (hA : AlgebraicPointsSeparate 𝒜)
    (T : Representations.{u} (P.compactLiePair hA)) [FiniteDimensional ℂ T.V]
    (hconn : ∀ a : 𝒜, a * a = a → a = 0 ∨ a = 1) (hT : T.IsIrreducible) :
    Function.Surjective (UniversalEnvelopingAlgebra.lift ℂ T.action) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ 𝒜) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  letI : Nontrivial T.V := hT.1
  let _ : Module U T.V := T.envelopingModule
  let _ : IsScalarTower ℂ U T.V := T.envelopingScalarTower
  letI : IsSimpleModule U T.V := T.enveloping_isSimpleModule_of_connected hA hconn hT
  have htop : (⊤ : Submodule ℂ T.V) ≠ ⊥ := top_ne_bot
  have hEnd (F : Module.End U T.V) : ∃ c : ℂ, ∀ v, F v = c • v :=
    endomorphism_scalar_of_finite_stable_subspace (⊤ : Submodule ℂ T.V) htop
      (fun _ _ _ ↦ Submodule.mem_top) F
  intro f
  obtain ⟨a, ha⟩ := exists_smul_on_finite_subspace hEnd
    (LinearMap.id : T.V →ₗ[ℂ] T.V) f Function.injective_id
  refine ⟨a, LinearMap.ext fun v ↦ ?_⟩
  exact ha v

private theorem compact_trace_re_of_real_highestWeight (hA : AlgebraicPointsSeparate 𝒜)
    (T : Representations.{u} (P.compactLiePair hA)) [FiniteDimensional ℂ T.V]
    (D : CompactWeightData P) (μ : Module.Dual ℂ D.h)
    (hμ : ∀ H : D.h, ∀ Y : 𝔨₀, ((H : 𝔨) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (μ H).im = 0)
    (hgen : Function.Surjective (UniversalEnvelopingAlgebra.lift ℂ T.action))
    (v : T.V) (hv : v ≠ 0) (hw : ∀ H : D.h, T.action (H : 𝔨) v = μ H • v)
    (Y : 𝔨₀) : (LinearMap.trace ℂ T.V (T.action (P.compactRealElement Y))).re = 0 := by
  letI := hasCentralRadical_of_fixed_image P.theta P.isCartan P.kReal.incl Subtype.val_injective
    (fun x ↦ (mem_fixedLieSubalgebra P.theta _).mp x.property)
  let j : 𝔨₀ →ₗ[ℝ] 𝔨 :=
    (P.compactComplexification.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp
      (TensorProduct.mk ℝ ℂ 𝔨₀ (1 : ℂ))
  let tr := ((LinearMap.trace ℂ T.V).comp T.action.toLinearMap).restrictScalars ℝ ∘ₗ j
  have hker : Submodule.span ℝ {v : 𝔨₀ | ∃ a b : 𝔨₀, ⁅a, b⁆ = v} ≤ tr.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    apply LinearMap.mem_ker.mpr
    change LinearMap.trace ℂ T.V (T.action (P.compactRealElement ⁅x, y⁆)) = 0
    have hj : P.compactRealElement ⁅x, y⁆ =
        ⁅P.compactRealElement x, P.compactRealElement y⁆ := by
      change P.compactComplexification ((1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆) =
        ⁅P.compactComplexification ((1 : ℂ) ⊗ₜ[ℝ] x),
          P.compactComplexification ((1 : ℂ) ⊗ₜ[ℝ] y)⁆
      rw [← P.compactComplexification.map_lie ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y)]
      congr 1
      change (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ = (1 * 1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆
      rw [one_mul]
    rw [hj]
    rw [T.action.map_lie, LinearMap.trace_lie]
  have hy : Y ∈ (LieAlgebra.center ℝ 𝔨₀).toSubmodule ⊔
      (derivedSeries ℝ 𝔨₀ 1).toSubmodule := by
    rw [center_sup_derived_toSubmodule]
    exact Submodule.mem_top
  obtain ⟨z, hz, y, hy', rfl⟩ := Submodule.mem_sup.mp hy
  have hySpan : y ∈ Submodule.span ℝ {v : 𝔨₀ | ∃ a b : 𝔨₀, ⁅a, b⁆ = v} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq]
    exact hy'
  have htr : tr y = 0 := hker hySpan
  change (tr (z + y)).re = 0
  rw [map_add, htr, add_zero]
  let Z := P.compactRealElement z
  have hZ := P.compactRealElement_center z hz
  letI := D.isCartan
  let H : D.h := ⟨Complex.I • Z, center_le_of_isCartanSubalgebra D.h ((LieAlgebra.center ℂ 𝔨).smul_mem _ hZ)⟩
  have hH : ((H : 𝔨) : 𝔤) = Complex.I ⊗ₜ[ℝ] (z : g₀) := by
    change Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (z : g₀)) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hreal := hμ H z hH
  have hcentral (a : U) : Commute (T.action (H : 𝔨)) ((UniversalEnvelopingAlgebra.lift ℂ T.action) a) := by
    let ρ := UniversalEnvelopingAlgebra.lift ℂ T.action
    change Commute (T.action (H : 𝔨)) (ρ a)
    induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | «ι» x =>
        rw [show ρ (UniversalEnvelopingAlgebra.ι ℂ x) = T.action x from
          UniversalEnvelopingAlgebra.lift_ι_apply ℂ T.action x]
        have hx : ⁅x, (H : 𝔨)⁆ = 0 :=
          (mem_maxTrivSubmodule ℂ 𝔨 𝔨 _).mp ((LieAlgebra.center ℂ 𝔨).smul_mem _ hZ) x
        have hH' : ⁅(H : 𝔨), x⁆ = 0 := by rw [← lie_skew (H : 𝔨) x, hx, neg_zero]
        apply sub_eq_zero.mp
        change ⁅T.action (H : 𝔨), T.action x⁆ = 0
        calc
          _ = T.action ⁅(H : 𝔨), x⁆ := (T.action.map_lie (H : 𝔨) x).symm
          _ = 0 := hH'.symm ▸ map_zero T.action
    | algebraMap c =>
        rw [ρ.commutes]
        exact Algebra.commute_algebraMap_right c (T.action (H : 𝔨))
    | add a b ha hb =>
        rw [map_add ρ]
        exact ha.add_right hb
    | mul a b ha hb =>
        rw [map_mul ρ]
        exact ha.mul_right hb
  have hscalar : T.action (H : 𝔨) = μ H • LinearMap.id := by
    apply LinearMap.ext
    intro w
    let f := (Module.Projective.exists_dual_eq_one (K := ℂ) hv).choose
    have hf : f v = 1 := (Module.Projective.exists_dual_eq_one (K := ℂ) hv).choose_spec
    obtain ⟨a, ha⟩ := hgen (f.smulRight w)
    have hav : (UniversalEnvelopingAlgebra.lift ℂ T.action) a v = w := by
      rw [ha, LinearMap.smulRight_apply, hf, one_smul]
    have he := LinearMap.congr_fun (hcentral a).eq v
    let A := (UniversalEnvelopingAlgebra.lift ℂ T.action) a
    change T.action (H : 𝔨) (A v) = A (T.action (H : 𝔨) v) at he
    change T.action (H : 𝔨) w = μ H • w
    exact (congrArg (T.action (H : 𝔨)) hav.symm).trans
      (he.trans ((congrArg A (hw H)).trans
        ((A.map_smul (μ H) v).trans (congrArg (fun u ↦ μ H • u) hav))))
  have htrace : Complex.I * tr z = μ H * (Module.finrank ℂ T.V : ℂ) := by
    change Complex.I * (LinearMap.trace ℂ T.V) (T.action Z) = _
    have hI : T.action (H : 𝔨) = Complex.I • T.action Z := T.action.map_smul Complex.I Z
    have he := congrArg (LinearMap.trace ℂ T.V) hscalar
    simpa only [hI, map_smul, LinearMap.trace_id, smul_eq_mul] using he
  have hi := congrArg Complex.im htrace
  simpa [Complex.mul_im, hreal] using hi

/-- A finite-dimensional irreducible compact joint module with a highest
weight real on the imaginary compact Cartan admits an invariant positive
Hermitian reference form for its original rational action. -/
theorem compact_exists_positive_reference_of_real_highestWeight (hA : AlgebraicPointsSeparate 𝒜)
    (T : Representations.{u} (P.compactLiePair hA)) [FiniteDimensional ℂ T.V]
    (hconn : ∀ a : 𝒜, a * a = a → a = 0 ∨ a = 1)
    (hreal : P.AdjointDefinedOverReal) (hT : T.IsIrreducible)
    (D : CompactWeightData P) (μ : Module.Dual ℂ D.h)
    (hμ : ∀ H : D.h, ∀ Y : 𝔨₀, ((H : 𝔨) : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (μ H).im = 0)
    (v : T.V) (hv : v ≠ 0) (hw : ∀ H : D.h, T.action (H : 𝔨) v = μ H • v) :
    T.IsUnitarizable (P.compactLiePairConjugation hA hreal) := by
  let γ := P.compactLiePairConjugation hA hreal
  letI : FiniteDimensional ℂ 𝔨 := FiniteDimensional.of_injective P.k.incl.toLinearMap Subtype.val_injective
  letI : Nontrivial T.V := hT.1
  letI : Nonempty (Fin (Module.finrank ℂ T.V)) :=
    Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := ℂ) (M := T.V))
  let d := Module.finBasis ℂ T.V
  let r := (LinearMap.toMatrixAlgEquiv d).toAlgHom.toLieHom.comp T.action
  have hgen := compactEnveloping_action_surjective
    (P := P) (hA := hA) (hconn := hconn) (T := T) hT
  have hr : Function.Surjective (UniversalEnvelopingAlgebra.lift ℂ r) := by
    have he : UniversalEnvelopingAlgebra.lift ℂ r =
        (LinearMap.toMatrixAlgEquiv d).toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ T.action) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      ext X
      simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, UniversalEnvelopingAlgebra.lift_ι_apply,
        AlgHom.coe_comp, Function.comp_apply]
      rfl
    rw [he]
    exact (LinearMap.toMatrixAlgEquiv d).surjective.comp hgen
  let p : 𝔨 →ₗ⋆[ℂ] 𝔨 →ₗ[ℂ] ℂ :=
    ((P.cartanHermitianForm).comp P.k.incl.toLinearMap).compl₂ P.k.incl.toLinearMap
  have hs : p.IsSymm := ⟨fun x y ↦ P.cartanHermitianForm_symm.eq (x : 𝔤) (y : 𝔤)⟩
  have hp (x : 𝔨) (hx : x ≠ 0) : 0 < (p x x).re :=
    P.cartanHermitianForm_positive x (fun h ↦ hx (Subtype.ext h))
  letI : InnerProductSpace.Core ℂ 𝔨 := positiveHermitianCore p hs hp
  letI : NormedAddCommGroup 𝔨 := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ 𝔨 := InnerProductSpace.ofCore inferInstance
  let a := stdOrthonormalBasis ℂ 𝔨
  let e := a.toBasis.equivFun
  have hcartan_skew (Y : 𝔨₀) (x y : 𝔨) :
      p ⁅P.compactRealElement Y, x⁆ y = -p x ⁅P.compactRealElement Y, y⁆ := by
    let X : 𝔤 := (1 : ℂ) ⊗ₜ[ℝ] (Y : g₀)
    have hX : complexificationConjugation g₀ X = X := by
      simp [X, complexificationConjugation_tmul]
    let Z := P.compactRealElement Y
    let c := complexificationConjugation g₀
    let κ := LieModule.traceForm ℂ 𝔤 𝔤
    change P.cartanHermitianForm ((⁅Z, x⁆ : 𝔨) : 𝔤) y =
      -P.cartanHermitianForm (x : 𝔤) (⁅Z, y⁆ : 𝔨)
    rw [P.cartanHermitianForm_compact ((⁅Z, x⁆ : 𝔨) : 𝔤) y,
      P.cartanHermitianForm_compact (x : 𝔤) (⁅Z, y⁆ : 𝔨)]
    change -κ (c ⁅X, (x : 𝔤)⁆) (y : 𝔤) = -(-κ (c (x : 𝔤)) ⁅X, (y : 𝔤)⁆)
    rw [c.map_lie, hX]
    exact congrArg Neg.neg (LieModule.traceForm_apply_lie_apply' ℂ 𝔤 𝔤 X (c x) y)
  have htr (x : 𝔨) (hx : x ∈ Set.range P.compactRealElement) : (r x).trace.re = 0 := by
    obtain ⟨Y, rfl⟩ := hx
    rw [show (r (P.compactRealElement Y)).trace =
        LinearMap.trace ℂ T.V (T.action (P.compactRealElement Y)) from
      (LinearMap.trace_eq_matrix_trace ℂ d _).symm]
    exact P.compact_trace_re_of_real_highestWeight hA T D μ hμ hgen v hv hw Y
  have ha (x : 𝔨) (hx : x ∈ Set.range P.compactRealElement) :
      let M := LinearMap.toMatrix' ((e.toLinearMap.comp (LieAlgebra.ad ℂ 𝔨 x)).comp e.symm.toLinearMap)
      Mᴴ = -M := by
    obtain ⟨Y, rfl⟩ := hx
    let L : Module.End ℂ 𝔨 := LieAlgebra.ad ℂ 𝔨 (P.compactRealElement Y)
    have hL : LinearMap.adjoint L = -L := by
      apply LinearMap.ext
      intro x
      apply ext_inner_left ℂ
      intro y
      refine (LinearMap.adjoint_inner_right L y x).trans ?_
      change p (L y) x = p y (-L x)
      rw [map_neg]
      exact hcartan_skew Y y x
    have hML : LinearMap.toMatrix' ((e.toLinearMap.comp L).comp e.symm.toLinearMap) =
        LinearMap.toMatrix a.toBasis a.toBasis L := by
      ext i j
      simp [LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply, e]
    change (LinearMap.toMatrix' ((e.toLinearMap.comp L).comp e.symm.toLinearMap))ᴴ =
      -(LinearMap.toMatrix' ((e.toLinearMap.comp L).comp e.symm.toLinearMap))
    rw [hML, ← LinearMap.toMatrix_adjoint a a L, hL, map_neg]
  obtain ⟨b, hb, hskew, hbpos⟩ := exists_positive_form_of_compact_lie_action
    r hr e (Set.range P.compactRealElement) htr ha
  let B := ((b.comp d.equivFun.toLinearMap).compl₂ d.equivFun.toLinearMap)
  have hBsymm : B.IsSymm :=
    ⟨fun x y ↦ hb.eq (d.equivFun x) (d.equivFun y)⟩
  have hBpos (x : T.V) (hx : x ≠ 0) : 0 < (B x x).re :=
    hbpos _ (fun h ↦ hx (d.equivFun.injective (h.trans d.equivFun.map_zero.symm)))
  have hrealform (Y : 𝔨₀) (x y : T.V) :
      B (T.action (P.compactRealElement Y) x) y =
        -B x (T.action (P.compactRealElement Y) y) := by
    have h := hskew _ ⟨Y, rfl⟩ (d.equivFun x) (d.equivFun y)
    change b ((LinearMap.toMatrix d d (T.action (P.compactRealElement Y))) *ᵥ d.equivFun x)
        (d.equivFun y) +
      b (d.equivFun x)
        ((LinearMap.toMatrix d d (T.action (P.compactRealElement Y))) *ᵥ d.equivFun y) = 0 at h
    apply eq_neg_iff_add_eq_zero.mpr
    change b (d.equivFun (T.action (P.compactRealElement Y) x)) (d.equivFun y) +
      b (d.equivFun x) (d.equivFun (T.action (P.compactRealElement Y) y)) = 0
    have hmul (u : T.V) : LinearMap.toMatrix d d (T.action (P.compactRealElement Y)) *ᵥ
        d.equivFun u = d.equivFun (T.action (P.compactRealElement Y) u) :=
      LinearMap.toMatrix_mulVec_repr d d (T.action (P.compactRealElement Y)) u
    simpa only [hmul] using h
  have hlie (X : 𝔨) (x y : T.V) : B (T.action X x) y = B x (-T.action (γ.lie X) y) := by
    obtain ⟨Z, rfl⟩ := P.compactComplexification.surjective X
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
        simp only [map_add, LinearMap.add_apply, neg_add, ha, hb]
    | tmul z Y =>
        have hz : P.compactComplexification (z ⊗ₜ[ℝ] Y) = z • P.compactRealElement Y := by
          rw [← map_smul]
          congr 1
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hY : γ.lie (P.compactRealElement Y) = P.compactRealElement Y := by
          apply Subtype.ext
          change complexificationConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] (Y : g₀)) =
            (1 : ℂ) ⊗ₜ[ℝ] (Y : g₀)
          simp [complexificationConjugation_tmul]
        change B (T.action (P.compactComplexification (z ⊗ₜ[ℝ] Y)) x) y =
          B x (-T.action (γ.lie (P.compactComplexification (z ⊗ₜ[ℝ] Y))) y)
        rw [hz]
        simp only [map_smul, LinearMap.smul_apply, map_smulₛₗ, hY, map_neg, hrealform, smul_neg]
  refine ⟨⟨B, hBsymm, hlie, ?_⟩, hBpos⟩
  intro p x y
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ 𝒜) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  apply sesquilinear_invariant_of_connected γ.coordinate hA hconn T.coaction B _ p x y
  intro t x y
  have hd (s : AlgebraicGroupLieAlgebra ℂ 𝒜) (z : T.V) :
      LinearMap.tensorComponent (tangentFunctional 𝒜 s) (T.coaction.coact z) =
        T.action ((P.compactLiePair hA).inclusion s) z :=
    (LinearMap.congr_fun (T.differential s) z).symm
  rw [hd, hd, ← γ.inclusion t]
  have he := hlie (γ.lie ((P.compactLiePair hA).inclusion t)) x y
  rw [γ.involutive, map_neg] at he
  exact eq_neg_iff_add_eq_zero.mp he

end ClassicalFPP.CartanPair

namespace ClassicalFPP.BottomLayerCartan

open ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- A compact root is real on the imaginary compact Cartan. -/
theorem compactRoot_real_on_imaginary (α : D.h.root) :
    C.IsRealWeight α.1.toLinear := by
  intro H Y hY
  have hn : (rootSpace D.h (α.1 : D.h → ℂ)).toSubmodule ≠ ⊥ :=
    fun he ↦ α.1.genWeightSpace_ne_bot' (LieSubmodule.toSubmodule_injective he)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact compactImaginary_adjoint_eigenvalue_real ((H : P.k) : ℂ ⊗[ℝ] g₀) Y
    (H : P.k).property hY (x : ℂ ⊗[ℝ] g₀) (fun h ↦ hx0 (Subtype.ext h))
    (α.1 H) (congrArg P.k.incl (C.compactRootSpace_lie_eq_smul α.1.toLinear hx H))

/-- The half-sum of the positive compact roots is real on the imaginary
compact-real Cartan. -/
theorem isRealWeight_compactRho : C.IsRealWeight D.rho := by
  classical
  intro H Y hY
  change (((1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
    (fun α : D.h.root ↦ 0 < (α.1 D.positiveElement).re), α.1.toLinear) H).im = 0
  rw [LinearMap.smul_apply, smul_eq_mul, Complex.mul_im]
  have hz : ((∑ α ∈ Finset.univ.filter
      (fun α : D.h.root ↦ 0 < (α.1 D.positiveElement).re), α.1.toLinear) H).im = 0 := by
    rw [LinearMap.sum_apply]
    change Complex.imLm (∑ α ∈ Finset.univ.filter
      (fun α : D.h.root ↦ 0 < (α.1 D.positiveElement).re), α.1 H) = 0
    rw [map_sum Complex.imLm]
    exact Finset.sum_eq_zero (fun α _ ↦ C.compactRoot_real_on_imaginary α H Y hY)
  rw [hz]
  norm_num

theorem isRealWeight_of_isLambdaA {μ ν : C.Weight} (h : C.IsLambdaA μ ν) :
    C.IsRealWeight μ := by
  intro H Y hY
  have hr := C.isRealWeight_compactRho H Y hY
  have hμ := h.1.1 H Y hY
  simpa only [LinearMap.add_apply, two_nsmul, Complex.add_im, hr, add_zero] using hμ

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

/-- A compact type of real highest weight has a positive reference form
on the original compact Lie pair, in the universe of the ambient module. -/
theorem compactTypePairLift_exists_positive_reference (δ : CompactType A₀) (μ : C.Weight)
    (hδ : D.IsHighestWeight δ μ) (hμ : C.IsRealWeight μ) :
    (P.compactTypePairLift C.ambientPoints δ).IsUnitarizable
      (P.compactLiePairConjugation C.ambientPoints C.realAdjoint) := by
  let T := P.compactTypePairLift C.ambientPoints δ
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨v, hv, hw, _⟩ := P.compactTypePairLift_highest C.ambientPoints D δ μ hδ
  exact CartanPair.compact_exists_positive_reference_of_real_highestWeight
    (P := P) (hA := C.ambientPoints) (hconn := C.ambientConnected) (T := T)
    C.realAdjoint (P.compactTypePairLift_irreducible C.ambientPoints δ) D μ hμ v hv hw

end ClassicalFPP.BottomLayerCartan
