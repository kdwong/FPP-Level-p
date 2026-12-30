import ClassicalFPP.ParabolicCompactSmoothness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import ClassicalFPP.RetainedDifferentiatedNormalizedStages

/-! Differentiation of smooth induced sections with normed coefficients. -/

noncomputable section

open Function Representation Langlands.RealCoveringGroups
open scoped Manifold ContDiff TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {P K G E H V : Type*} [Group P] [Group K] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  (p : P →* G) (k : K →* G) (σ : Representation ℂ P V)

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem rightDerivative_continuousLinearMap (L : V →L[ℝ] V)
    {f : G → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (X : GroupLieAlgebra I G) (g : G) :
    rightTranslationDerivative I X (L ∘ f) g = L (rightTranslationDerivative I X f g) := by
  have hs : ContMDiff I 𝓘(ℝ, V) ∞ (fun t ↦ f (g * t)) := hf.comp contMDiff_mul_left
  have hd := mfderiv_comp_apply (1 : G) L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (hs.mdifferentiableAt (by simp)) X
  rw [L.hasFDerivAt.hasMFDerivAt.mfderiv] at hd
  exact hd

local notation "F" => smoothCompactFiniteSections (IG := I) p k σ

/-- Continuous inducing operators commute with differentiation of the
right translates of a smooth equivariant section. -/
theorem rightDerivative_mem_coindV_of_continuous
    (hσ : ∀ a, Continuous (σ a : V → V))
    (f : coindV p σ) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f.val) (X : GroupLieAlgebra I G) :
    rightTranslationDerivative I X f.val ∈ coindV p σ := by
  rw [mem_coindV]
  intro a g
  let L : V →L[ℝ] V := ⟨(σ a).restrictScalars ℝ, hσ a⟩
  have he : (fun t ↦ f.val ((p a * g) * t)) = L ∘ fun t ↦ f.val (g * t) :=
    funext fun t ↦ (congrArg f.val (mul_assoc (p a) g t)).trans (f.property a (g * t))
  calc
    _ = rightTranslationDerivative I X (L ∘ f.val) g :=
      congrArg (fun q ↦ mvfderiv I q (1 : G) X) he
    _ = _ := rightDerivative_continuousLinearMap L hf X g

private def rightDerivativeOnSmooth
    (hσ : ∀ a, Continuous (σ a : V → V))
    (S : Submodule ℂ (coindV p σ)) (hs : ∀ f : S, ContMDiff I 𝓘(ℝ, V) ∞ f.val.val) :
    GroupLieAlgebra I G →ₗ[ℝ] S →ₗ[ℂ] coindV p σ where
  toFun X :=
    { toFun f := ⟨rightTranslationDerivative I X f.val.val,
        rightDerivative_mem_coindV_of_continuous p σ hσ f.val (hs f) X⟩
      map_add' f g := by
        apply Subtype.ext
        funext z
        change mvfderiv I ((fun t ↦ f.val.val (z * t)) + fun t ↦ g.val.val (z * t))
          (1 : G) X = _
        have hf : ContMDiff I 𝓘(ℝ, V) ∞ (fun t ↦ f.val.val (z * t)) :=
          (hs f).comp contMDiff_mul_left
        have hg : ContMDiff I 𝓘(ℝ, V) ∞ (fun t ↦ g.val.val (z * t)) :=
          (hs g).comp contMDiff_mul_left
        rw [mvfderiv_add (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
        rfl
      map_smul' c f := by
        apply Subtype.ext
        funext g
        exact rightDerivative_continuousLinearMap
          (ContinuousLinearMap.lsmul ℝ ℂ c : V →L[ℝ] V) (hs f) X g }
  map_add' X Y := LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦
    map_add (mvfderiv I (fun t ↦ f.val.val (g * t)) (1 : G)) X Y)
  map_smul' c X := LinearMap.ext fun f ↦ Subtype.ext (funext fun g ↦
    map_smul (mvfderiv I (fun t ↦ f.val.val (g * t)) (1 : G)) c X)

variable [FiniteDimensional ℝ E]

/-- Every derivative of a smooth compact-finite section is again smooth
and compact-finite. The inducing coefficient need only be a normed
complex representation with continuous operators. -/
theorem rightDerivative_mem_smoothCompactFiniteSections
    (hσ : ∀ a, Continuous (σ a : V → V)) (X : GroupLieAlgebra I G) (f : (F).toSubmodule) :
    (⟨rightTranslationDerivative I X f.val.val,
        rightDerivative_mem_coindV_of_continuous p σ hσ f.val f.property.1 X⟩ : coindV p σ) ∈ F := by
  refine ⟨contMDiff_rightTranslationDerivative f.property.1 X, ?_⟩
  obtain ⟨S, hfS, hS⟩ := f.property.2
  let W := (S ⊓ F).toSubmodule
  have hWS : W ≤ S.toSubmodule := inf_le_left
  let : FiniteDimensional ℂ S.toSubmodule := hS
  let inclusion : W →ₗ[ℂ] S.toSubmodule := Submodule.inclusion hWS
  let : Module.Finite ℂ W := FiniteDimensional.of_injective
    (K := ℂ) (V := W) (V₂ := S.toSubmodule) inclusion (Submodule.inclusion_injective hWS)
  let : Module.Finite ℝ (GroupLieAlgebra I G) := (inferInstance : Module.Finite ℝ E)
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  let D := rightDerivativeOnSmooth p σ hσ W (fun w ↦ w.property.2.1)
  let U : Submodule ℂ (coindV p σ) := ⨆ j, (D (b j)).range
  have hU (Y : GroupLieAlgebra I G) (w : W) : D Y w ∈ U := by
    have hrep := congrArg (fun Z ↦ D Z w) (b.sum_repr Y)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at hrep
    rw [← hrep]
    exact Submodule.sum_mem _ fun j _ ↦
      U.smul_of_tower_mem (b.repr Y j) (le_iSup (fun l ↦ (D (b l)).range) j ⟨w, rfl⟩)
  let ρ := (coind p σ).comp k
  have hstable (a : K) : U ≤ U.comap (ρ a) := by
    apply iSup_le
    intro j
    rintro _ ⟨w, rfl⟩
    let v : W := ⟨ρ a w.val, (S ⊓ F).apply_mem_toSubmodule a w.property⟩
    have hc : ρ a (D (b j) w) = D (LieGroups.lieAdjoint (I := I) (k a) (b j)) v :=
      Subtype.ext (funext fun g ↦
        rightTranslationDerivative_covariant w.property.2.1 (k a) (b j) g)
    change ρ a (D (b j) w) ∈ U
    exact hc.symm ▸ hU _ v
  let T : Subrepresentation ρ := {
    toSubmodule := U
    apply_mem_toSubmodule a _ h := hstable a h }
  refine ⟨T, hU X ⟨f.val, hfS, f.property⟩, ?_⟩
  change Module.Finite ℂ U
  let _ (j : Fin (Module.finrank ℝ (GroupLieAlgebra I G))) := Module.Finite.range (D (b j))
  dsimp only [U]
  infer_instance

private local instance sectionsAddCommGroup : AddCommGroup (F).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := coindV p σ) _

private def rightDerivativeOnCompactFinite (hσ : ∀ a, Continuous (σ a : V → V)) :
    GroupLieAlgebra I G →ₗ[ℝ] Module.End ℂ (F).toSubmodule := by
  let D := rightDerivativeOnSmooth p σ hσ (F).toSubmodule (fun f ↦ f.property.1)
  exact {
    toFun X := (D X).codRestrict (F).toSubmodule
      (rightDerivative_mem_smoothCompactFiniteSections p k σ hσ X)
    map_add' X Y := LinearMap.ext fun f ↦
      Subtype.ext (DFunLike.congr_fun (D.map_add X Y) f)
    map_smul' c X := LinearMap.ext fun f ↦
      Subtype.ext (DFunLike.congr_fun (D.map_smul c X) f) }

variable [CompleteSpace E]

private local instance sectionsLieGroup : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

/-- The complexified Lie algebra acts on the smooth compact-finite
sections by differentiation of right translation. -/
def smoothCompactFiniteSectionsLieAction (hσ : ∀ a, Continuous (σ a : V → V)) :
    (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆ Module.End ℂ (F).toSubmodule := by
  let D := rightDerivativeOnCompactFinite (I := I) p k σ hσ
  have hD (X Y : GroupLieAlgebra I G) : D ⁅X, Y⁆ = ⁅D X, D Y⁆ := by
    apply LinearMap.ext
    intro f
    exact Subtype.ext (Subtype.ext (funext fun g ↦
      rightTranslationDerivative_lie f.property.1 X Y g))
  let L := D.liftBaseChange ℂ
  refine { L with map_lie' := ?_ }
  intro X Y
  change L ⁅X, Y⁆ = ⁅L X, L Y⁆
  have hzero (U : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
      ⁅U, (0 : ℂ ⊗[ℝ] GroupLieAlgebra I G)⁆ = 0 := lie_zero U
  have hadd (U V₁ V₂ : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
      ⁅U, V₁ + V₂⁆ = ⁅U, V₁⁆ + ⁅U, V₂⁆ := lie_add U V₁ V₂
  induction X using TensorProduct.induction_on with
  | zero => simp only [zero_lie, map_zero]
  | add X X' hX hX' => simp only [add_lie, map_add, hX, hX']
  | tmul c X =>
    induction Y using TensorProduct.induction_on with
    | zero => simp only [hzero, map_zero, lie_zero]
    | add Y Y' hY hY' => simp only [hadd, lie_add, map_add, hY, hY']
    | tmul d Y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, L, LinearMap.liftBaseChange_tmul,
        smul_lie, lie_smul, smul_smul, hD, mul_comm c d]

/-- At a pure tensor the complexified action has the literal
pointwise derivative formula. -/
theorem smoothCompactFiniteSectionsLieAction_tmul_apply
    (hσ : ∀ a, Continuous (σ a : V → V)) (c : ℂ) (X : GroupLieAlgebra I G)
    (f : (F).toSubmodule) (g : G) :
    (smoothCompactFiniteSectionsLieAction p k σ hσ (c ⊗ₜ[ℝ] X) f).val.val g =
      c • rightTranslationDerivative I X f.val.val g := by
  change ((rightDerivativeOnCompactFinite p k σ hσ).liftBaseChange ℂ (c ⊗ₜ[ℝ] X) f).val.val g = _
  rw [LinearMap.liftBaseChange_tmul]
  rfl

/-- The compact action transports the differentiated action by the
complexification of the real adjoint action. -/
theorem smoothCompactFiniteSectionsLieAction_covariant
    (hσ : ∀ a, Continuous (σ a : V → V)) (a : K)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (f : (F).toSubmodule) :
    let D := smoothCompactFiniteSectionsLieAction (I := I) p k σ hσ
    (F).toRepresentation a (D X f) =
      D (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
        (LieGroups.lieAdjoint (I := I) (k a)).toLinearMap X) ((F).toRepresentation a f) := by
  dsimp only
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul c X =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change (smoothCompactFiniteSectionsLieAction p k σ hσ (c ⊗ₜ[ℝ] X) f).val.val (g * k a) = _
    rw [smoothCompactFiniteSectionsLieAction_tmul_apply, smoothCompactFiniteSectionsLieAction_tmul_apply]
    exact congrArg (c • ·) (rightTranslationDerivative_covariant f.property.1 (k a) X g)

/-- Along the compact inclusion, the differentiated induced action is the
orbit differential on every smooth finite-dimensional compact type. -/
theorem smoothCompactFiniteSectionsLieAction_compact
    {EK HK U : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
    (hk : ContMDiff IK I ∞ k) (hσ : ∀ a, Continuous (σ a : V → V))
    (τ : Representation ℂ K U) (hU : Module.Finite ℂ U)
    (hτ : IsSmoothFiniteRepresentation (I := IK) hU τ)
    (j : τ.IntertwiningMap (F).toRepresentation) (v : U) (Y : GroupLieAlgebra IK K) :
    j (finiteOrbitDerivative (I := IK) hU τ v Y) =
      smoothCompactFiniteSectionsLieAction p k σ hσ
        (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := I) k Y) (j v) := by
  let := hU
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [smoothCompactFiniteSectionsLieAction_tmul_apply, one_smul]
  let N := Fin (Module.finrank ℂ U) → ℂ
  let e : U ≃ₗ[ℂ] N := (Module.finBasis ℂ U).equivFun
  let L₀ : U →ₗ[ℂ] V :=
    (LinearMap.proj g).comp ((coindV p σ).subtype.comp ((F).toSubmodule.subtype.comp j.toLinearMap))
  let L : N →L[ℝ] V := ((L₀.comp e.symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap
  let u : K → N := fun a ↦ e (τ a v)
  let q : G → V := fun a ↦ (j v).val.val (g * a)
  have hu : ContMDiff IK 𝓘(ℝ, N) ∞ u := ((isSmoothFiniteRepresentation_iff_contMDiff hU τ e).mp hτ) v
  have hq : ContMDiff I 𝓘(ℝ, V) ∞ q := (j v).property.1.comp contMDiff_mul_left
  have he : (L : N → V) ∘ u = q ∘ (k : K → G) := by
    funext a
    change L₀ (e.symm (e (τ a v))) = _
    rw [e.symm_apply_apply]
    exact congrArg (fun w : (F).toSubmodule ↦ w.val.val g) (j.isIntertwining τ (F).toRepresentation a v)
  have hL := mfderiv_comp_apply (I := IK) (I' := 𝓘(ℝ, N)) (I'' := 𝓘(ℝ, V))
    (g := (L : N → V)) (f := u) (1 : K) (L.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (hu.mdifferentiableAt (by simp)) Y
  have hqk := mfderiv_comp_apply_of_eq (I := IK) (I' := I) (I'' := 𝓘(ℝ, V)) (1 : K)
    (hq.mdifferentiableAt (x := 1) (by simp)) (hk.mdifferentiableAt (x := 1) (by simp)) k.map_one Y
  change L₀ (finiteOrbitDerivative (I := IK) hU τ v Y) =
    mvfderiv I q 1 (LieGroups.homLieDifferential (I := IK) (J := I) k Y)
  calc
    _ = L (e (finiteOrbitDerivative (I := IK) hU τ v Y)) :=
      (congrArg L₀ (e.symm_apply_apply _)).symm
    _ = L (mfderiv IK 𝓘(ℝ, N) u 1 Y) :=
      congrArg L (finiteOrbitDerivative_map (I := IK) hU τ e hτ v Y)
    _ = (show V from mfderiv 𝓘(ℝ, N) 𝓘(ℝ, V) L (u 1) (mfderiv IK 𝓘(ℝ, N) u 1 Y)) :=
      congrArg (fun T : N →L[ℝ] V ↦ T (mfderiv IK 𝓘(ℝ, N) u 1 Y)) L.mfderiv_eq.symm
    _ = (show V from mfderiv IK 𝓘(ℝ, V) (L ∘ u) 1 Y) := hL.symm
    _ = (show V from mfderiv IK 𝓘(ℝ, V) (q ∘ k) 1 Y) :=
      congrArg (fun a : K → V ↦ mfderiv IK 𝓘(ℝ, V) a 1 Y) he
    _ = (show V from mvfderiv I q (1 : G) (LieGroups.homLieDifferential (I := IK) (J := I) k Y)) :=
      hqk

/-- A compact intertwiner from a smooth locally finite source
intertwines the infinitesimal compact action on the induced sections. -/
theorem smoothCompactFiniteSectionsLieAction_compact_of_locallyFinite
    {EK HK U : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
    (hk : ContMDiff IK I ∞ k) (hσ : ∀ a, Continuous (σ a : V → V))
    (τ : Representation ℂ K U) (hτ : IsSmoothLocallyFinite (I := IK) τ)
    (j : τ.IntertwiningMap (F).toRepresentation) (v : U) (Y : GroupLieAlgebra IK K) :
    j (smoothLocallyFiniteDifferential hτ Y v) =
      smoothCompactFiniteSectionsLieAction p k σ hσ
        (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IK) (J := I) k Y) (j v) := by
  obtain ⟨S, hv, hS, hs₀⟩ := hτ v
  have hs : IsSmoothFiniteRepresentation (I := IK) hS S.toRepresentation :=
    smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs₀
  let w : S.toSubmodule := ⟨v, hv⟩
  let a : S.toRepresentation.IntertwiningMap τ :=
    ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
  let b := j.comp a
  have h := smoothLocallyFiniteDifferential_apply_of_mem hτ S hS hs Y w
  change j (smoothLocallyFiniteDifferential hτ Y (w : U)) = _
  rw [h]
  exact smoothCompactFiniteSectionsLieAction_compact p k σ hk hσ
    S.toRepresentation hS hs b w Y

/-- Suppose the parabolic and compact products cover the ambient group.
For a compact intertwiner into the smooth induced sections, equality of
the ambient differential after evaluation at the identity suffices for
Lie equivariance if the source action has the adjoint covariance. -/
theorem smoothCompactFiniteSectionsLieAction_intertwines_of_eval
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (hσ : ∀ a, Continuous (σ a : V → V))
    (hPK : ∀ g : G, ∃ a : P, ∃ u : K, p a * k u = g)
    (τ : Representation ℂ K U)
    (A : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ[ℂ] Module.End ℂ U)
    (j : τ.IntertwiningMap (F).toRepresentation)
    (hc : ∀ u X v, τ u (A X v) =
      A (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
        (LieGroups.lieAdjoint (I := I) (k u)).toLinearMap X) (τ u v))
    (he : ∀ X v, (j (A X v)).val.val 1 =
      (smoothCompactFiniteSectionsLieAction p k σ hσ X (j v)).val.val 1) :
    ∀ X v, j (A X v) = smoothCompactFiniteSectionsLieAction p k σ hσ X (j v) := by
  let D := smoothCompactFiniteSectionsLieAction (I := I) p k σ hσ
  have hj (u : K) (v : U) : j (τ u v) = (F).toRepresentation u (j v) :=
    DFunLike.congr_fun (j.isIntertwining' u) v
  have hval (u : K) (f : (F).toSubmodule) : ((F).toRepresentation u f).val.val 1 = f.val.val (k u) := by
    change f.val.val (1 * k u) = _
    rw [one_mul]
  intro X v
  have hK (u : K) : (j (A X v)).val.val (k u) = (D X (j v)).val.val (k u) := by
    let Y := TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
      (LieGroups.lieAdjoint (I := I) (k u)).toLinearMap X
    calc
      _ = ((F).toRepresentation u (j (A X v))).val.val 1 := (hval u _).symm
      _ = (j (A Y (τ u v))).val.val 1 := by rw [← hj, hc]
      _ = (D Y (j (τ u v))).val.val 1 := he Y (τ u v)
      _ = ((F).toRepresentation u (D X (j v))).val.val 1 := by
        rw [hj, ← smoothCompactFiniteSectionsLieAction_covariant p k σ hσ]
      _ = _ := hval u _
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨a, u, rfl⟩ := hPK g
  rw [(j (A X v)).val.property a (k u), (D X (j v)).val.property a (k u), hK u]

/-- The evaluation at the identity of a differentiated induced section
along the parabolic equals the derivative of the orbit of its inducing
value along the parabolic exponential. -/
theorem smoothCompactFiniteSectionsLieAction_parabolic_eval
    {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [TopologicalSpace P] [ChartedSpace HP P] [LieGroup IP ∞ P]
    [BoundarylessManifold IP P] [T2Space P]
    (hp : ContMDiff IP I ∞ p) (hσ : ∀ a, Continuous (σ a : V → V))
    (f : (F).toSubmodule) (Y : GroupLieAlgebra IP P) {d : V}
    (hd : HasDerivAt (fun t : ℝ ↦ σ (lieGroupExp (I := IP) (t • Y)) (f.val.val 1)) d 0) :
    ((smoothCompactFiniteSectionsLieAction p k σ hσ)
      (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := I) p Y) f).val.val 1 = d := by
  rw [smoothCompactFiniteSectionsLieAction_tmul_apply, one_smul]
  simp only [rightTranslationDerivative, one_mul]
  let γ (t : ℝ) := lieGroupExp (I := IP) (t • Y)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) IP ∞ γ := contMDiff_lieGroupExp_smul Y
  have h₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
  have hpγ := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := IP) (I'' := I)
    (f := γ) (g := p) 0 (hp.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    h₀ (1 : ℝ)
  have hγd : mfderiv 𝓘(ℝ, ℝ) IP γ 0 1 = Y := mfderiv_lieGroupExp_smul_zero Y
  let dp := LieGroups.homLieDifferential (I := IP) (J := I) p
  have hpγ' : mfderiv 𝓘(ℝ, ℝ) I (p ∘ γ) 0 1 = dp Y :=
    hpγ.trans (congrArg (fun v ↦ mfderiv IP I p (1 : P) v) hγd)
  have hf := f.property.1
  have hc := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, V))
    (f := p ∘ γ) (g := f.val.val) 0 (hf.mdifferentiableAt (by simp))
    ((hp.comp hγ).mdifferentiableAt (by simp)) ((congrArg p h₀).trans p.map_one) (1 : ℝ)
  rw [mfderiv_eq_fderiv] at hc
  have hc' : deriv (fun t ↦ f.val.val (p (γ t))) 0 =
      mfderiv I 𝓘(ℝ, V) f.val.val 1 (dp Y) :=
    hc.trans (congrArg (fun v ↦ mfderiv I 𝓘(ℝ, V) f.val.val (1 : G) v) hpγ')
  have he (t : ℝ) : f.val.val (p (γ t)) = σ (γ t) (f.val.val 1) :=
    ((congrArg f.val.val (mul_one (p (γ t)))).symm.trans (f.val.property (γ t) 1))
  have hder : deriv (fun t ↦ f.val.val (p (γ t))) 0 = d :=
    (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall he)).deriv
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact hc'.symm.trans hder

/-- For a coefficient inflated from a Levi representation and twisted by a
smooth scalar character, the inducing differential is the sum of the
Levi differential and the differential of the character. -/
theorem smoothCompactFiniteSectionsLieAction_normalized_eval
    {EP EL HP HL L : Type*} [Group L]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP] [TopologicalSpace HP]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
    {IP : ModelWithCorners ℝ EP HP} {IL : ModelWithCorners ℝ EL HL}
    [TopologicalSpace P] [ChartedSpace HP P] [LieGroup IP ∞ P]
    [TopologicalSpace L] [ChartedSpace HL L] [LieGroup IL ∞ L]
    (hp : ContMDiff IP I ∞ p) (r : P →* L) (hr : ContMDiff IP IL ∞ r)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ) (δ : Representation ℂ L V)
    (hnorm : ∀ a v, σ a v = (χ a : ℂ) • δ (r a) v)
    (hσ : ∀ a, Continuous (σ a : V → V)) (f : (F).toSubmodule)
    (hδ : ContMDiff IL 𝓘(ℝ, V) ∞ (fun l ↦ δ l (f.val.val 1)))
    (Y : GroupLieAlgebra IP P) :
    ((smoothCompactFiniteSectionsLieAction p k σ hσ)
      (1 ⊗ₜ[ℝ] LieGroups.homLieDifferential (I := IP) (J := I) p Y) f).val.val 1 =
      rightTranslationDerivative IL (LieGroups.homLieDifferential (I := IP) (J := IL) r Y)
        (fun l ↦ δ l (f.val.val 1)) 1 + scalarCharacterLieDifferential χ hχ Y • f.val.val 1 := by
  rw [smoothCompactFiniteSectionsLieAction_tmul_apply, one_smul]
  have he (a : P) : f.val.val (p a) = (χ a : ℂ) • δ (r a) (f.val.val 1) :=
    ((congrArg f.val.val (mul_one (p a))).symm.trans (f.val.property a 1)).trans (hnorm a _)
  have h := rightTranslationDerivative_normalized_stages_eval p hp r hr χ hχ
    f.val.val (fun l ↦ δ l (f.val.val 1)) f.property.1 hδ he Y
  simpa only [map_one, Module.End.one_apply] using h

end ClassicalFPP
