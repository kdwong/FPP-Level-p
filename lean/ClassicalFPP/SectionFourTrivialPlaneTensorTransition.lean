import ClassicalFPP.SectionFourTrivialPlaneTensorFrobenius
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

open LieModule Representation
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K S T U W D : Type*} [Group K]
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [LieRingModule compactLie U] [LieModule ℂ compactLie U]
    [LieModule.IsIrreducible ℂ compactLie U]
    [AddCommGroup W] [Module ℂ W]
    [AddCommGroup D] [Module ℂ D] [LieRingModule planeLie D] [LieModule ℂ planeLie D]
    (π : Representation ℂ K S) (π' : Representation ℂ K T)
    (τ : Representation ℂ K U) (ω : Representation ℂ K W)
    (α : Representation ℂ K symmetricTracefree)
    (Γ : Mat →ₗ⁅ℂ⁆ Module.End ℂ S) (Γ' : Mat →ₗ⁅ℂ⁆ Module.End ℂ T)
    (ε : S →ₗ[ℂ] D) (ε' : T →ₗ[ℂ] D)
    (A : π.IntertwiningMap π')

/-- The raised plane transition is injective on the entire compact
multiplicity with a second compact type. The linear lift on that
second factor preserves its inducing evaluations. -/
theorem planeWall_raised_tensor_multiplicity_injective
    (hA : ∀ Y z, A (Γ Y z) = Γ' Y (A z))
    (hsep : ∀ z z' : S, (∀ g, ε (π g z) = ε (π g z')) → z = z')
    (hΓ : ∀ g (Y : symmetricTracefree) z, π g (Γ Y.val z) = Γ (α g Y).val (π g z))
    (x t : ℂ)
    (hP : ∀ (Y : planeParabolic) (z : S), ε (Γ Y.val z) =
      normalizedPlaneInducingAction (planeUntwistedAction (D := D)) x t Y (ε z))
    (hP' : ∀ (Y : oppositePlaneParabolic) (z : T), ε' (Γ' Y.val z) =
      normalizedOppositePlaneInducingAction (planeUntwistedAction (D := D)) x t Y (ε' z))
    (hK : ∀ (L : (τ.tprod ω).IntertwiningMap π) (X : compactLie) u w,
      Γ X.val (L (u ⊗ₜ[ℂ] w)) = L (⁅X, u⁆ ⊗ₜ[ℂ] w))
    (hK' : ∀ (L : (τ.tprod ω).IntertwiningMap π') (X : compactLie) u w,
      Γ' X.val (L (u ⊗ₜ[ℂ] w)) = L (⁅X, u⁆ ⊗ₜ[ℂ] w))
    (hNorm : ∀ L : (τ.tprod ω).IntertwiningMap π,
      ε'.comp (A.comp L).toLinearMap = ε.comp L.toLinearMap)
    (RU : U ≃ₗ[ℂ] U) (RD : D ≃ₗ[ℂ] D) (RS : symmetricTracefree ≃ₗ[ℂ] symmetricTracefree)
    (hRU : ∀ u, RU ⁅cartanH, u⁆ = -⁅cartanH, RU u⁆)
    (hRD : ∀ d, RD ⁅planeH, d⁆ = -⁅planeH, RD d⁆)
    (hRU₂ : ∀ u, RU (RU u) = u) (hRD₂ : ∀ d, RD (RD d) = d)
    (hRS : ∀ Y, activeCoordinate (RS Y) = activeCoordinate Y)
    {Kₛ : Type*} [Group Kₛ] (ωₛ : Representation ℂ Kₛ W) (η : Representation ℂ Kₛ D)
    (hηH : ∀ g d, η g ⁅planeH,d⁆ = ⁅planeH,η g d⁆)
    (hηR : ∀ g d, η g (RD d) = RD (η g d))
    (hFrob : ∀ φ : U ⊗[ℂ] W →ₗ[ℂ] D,
      (∀ w, IsPlaneCartanEvaluation ((TensorProduct.curry φ).flip w)) →
      (∀ w, IsPlaneReflectionEvaluation RU RD ((TensorProduct.curry φ).flip w)) →
      (∀ g u w, φ (u ⊗ₜ[ℂ] ωₛ g w) = η g (φ (u ⊗ₜ[ℂ] w))) →
      ∃ L : (τ.tprod ω).IntertwiningMap π, ε.comp L.toLinearMap = φ)
    (k : ℕ) (hk : 2 ≤ k) (hS : PlaneFibreSmallWeights (D := D) k)
    (u : U) (P : compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ)))
    (RV : targetSubmodule (k : ℂ) u ≃ₗ[ℂ] targetSubmodule (k : ℂ) u)
    (hRV : ∀ z, (RV z).val = TensorProduct.map RS.toLinearMap RU.toLinearMap z.val)
    (hRVH : ∀ z, RV ⁅cartanH, z⁆ = -⁅cartanH, RV z⁆)
    (τ₁ : Representation ℂ K (targetSubmodule (k : ℂ) u))
    (hτ₁ : ∀ g z, (τ₁ g z).val = (α.tprod τ) g z.val)
    (hEval : ∀ (f : (τ₁.tprod ω).IntertwiningMap π) w,
      IsPlaneCartanEvaluation ((TensorProduct.curry (ε.comp f.toLinearMap)).flip w) ∧
      IsPlaneReflectionEvaluation RV RD ((TensorProduct.curry (ε.comp f.toLinearMap)).flip w))
    (hEvalₛ : ∀ (f : (τ₁.tprod ω).IntertwiningMap π) g z w,
      ε (f (z ⊗ₜ[ℂ] ωₛ g w)) = η g (ε (f (z ⊗ₜ[ℂ] w))))
    (hnum : x - t - ((k : ℂ) + 1) / 2 ≠ 0) :
    Function.Injective (IntertwiningMap.llcomp (τ₁.tprod ω) π π' A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let V := targetSubmodule (k : ℂ) u
  let ψ := ε.comp f.toLinearMap
  let Ψ : W →ₗ[ℂ] (V →ₗ[ℂ] D) := (TensorProduct.curry ψ).flip
  obtain ⟨φ,hφ,hφR,hmatch,hnonzero⟩ := exists_planeSourceTensorMap_matching_raisedEvaluation RU RD RS
    hRU hRD hRU₂ hRD₂ hRS k hk hS u P RV hRV hRVH ψ (fun w ↦ (hEval f w).1) (fun w ↦ (hEval f w).2)
  have hφₛ (g : Kₛ) := planeSourceTensorMap_equivariant_on_second_factor RU RD hRU k
    (by omega) hS u P φ ψ hφ hφR hmatch (ωₛ g) (η g) (hηH g) (hηR g) (hEvalₛ f g)
  obtain ⟨L,hL⟩ := hFrob φ hφ hφR hφₛ
  let L₀ : W →ₗ[ℂ] (U →ₗ[ℂ] S) := (TensorProduct.curry L.toLinearMap).flip
  let L₁ : W →ₗ[ℂ] (U →ₗ[ℂ] T) := (TensorProduct.curry (A.comp L).toLinearMap).flip
  let p : (symmetricTracefree ⊗[ℂ] U) ⊗[ℂ] W →ₗ[ℂ] S :=
    (planeInducedTensorAction Γ L.toLinearMap).comp (TensorProduct.assoc ℂ symmetricTracefree U W).toLinearMap
  let J : V ⊗[ℂ] W →ₗ[ℂ] S := p.comp (V.incl.toLinearMap.rTensor W)
  have hJ (z : V) (w : W) :
      J (z ⊗ₜ[ℂ] w) = planeInducedTensorAction Γ (L₀ w) z.val := by
    change p (z.val ⊗ₜ[ℂ] w) = _
    induction z.val using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [TensorProduct.add_tmul, map_add, hz, hz']
    | tmul Y a => rfl
  have hKπ (g : K) (z : symmetricTracefree ⊗[ℂ] U) (w : W) :
      π g (p (z ⊗ₜ[ℂ] w)) = p (((α.tprod τ) g z) ⊗ₜ[ℂ] ω g w) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [TensorProduct.add_tmul, map_add, hz, hz']
    | tmul Y a =>
      change π g (Γ Y.val (L (a ⊗ₜ[ℂ] w))) =
        Γ (α g Y).val (L (τ g a ⊗ₜ[ℂ] ω g w))
      rw [hΓ, ← L.isIntertwining]
      rfl
  have hJI (g : K) (z : V ⊗[ℂ] W) : π g (J z) = J ((τ₁.tprod ω) g z) := by
    have h : (π g).comp J = J.comp ((τ₁.tprod ω) g) := by
      apply TensorProduct.ext'
      intro z w
      change π g (p (z.val ⊗ₜ[ℂ] w)) = p ((τ₁ g z).val ⊗ₜ[ℂ] ω g w)
      rw [hτ₁]
      exact hKπ g z.val w
    exact DFunLike.congr_fun h z
  have hAeval (z : V) (w : W) :
      ε' (A (J (z ⊗ₜ[ℂ] w))) = ε' (planeInducedTensorAction Γ' (L₁ w) z.val) := by
    rw [hJ]
    congr 1
    induction z.val using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add,hz,hz']
    | tmul Y a =>
      change A (Γ Y.val (L (a ⊗ₜ[ℂ] w))) = Γ' Y.val (A (L (a ⊗ₜ[ℂ] w)))
      exact hA _ _
  let dPlus := x - t + ((k : ℂ) + 1) / 2
  let dMinus := x - t - ((k : ℂ) + 1) / 2
  have hfibre (w : W) : ε.comp (L₀ w) = (TensorProduct.curry φ).flip w :=
    LinearMap.ext fun z ↦ DFunLike.congr_fun hL (z ⊗ₜ[ℂ] w)
  have hfibre' (w : W) : ε'.comp (L₁ w) = ε.comp (L₀ w) :=
    LinearMap.ext fun z ↦ DFunLike.congr_fun (hNorm L) (z ⊗ₜ[ℂ] w)
  have hcoeff (w : W) :
      (fullPlaneInducingEvaluation (ε.comp (L₀ w)) x t).comp V.incl.toLinearMap = dPlus • Ψ w ∧
      (oppositePlaneInducingEvaluation (ε.comp (L₀ w)) x t).comp V.incl.toLinearMap = dMinus • Ψ w := by
    by_cases hz : Ψ w = 0
    · have hzero : ε.comp (L₀ w) = 0 := by
        rw [hfibre]
        apply planeJointSourceMap_zero_of_highest_zero _ (hφ w) RU RD hRU (hφR w) k hS u P
        let z : V := ⟨targetHighest (k : ℂ) u, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
        have hh := DFunLike.congr_fun (hmatch w) ⁅loweringF,z⁆
        change detectionEvaluation ((TensorProduct.curry φ).flip w)
          ⁅loweringF,targetHighest (k : ℂ) u⁆ = Ψ w ⁅loweringF,z⁆ at hh
        rw [targetHighest_lowering_evaluation, hz, LinearMap.zero_apply] at hh
        exact (smul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega)))
      have hp₀ : fullPlaneInducingEvaluation (0 : U →ₗ[ℂ] D) x t = 0 := by
        apply TensorProduct.ext'
        intro Y z
        rw [fullPlaneInducingEvaluation_tmul]
        simp
      have hm₀ : oppositePlaneInducingEvaluation (0 : U →ₗ[ℂ] D) x t = 0 := by
        apply TensorProduct.ext'
        intro Y z
        rw [oppositePlaneInducingEvaluation_tmul]
        simp
      simp only [hzero,hz,hp₀,hm₀,LinearMap.zero_comp,smul_zero,and_self]
    · have hu₀ : ε (L₀ w u) ≠ 0 := by
        change (ε.comp (L₀ w)) u ≠ 0
        rw [hfibre]
        exact hnonzero w hz
      obtain ⟨hp,hm⟩ := realPlane_inducing_evaluations_of_interior (ε.comp (L₀ w))
        (by rw [hfibre]; exact hφ w) k hk hS.interior u P hu₀ x t
      rw [hfibre] at hp hm
      constructor
      · rw [hfibre, hp, hmatch w]
      · rw [hfibre, hm, hmatch w]
  have hPlus : ε.comp J = dPlus • ψ := by
    apply TensorProduct.ext'
    intro z w
    change ε (J (z ⊗ₜ[ℂ] w)) = dPlus • Ψ w z
    rw [hJ]
    have hp := planeInducedTensorAction_evaluation Γ ε (L₀ w) x t hP
      (fun X u ↦ hK L X u w)
    exact (DFunLike.congr_fun hp z.val).trans (DFunLike.congr_fun (hcoeff w).1 z)
  have hMinus : ε'.comp (A.toLinearMap.comp J) = dMinus • ψ := by
    apply TensorProduct.ext'
    intro z w
    change ε' (A (J (z ⊗ₜ[ℂ] w))) = dMinus • Ψ w z
    rw [hAeval]
    have hm := oppositePlaneInducedTensorAction_evaluation Γ' ε' (L₁ w) x t hP'
      (fun X u ↦ hK' (A.comp L) X u w)
    rw [hfibre' w] at hm
    exact (DFunLike.congr_fun hm z.val).trans (DFunLike.congr_fun (hcoeff w).2 z)
  have hJf (z : V ⊗[ℂ] W) : J z = dPlus • f z := by
    apply hsep
    intro k
    rw [hJI, map_smul, ← f.isIntertwining, map_smul]
    exact DFunLike.congr_fun hPlus ((τ₁.tprod ω) k z)
  have hψ₀ (z : V ⊗[ℂ] W) : ψ z = 0 := by
    have h := DFunLike.congr_fun hMinus z
    change ε' (A (J z)) = dMinus • ψ z at h
    have hAf : A (f z) = 0 := by
      have he := DFunLike.congr_fun hf z
      exact he
    rw [hJf, map_smul, hAf, smul_zero, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hnum
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  change f z = 0
  apply hsep
  intro k
  rw [map_zero, map_zero, ← f.isIntertwining]
  exact hψ₀ ((τ₁.tprod ω) k z)

end ClassicalFPP.SectionFour.RealPlane
