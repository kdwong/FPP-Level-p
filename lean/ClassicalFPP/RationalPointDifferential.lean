import ClassicalFPP.RationalSmoothLocallyFinite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteDifferential

/-! Differentiation of rational compact representations at real points. -/

noncomputable section

open WithConv Representation Langlands.RealCoveringGroups
open scoped TensorProduct Manifold ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.RationalComodule

variable {B E H K : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [Group K] [TopologicalSpace K] [ChartedSpace H K]
  (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
  (hc : ∀ a : B, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun k ↦ (ε k).ofConv a))
  (X : GroupLieAlgebra I K) (d : B →ₗ[ℂ] ℂ)
  (hd : ∀ a : B, mfderiv I 𝓘(ℝ, ℂ) (fun k ↦ (ε k).ofConv a) (1 : K) X = d a)

include hc hd in
private theorem mfderiv_tensorComponent_apply {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (t : Y ⊗[ℂ] B) :
    mfderiv I 𝓘(ℝ, Y) (fun k ↦ LinearMap.tensorComponent (ε k).ofConv.toLinearMap t) (1 : K) X =
      LinearMap.tensorComponent d t := by
  induction t using TensorProduct.induction_on with
  | zero =>
    have hf : (fun k ↦ LinearMap.tensorComponent (ε k).ofConv.toLinearMap (0 : Y ⊗[ℂ] B)) =
        (fun _ : K ↦ (0 : Y)) := funext fun _ ↦ map_zero _
    exact (congrArg (fun f : K → Y ↦ (mfderiv I 𝓘(ℝ, Y) f (1 : K) X : Y)) hf).trans
      (by rw [mfderiv_const, map_zero]; rfl)
  | add x y hx hy =>
    have hm (u : Y ⊗[ℂ] B) :=
      (contMDiff_tensorComponent I ε hc u).mdifferentiableAt (x := (1 : K)) (by simp)
    let f (u : Y ⊗[ℂ] B) (k : K) := LinearMap.tensorComponent (ε k).ofConv.toLinearMap u
    let D (f : K → Y) : Y := mfderiv I 𝓘(ℝ, Y) f (1 : K) X
    have hf : f (x + y) = f x + f y := funext fun _ ↦ map_add _ _ _
    change D (f (x + y)) = _
    calc
      _ = D (f x + f y) := congrArg D hf
      _ = D (f x) + D (f y) := by
        dsimp only [D]
        rw [mfderiv_add (hm x) (hm y)]
        rfl
      _ = _ := by rw [map_add]; exact congrArg₂ (· + ·) hx hy
  | tmul v a =>
    let L : ℂ →L[ℝ] Y := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
    have hL := L.hasFDerivAt.hasMFDerivAt (x := (ε 1).ofConv a)
    have ha := (hc a).mdifferentiableAt (x := (1 : K)) (by simp)
    have hf : (fun k ↦ LinearMap.tensorComponent (ε k).ofConv.toLinearMap (v ⊗ₜ[ℂ] a)) =
        L ∘ (fun k ↦ (ε k).ofConv a) := by
      funext k
      exact LinearMap.tensorComponent_tmul (ε k).ofConv.toLinearMap v a
    rw [hf, mfderiv_comp (1 : K) hL.mdifferentiableAt ha, hL.mfderiv]
    change L (mfderiv I 𝓘(ℝ, ℂ) (fun k ↦ (ε k).ofConv a) (1 : K) X) = _
    rw [hd, LinearMap.tensorComponent_tmul]
    rfl

include hc hd in
/-- The analytic orbit differential is the contraction of the rational coaction
with the differential of the regular coordinate functions. -/
theorem finiteRepresentationDifferential_eq_tensorComponent
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [Module.Finite ℂ V] (c : TauCeti.Comodule ℂ B V)
    (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance ((pointRepresentation c).comp ε))
    (v : V) :
    finiteRepresentationDifferential inferInstance ((pointRepresentation c).comp ε) hμ X v =
      LinearMap.tensorComponent d (c.coact v) := by
  let e := (Module.finBasis ℂ V).equivFun
  let t := TensorProduct.map e.toLinearMap (LinearMap.id : B →ₗ[ℂ] B) (c.coact v)
  apply e.injective
  rw [finiteRepresentationDifferential_apply, finiteOrbitDerivative_map _ _ e hμ]
  have he (L : B →ₗ[ℂ] ℂ) : LinearMap.tensorComponent L t = e (LinearMap.tensorComponent L (c.coact v)) := by
    rw [show t = TensorProduct.map e.toLinearMap (LinearMap.id : B →ₗ[ℂ] B) (c.coact v) from rfl,
      LinearMap.tensorComponent_map, LinearMap.comp_id]
    rfl
  have hfun : (fun k ↦ e (((pointRepresentation c).comp ε) k v)) =
      (fun k ↦ LinearMap.tensorComponent (ε k).ofConv.toLinearMap t) := by
    funext k
    exact (he _).symm
  calc
    _ = mfderiv I 𝓘(ℝ, Fin (Module.finrank ℂ V) → ℂ)
        (fun k ↦ LinearMap.tensorComponent (ε k).ofConv.toLinearMap t) (1 : K) X :=
      congrArg (fun f : K → Fin (Module.finrank ℂ V) → ℂ ↦
        (mfderiv I 𝓘(ℝ, Fin (Module.finrank ℂ V) → ℂ) f (1 : K) X : Fin (Module.finrank ℂ V) → ℂ)) hfun
    _ = _ := (mfderiv_tensorComponent_apply I ε hc X d hd t).trans (he d)

include hc hd in
/-- The analytic differential on the entire smooth locally finite restriction
of a rational representation is the same contraction of its coaction. -/
theorem smoothLocallyFiniteDifferential_eq_tensorComponent
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (c : TauCeti.Comodule ℂ B V)
    (hμ : IsSmoothLocallyFinite (I := I) ((pointRepresentation c).comp ε)) (v : V) :
    smoothLocallyFiniteDifferential hμ X v = LinearMap.tensorComponent d (c.coact v) := by
  let := c
  obtain ⟨S, hS, hv⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := B) v
  let _ : Module.Finite ℂ S := hS
  let _ : Module ℝ S := S.toSubmodule.module'
  let _ : IsScalarTower ℝ ℂ S := S.toSubmodule.isScalarTower
  let cS : TauCeti.Comodule ℂ B S := inferInstance
  let μ : Representation ℂ K S := (pointRepresentation cS).comp ε
  let j : μ.IntertwiningMap ((pointRepresentation c).comp ε) :=
    ⟨(TauCeti.Subcomodule.subtype S).toLinearMap, fun k ↦ LinearMap.ext fun w ↦
      (atPoint_natural (ε k).ofConv (TauCeti.Subcomodule.subtype S).toLinearMap
        (TauCeti.Subcomodule.subtype S).map_coact w).symm⟩
  let hSμ : IsSmoothFiniteRepresentation (I := I) hS μ :=
    isSmoothFiniteRepresentation_of_coordinates I ε hc cS
  let w : S := ⟨v, hv⟩
  have hn := congrArg (LinearMap.tensorComponent d) ((TauCeti.Subcomodule.subtype S).map_coact_apply w)
  change LinearMap.tensorComponent d (TensorProduct.map j.toLinearMap LinearMap.id (cS.coact w)) =
    LinearMap.tensorComponent d (c.coact v) at hn
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id] at hn
  calc
    _ = j (finiteRepresentationDifferential hS μ hSμ X w) :=
      (smoothLocallyFiniteDifferential_natural_of_finite hS hSμ hμ j X w).symm
    _ = _ := (congrArg j
      (finiteRepresentationDifferential_eq_tensorComponent I ε hc X d hd cS hSμ w)).trans hn

end ClassicalFPP.RationalComodule
