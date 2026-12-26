import ClassicalFPP.ProjectedParameterParabolic
import ClassicalFPP.ConnectedTangentPointSeparation
import ClassicalFPP.CartanHermitianForm
import ClassicalFPP.CorestrictionTensor
import ClassicalFPP.PairCoordinateAdjointTransport

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1000000

open LieAlgebra LieModule Module Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

private theorem eigenspaces_span_of_positive_skewAdjoint
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : ∀ v, v ≠ 0 → 0 < (b v v).re)
    (A : End ℂ V) (hA : ∀ v w, b (A v) w + b v (A w) = 0) :
    (⨆ a : ℂ, A.eigenspace a) = ⊤ := by
  apply top_unique
  rw [← A.iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro a v hv
  apply le_iSup (fun a : ℂ ↦ A.eigenspace a) a
  rw [End.mem_eigenspace_iff]
  let T := A - a • (1 : End ℂ V)
  suffices h : T v = 0 by exact sub_eq_zero.mp h
  obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace _ _ _).mp hv
  change (T ^ n) v = 0 at hn
  clear hv
  induction n generalizing v with
  | zero =>
    have h : v = 0 := by simpa only [pow_zero, End.one_apply] using hn
    rw [h, map_zero]
  | succ n ih =>
    have hz : T (T v) = 0 := ih (v := T v) (by simpa only [pow_succ, End.mul_apply] using hn)
    by_contra hnz
    have he : A (T v) = a • T v := sub_eq_zero.mp hz
    have hdiag : b (T v) (T v) ≠ 0 := fun h ↦ (hb _ hnz).ne' (by rw [h, Complex.zero_re])
    have hc : conj a + a = 0 := by
      have h := hA (T v) (T v)
      rw [he, map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
        ← add_mul] at h
      exact (mul_eq_zero.mp h).resolve_right hdiag
    have hv' : A v = T v + a • v := by change _ = (A v - a • v) + a • v; abel
    have h := hA v (T v)
    rw [hv', he, map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply,
      map_smul, smul_eq_mul, smul_eq_mul, add_assoc, ← add_mul, hc, zero_mul, add_zero] at h
    exact hdiag h

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "L" => AlgebraicGroupLieAlgebra ℂ

private theorem compact_real_ad_eigenspaces_span (Y : P.kReal) :
    (⨆ a : ℂ, (ad ℂ 𝔤 ((1 : ℂ) ⊗ₜ[ℝ] (Y : g₀))).eigenspace a) = ⊤ := by
  let y : 𝔤 := (1 : ℂ) ⊗ₜ[ℝ] (Y : g₀)
  apply eigenspaces_span_of_positive_skewAdjoint P.cartanHermitianForm P.cartanHermitianForm_positive
  have hr : complexificationConjugation g₀ y = y := by
    simp only [y, complexificationConjugation_tmul, map_one]
  have hθ : complexificationLieEquiv P.theta y = y := by
    change complexificationLieEquiv P.theta ((1 : ℂ) ⊗ₜ[ℝ] (Y : g₀)) =
      (1 : ℂ) ⊗ₜ[ℝ] (Y : g₀)
    rw [complexificationLieEquiv_tmul]
    rw [show P.theta (Y : g₀) = Y from (mem_fixedLieSubalgebra P.theta _).mp Y.property]
  intro v w
  change P.cartanHermitianForm ⁅y, v⁆ w + P.cartanHermitianForm v ⁅y, w⁆ = 0
  rw [P.cartanHermitianForm_eq, P.cartanHermitianForm_eq,
    (complexificationConjugation g₀).map_lie, hr,
    (complexificationLieEquiv P.theta).map_lie, hθ]
  change -LieModule.traceForm ℂ 𝔤 𝔤 ⁅y, complexificationConjugation g₀ v⁆
    (complexificationLieEquiv P.theta w) -
      LieModule.traceForm ℂ 𝔤 𝔤 (complexificationConjugation g₀ v)
        ⁅y, complexificationLieEquiv P.theta w⁆ = 0
  rw [LieModule.traceForm_apply_lie_apply', neg_neg, sub_self]

/-- The original stabilizer of an imaginary compact element is separated
by complex points as soon as its coordinate scheme is connected. -/
theorem compactGradingStabilizer_pointsSeparate_of_connected (Y : P.kReal)
    (hconn : ∀ e : compactGradingStabilizer P (Complex.I ⊗ₜ[ℝ] (Y : g₀)),
      e * e = e → e = 0 ∨ e = 1) :
    AlgebraicPointsSeparate (compactGradingStabilizer P (Complex.I ⊗ₜ[ℝ] (Y : g₀))) := by
  let H : 𝔤 := Complex.I ⊗ₜ[ℝ] (Y : g₀)
  let B := compactGradingStabilizer P H
  letI : Module ℂ (L B) := inferInstance
  let r := rationalStabilizerRestriction P.adjoint H
  have hr := rationalStabilizerRestriction_surjective P.adjoint H
  let j := P.inclusion.comp (coordinateTangentMap r)
  have hj : Function.Injective j :=
    P.injective_inclusion.comp (SectionFour.coordinateTangentMap_injective_of_surjective r hr)
  letI : FiniteDimensional ℂ (L B) := Module.Finite.of_injective j.toLinearMap hj
  letI := P.adjoint
  letI : TauCeti.Comodule ℂ B 𝔤 := corestrictRationalComodule r.toCoalgHom P.adjoint
  have hact (d : L B) : lieAction 𝔤 d = ad ℂ 𝔤 (j d) := by
    apply LinearMap.ext
    intro x
    change coactComponent (tangentFunctional B d) x = _
    rw [corestrict_coactComponent r.toCoalgHom P.adjoint, ← coordinateTangentMap_functional r d,
      P.adjoint_differential]
    rfl
  have hi : Function.Injective (lieAction (B := B) 𝔤) := by
    intro d e he
    apply hj
    have hz : j d - j e ∈ center ℂ 𝔤 := by
      apply (mem_maxTrivSubmodule ℂ 𝔤 𝔤 _).2
      intro x
      have hx := LinearMap.congr_fun ((hact d).symm.trans (he.trans (hact e))) x
      change ⁅j d, x⁆ = ⁅j e, x⁆ at hx
      rw [lie_sub, ← lie_skew x (j d), ← lie_skew x (j e), hx, sub_self]
    rw [LieAlgebra.center_eq_bot (R := ℂ) («L» := 𝔤), LieSubmodule.mem_bot] at hz
    exact sub_eq_zero.mp hz
  have jfix (d : L B) : ⁅j d, H⁆ = 0 := by
    have h := rationalStabilizerRestriction_fixes P.adjoint H
    have e := LinearMap.congr_fun (hact d) H
    change LinearMap.tensorComponent (tangentFunctional B d)
      (TensorProduct.map LinearMap.id r.toAlgHom.toLinearMap (P.adjoint.coact H)) = _ at e
    rw [h, LinearMap.tensorComponent_tmul, show tangentFunctional B d 1 = 0 by
      change Coalgebra.counit (R := ℂ) (d.val 1) = 0
      rw [d.val.map_one_eq_zero, map_zero], zero_smul] at e
    exact e.symm
  have lift (X : P.kReal) (hX : ⁅(X : g₀), (Y : g₀)⁆ = 0) :
      ∃ d : L B, j d = (1 : ℂ) ⊗ₜ[ℝ] (X : g₀) := by
    let x : P.k := ⟨(1 : ℂ) ⊗ₜ[ℝ] (X : g₀),
      (mem_complexifiedLieSubalgebra_iff _ _).mpr (by simp [complexificationPart_tmul, X.property])⟩
    let E := P.compactTangentEquiv x
    obtain ⟨d, hd⟩ := exists_rationalStabilizer_tangent_lift r hr P.adjoint.coact H
      (rationalStabilizerRestriction_kernel P.adjoint H) E (by
        change coactComponent (tangentFunctional A E) H = 0
        rw [P.adjoint_differential, P.compactTangentEquiv_inclusion]
        change ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : g₀), Complex.I ⊗ₜ[ℝ] (Y : g₀)⁆ = 0
        simp [hX])
    exact ⟨d, by change P.inclusion (coordinateTangentMap r d) = _; rw [hd, P.compactTangentEquiv_inclusion]⟩
  apply algebraicPointsSeparate_of_connected_of_semisimpleTangents hconn
  apply top_unique
  intro d _
  let x := j d
  have hx : x ∈ P.k := by
    rw [← show P.inclusion.range = P.k from P.range_eq_fixed]
    exact ⟨coordinateTangentMap r d, rfl⟩
  let xr := complexificationPart Complex.reLm x
  let xi := complexificationPart Complex.imLm x
  have hk := (mem_complexifiedLieSubalgebra_iff _ _).mp hx
  have hc : ⁅x, (1 : ℂ) ⊗ₜ[ℝ] (Y : g₀)⁆ = 0 := by
    have e := jfix d
    change ⁅x, H⁆ = 0 at e
    rw [show H = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (Y : g₀)) from by
      simp only [H, TensorProduct.smul_tmul', smul_eq_mul, mul_one]] at e
    let op : End ℂ 𝔤 := ad ℂ 𝔤 x
    change op (Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (Y : g₀))) = 0 at e
    have he : Complex.I • op ((1 : ℂ) ⊗ₜ[ℝ] (Y : g₀)) = 0 :=
      (op.map_smul Complex.I _).symm.trans e
    exact (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  have hc' (f : ℂ →ₗ[ℝ] ℝ) : ⁅complexificationPart f x, (Y : g₀)⁆ = 0 := by
    rw [← complexificationPart_lie_one_tmul, hc, map_zero]
  obtain ⟨dr, hdr⟩ := lift ⟨xr, hk.1⟩ (hc' Complex.reLm)
  obtain ⟨di, hdi⟩ := lift ⟨xi, hk.2⟩ (hc' Complex.imLm)
  have hsem (e : L B) (Z : P.kReal) (hz : j e = (1 : ℂ) ⊗ₜ[ℝ] (Z : g₀)) :
      (⨆ a : ℂ, Module.End.eigenspace e.val.toLinearMap a) = ⊤ := by
    apply regular_eigenspaces_span_of_detecting_representation e hi
    rw [hact, hz]
    exact compact_real_ad_eigenspaces_span P Z
  have horig : d = dr + (Complex.I • di : AlgebraicGroupLieAlgebra ℂ B) := by
    apply hj
    rw [map_add, map_smul, hdr, hdi]
    change x = (1 : ℂ) ⊗ₜ[ℝ] xr + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] xi)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact complexification_eq_parts x
  rw [horig]
  exact Submodule.add_mem _ (Submodule.subset_span (hsem dr ⟨xr, hk.1⟩ hdr))
    (Submodule.smul_mem _ _ (Submodule.subset_span (hsem di ⟨xi, hk.2⟩ hdi)))

namespace BottomLayerCartan

variable {P} {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

/-- Connectedness suffices for the actual compact stabilizer of any
projected parameter, without a finite-type restriction. -/
theorem projectedParameterCompactStabilizer_pointsSeparate_of_connected (a : C.Weight)
    (hconn : ∀ e : C.projectedParameterCompactStabilizer a, e * e = e → e = 0 ∨ e = 1) :
    AlgebraicPointsSeparate (C.projectedParameterCompactStabilizer a) := by
  obtain ⟨Y, hY⟩ := (C.exists_projectedParameter_grading a).choose_spec.1
  have hH : ((C.includeCompact (C.projectedParameterCompactGrading a) : Q.C.h) : 𝔤) =
      Complex.I ⊗ₜ[ℝ] (Y : g₀) := (C.include_eq _).trans hY
  change AlgebraicPointsSeparate (compactGradingStabilizer P _)
  change ∀ e : compactGradingStabilizer P _, e * e = e → e = 0 ∨ e = 1 at hconn
  rw [hH] at hconn ⊢
  exact compactGradingStabilizer_pointsSeparate_of_connected P Y hconn

end BottomLayerCartan

end ClassicalFPP
