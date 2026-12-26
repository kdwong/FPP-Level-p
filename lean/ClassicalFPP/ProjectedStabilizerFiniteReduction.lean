import ClassicalFPP.ProjectedParameterParabolic
import ClassicalFPP.FiniteCoefficientAdjoint
import ClassicalFPP.SemisimpleTangentCharacters
import ClassicalFPP.RationalComoduleProduct
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

/-- The finite-type connectedness assertion for the centralizer of
a semisimple tangent. The equations of the centralizer are specified
by their complex solutions in a tangent-faithful rational representation. -/
def FiniteSemisimpleCentralizerConnected : Prop :=
  ∀ (B W : Type u) [CommRing B] [HopfAlgebra ℂ B] [Algebra.FiniteType ℂ B]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    (∀ a : B, a * a = a → a = 0 ∨ a = 1) →
    ∀ (d : TauCeti.Comodule ℂ B W) (t : AlgebraicGroupLieAlgebra ℂ B)
      (J : TauCeti.HopfIdeal ℂ B),
      letI := d
      Function.Injective (lieAction (B := B) W) →
      (⨆ a : ℂ, (lieAction W t).eigenspace a) = ⊤ →
      (∀ p : B →ₐ[ℂ] ℂ, J.toIdeal ≤ RingHom.ker p.toRingHom ↔
        Commute (atPoint p d) (lieAction W t)) →
      ∀ x : B ⧸ J.toIdeal, x * x = x → x = 0 ∨ x = 1

namespace BottomLayerCartan

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The general stabilizer of a projected parameter is connected
provided the finite-type centralizer theorem holds. -/
theorem projectedParameterCompactStabilizer_connected_of_finiteCentralizers
    (hfinite : FiniteSemisimpleCentralizerConnected.{0}) (a : C.Weight) :
    ∀ x : C.projectedParameterCompactStabilizer a, x * x = x → x = 0 ∨ x = 1 := by
  let y := C.projectedParameterCompactGrading a
  let H : 𝔤 := (C.includeCompact y).val
  let t := P.compactTangentEquiv (y : P.k)
  have hH : P.inclusion t = H :=
    (P.compactTangentEquiv_inclusion _).trans (C.include_eq y).symm
  have hs : (ad ℂ 𝔤 H).IsSemisimple :=
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra
      (H := Q.C.h) (C.includeCompact y).property
  apply rationalStabilizer_connected_of_finiteCoefficients P.adjoint H C.ambientConnected
  intro F _ _ _ i hi hF d hd
  letI := d
  let e := P.finiteAdjointTangentEquiv i d hd hi C.ambientConnected hF
  have hinj := P.finiteAdjoint_lieAction_injective i d hd hi C.ambientConnected hF
  have hsem : (⨆ a : ℂ, (lieAction 𝔤 (e t)).eigenspace a) = ⊤ := by
    rw [P.finiteAdjoint_differential_of_tangent i d hd hi C.ambientConnected hF,
      e.symm_apply_apply, hH]
    exact hs.iSup_eigenspace_eq_top
  let W := Fin (Module.finrank ℂ 𝔤) → ℂ
  let b : W ≃ₗ[ℂ] 𝔤 := (Module.finBasis ℂ 𝔤).equivFun.symm
  let c : TauCeti.Comodule ℂ F W := transport d b
  letI := c
  let j : Hom ℂ F W 𝔤 := transportHom d b
  have hdif (s : AlgebraicGroupLieAlgebra ℂ F) (w : W) :
      b (lieAction W s w) = lieAction 𝔤 s (b w) :=
    (differential_natural s j w).symm
  have hc : Function.Injective (lieAction (B := F) W) := by
    intro s s' h
    apply hinj
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := b.surjective x
    exact (hdif s w).symm.trans
      ((congrArg b (LinearMap.congr_fun h w)).trans (hdif s' w))
  have hmap (z : ℂ) :
      ((lieAction W (e t)).eigenspace z).map b.toLinearMap =
        (lieAction 𝔤 (e t)).eigenspace z := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      exact (hdif (e t) w).symm.trans
        ((congrArg b (Module.End.mem_eigenspace_iff.mp hw)).trans (b.map_smul z w))
    · intro hx
      obtain ⟨w, rfl⟩ := b.surjective x
      refine ⟨w, Module.End.mem_eigenspace_iff.mpr (b.injective ?_), rfl⟩
      exact (hdif (e t) w).trans
        ((Module.End.mem_eigenspace_iff.mp hx).trans (b.map_smul z w).symm)
  have hcsem : (⨆ z : ℂ, (lieAction W (e t)).eigenspace z) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := b.toLinearMap) b.injective
    simp only [Submodule.map_iSup, hmap, hsem, Submodule.map_top,
      LinearMap.range_eq_top.mpr b.surjective]
  apply hfinite F W hF c (e t) (rationalStabilizerHopfIdeal d H) hc hcsem
  intro p
  rw [rationalStabilizerHopfIdeal_toIdeal, rationalStabilizerIdeal_le_ker_iff_atPoint, ← hH]
  exact P.finiteAdjoint_stabilizes_iff_commute i d hd hi C.ambientConnected hF
    c hc t (toConv p)

end BottomLayerCartan

end ClassicalFPP
