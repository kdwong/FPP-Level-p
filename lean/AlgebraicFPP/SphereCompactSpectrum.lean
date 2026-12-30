import SharedGK.Modules.Basic
import AlgebraicFPP.SphereCountable
import AlgebraicFPP.AngularSpectrum
import AlgebraicFPP.MixedCompactPoints
import ClassicalFPP.RationalCompactForms
import ClassicalFPP.RationalHermitianDifferential

/-! The Casimir spectrum on rational compact modules. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

open RationalComodule Langlands.LinearAlgebraicGroups TauCeti.Comodule

variable {A V W ι : Type} [CommRing A] [HopfAlgebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Fintype ι] (T : ι → ι → AlgebraicGroupLieAlgebra ℂ A)

def compactSum (V : Type) [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ A V] :
    End ℂ V :=
  -(1/2 : ℂ) • ∑ i, ∑ j, lieAction V (T i j) * lieAction V (T i j)

variable [TauCeti.Comodule ℂ A V] [TauCeti.Comodule ℂ A W]

theorem compactSum_apply (v : V) :
    compactSum T V v = -(1/2 : ℂ) • ∑ i, ∑ j, lieAction V (T i j) (lieAction V (T i j) v) := by
  simp only [compactSum,LinearMap.smul_apply,LinearMap.sum_apply,Module.End.mul_apply]

theorem compactSum_natural (f : TauCeti.Comodule.Hom ℂ A V W) (v : V) :
    f (compactSum T V v) = compactSum T W (f v) := by
  rw [compactSum_apply, compactSum_apply, map_smul]
  apply congrArg (fun x : W ↦ -(1/2 : ℂ) • x)
  change f.toLinearMap (∑ i, ∑ j, lieAction V (T i j) (lieAction V (T i j) v)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (differential_natural (T i j) f (lieAction V (T i j) v)).symm.trans
    (congrArg (lieAction W (T i j)) (differential_natural (T i j) f v).symm)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (γ : CoordinateConjugation A) (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
  (hsep : SeparatingPointFamily fun k ↦ (κ k).ofConv)
  (hc : ∀ a, Continuous fun k ↦ (κ k).ofConv a)
  (hk : ∀ k, γ.point (κ k) = κ k)
  (hT : ∀ i j, γ.tangent (T i j) = T i j)

include hsep hc hk hT in
theorem compactSum_finite [FiniteDimensional ℂ V] :
    (⨆ z : ℂ, (compactSum T V).eigenspace z) = ⊤ := by
  let d := (inferInstance : TauCeti.Comodule ℂ A V)
  obtain ⟨b,_,hi,hp⟩ := exists_positive_invariant_form_of_compactPoints κ hc d
  have hs : AlgebraicPointsSeparate A := fun x y h ↦ hsep x y (fun k ↦ h (κ k).ofConv)
  have hi' := mixed_at_complexPoints_of_fixedPoints γ d d b κ hsep hk hi
  have ht (i j : ι) (x y : V) :
      b (lieAction V (T i j) x) y = -b x (lieAction V (T i j) y) := by
    have hh := sesquilinear_differential_of_invariant γ hs d b hi' (T i j) x y
    rw [hT] at hh
    exact eq_neg_of_add_eq_zero_left hh
  apply eigenspaces_of_proportional_adjoint b hp _ 1
  intro x y
  have he (i j : ι) : b (lieAction V (T i j) (lieAction V (T i j) x)) y =
      b x (lieAction V (T i j) (lieAction V (T i j) y)) := by
    rw [ht, ht, neg_neg]
  rw [compactSum_apply,compactSum_apply,one_mul]
  simp only [map_smulₛₗ, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, he,
    RingHom.id_apply, starRingEnd_apply, star_neg, star_div₀, star_one, star_ofNat]

include hsep hc hk hT in
/-- The same countable set of eigenvalues works on every rational
module, including those of infinite dimension. -/
theorem compactSum_weights [Algebra.FiniteType ℂ A] :
    Weights (compactSum T V) (eigenvalues (compactSum T A)) := by
  refine ⟨top_unique ?_, eigenvalue_of_coefficients (compactSum T A) (compactSum T V)
    (fun φ v ↦ compactSum_natural T (matrixCoefficientHom (B := A) φ) v)⟩
  intro v _
  obtain ⟨S,hS,hv⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := A) v
  letI := S.instComodule
  letI : FiniteDimensional ℂ S := hS
  have hw := compactSum_finite (V := ↥S) T γ κ hsep hc hk hT
  let y : S := ⟨v,hv⟩
  suffices he : ∀ x : S, x.val ∈ ⨆ z : ℂ, (compactSum T V).eigenspace z from he y
  intro x
  have hx : x ∈ ⨆ z : ℂ, (compactSum T S).eigenspace z := hw.symm ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | zero => exact Submodule.zero_mem _
  | add u w _ _ hu hw => exact Submodule.add_mem _ hu hw
  | mem z u hu =>
    refine Submodule.mem_iSup_of_mem z (End.mem_eigenspace_iff.mpr ?_)
    exact (compactSum_natural T S.subtype u).symm.trans
      (by rw [End.mem_eigenspace_iff.mp hu,map_smul]; rfl)

end ClassicalFPP.OrdinaryInduction.Angular.Sphere
