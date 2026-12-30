import AlgebraicFPP.CharacterEigenIso
import AlgebraicFPP.CompactInCoordinates
import AlgebraicFPP.SimpleCompactNormalization

/-! Passage from a compact eigenspace to its rational multiplicity. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  {J : Representations.{0} P} {μ : CompactType A}
  (b : (Fin μ.dim → ℂ) ≃ₗ[ℂ] ℂ) (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
  (hb : ∀ k v, b (R.action μ.action k v) = R.point k (η : ℂ ⊗[ℝ] A) * b v)

local notation "A₁" => ℂ ⊗[ℝ] A

include hb in
/-- A nonzero compact character vector spanning its eigenspace
realizes the corresponding rational compact type with multiplicity one. -/
theorem occursOnce_of_eigenline (v : J.V) (hv : v ≠ 0)
    (he : ∀ k, J.compactAction k v = R.point k (η : A₁) • v)
    (hl : ∀ w, (∀ k, J.compactAction k w = R.point k (η : A₁) • w) →
      ∃ a : ℂ, w = a • v) :
    μ.Occurs J.coaction ∧ μ.OccursOnce J.coaction := by
  letI := μ.action
  letI := J.coaction
  letI : AddCommGroup (TauCeti.Comodule.Hom ℂ (A₁) (Fin μ.dim → ℂ) J.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨j,hj⟩ := map_of_character_vector μ.action b η hb J v he
  have hn : j.toLinearMap ≠ 0 := by
    intro h
    exact hv (hj.symm.trans (LinearMap.congr_fun h _))
  have hn' : j ≠ 0 := fun h ↦ hn (by rw [h]; rfl)
  refine ⟨⟨j,hn⟩,(finrank_eq_one_iff_of_nonzero' j hn').mpr ?_⟩
  obtain ⟨E,hE⟩ := compact_in_coordinates J μ.action
  intro f
  let u := b.symm 1
  have he' (k : R.K) : J.compactAction k (E f u) =
      R.point k (η : A₁) • E f u := by
    have h : R.action μ.action k u = R.point k (η : A₁) • u := by
      apply b.injective
      rw [hb,map_smul,smul_eq_mul]
    rw [← (E f).isIntertwining _ _,h,map_smul]
  obtain ⟨a,ha⟩ := hl (E f u) he'
  rw [hE] at ha
  refine ⟨a,DFunLike.ext _ _ fun t ↦ ?_⟩
  have ht : b t • u = t := by
    apply b.injective
    rw [map_smul,smul_eq_mul,show b u = 1 from b.apply_symm_apply _,mul_one]
  have hu : (a • j : TauCeti.Comodule.Hom ℂ (A₁) (Fin μ.dim → ℂ) J.V) u = f u :=
    (congrArg (fun z ↦ a • z) hj).trans ha.symm
  exact (congrArg (a • j) ht.symm).trans (by rw [map_smul,hu,← map_smul,ht])

end ABPTV

end ClassicalFPP
