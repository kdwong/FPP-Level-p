import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSpecialGroup
import ClassicalFPP.SectionTenSubgroup

/-! Factorization through a closed algebraic subgroup in defining coordinates. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 2600

namespace ClassicalFPP.OrdinaryGrading.PlaneRotation
open RationalComodule TauCeti.Comodule TauCeti.GeneralLinear
variable {A B C : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C]
local notation "G" D:arg => WithConv (D →ₐ[ℂ] ℂ)

theorem point_factor (f : A →ₐc[ℂ] B) (g : A →ₐc[ℂ] C)
    (hf : Function.Surjective f) (hc : AlgebraicPointsSeparate C)
    (h : ∀ z : G C, ∃ t : G B, pointPullback f t = pointPullback g z) :
    ∃ r : B →ₐc[ℂ] C, ∀ (z : G C) (t : G B),
      pointPullback f t = pointPullback g z → pointPullback r z = t := by
  have hk : RingHom.ker f.toAlgHom.toRingHom ≤ RingHom.ker g.toAlgHom.toRingHom := by
    intro x hx
    change g x = 0
    apply hc
    intro z
    obtain ⟨t,he⟩ := h (toConv z)
    change z (g x) = z 0
    have he' : t.ofConv (f x) = z (g x) := AlgHom.congr_fun (congrArg WithConv.ofConv he) x
    change f x = 0 at hx
    rw [←he',hx,map_zero,map_zero]
  obtain ⟨r,hr⟩ := SectionTen.bialgebra_factor f hf g hk
  refine ⟨r,fun z t he ↦ ?_⟩
  apply WithConv.ext
  apply AlgHom.ext
  intro y
  obtain ⟨x,rfl⟩ := hf y
  change z.ofConv (r (f x)) = t.ofConv (f x)
  have hh : r (f x) = g x := DFunLike.congr_fun hr x
  rw [hh]
  exact (AlgHom.congr_fun (congrArg WithConv.ofConv he) x).symm

variable {J : Type} [Fintype J] [DecidableEq J]
    (c : TauCeti.Comodule ℂ A (J → ℂ)) (d : TauCeti.Comodule ℂ B (J → ℂ))
    {k : ℕ} (b : Basis (Fin k) ℂ (J → ℂ))

theorem matrix_pair (s : G A) (t : G B) (h : array c s = array d t) :
    (letI := c; s.ofConv.comp (coordinateBialgHom (H := A) b).toAlgHom) =
    (letI := d; t.ofConv.comp (coordinateBialgHom (H := B) b).toAlgHom) := by
  let := c
  let := d
  have he : atPoint s.ofConv c = atPoint t.ofConv d := by
    apply LinearMap.ext
    intro v
    rw [←array_apply,←array_apply,h]
  have hm : pointMatrix b s.ofConv = pointMatrix b t.ofConv := by
    rw [pointMatrix_toMatrix,pointMatrix_toMatrix,he]
  apply coordinateHopfAlgebra_algHom_ext ℂ k
  intro i j
  exact (congrArg s.ofConv (coordinateBialgHom_X (H := A) b i j)).trans
      ((congrFun (congrFun hm i) j).trans
        (congrArg t.ofConv (coordinateBialgHom_X (H := B) b i j)).symm)

theorem matrix_factor
    (ha : letI := c; Function.Surjective (coordinateBialgHom (H := A) b))
    (hc : AlgebraicPointsSeparate C)
    (w : B →ₐc[ℂ] C)
    (h : ∀ z : G C, ∃ t : G A, array c t = array d (pointPullback w z)) :
    ∃ r : A →ₐc[ℂ] C, ∀ (z : G C) (t : G A),
      array c t = array d (pointPullback w z) → pointPullback r z = t := by
  let := c
  let := d
  let f := coordinateBialgHom (H := A) b
  let g := w.comp (coordinateBialgHom (H := B) b)
  have hp (z : G C) : ∃ t : G A, pointPullback f t = pointPullback g z := by
    obtain ⟨t,ht⟩ := h z
    exact ⟨t,WithConv.ext (matrix_pair c d b _ _ ht)⟩
  obtain ⟨r,hr⟩ := point_factor f g ha hc hp
  exact ⟨r,fun z t ht ↦ hr z t (WithConv.ext (matrix_pair c d b _ _ ht))⟩

#print axioms matrix_factor
end ClassicalFPP.OrdinaryGrading.PlaneRotation
