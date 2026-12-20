import ClassicalFPP.ProjectiveExtConnecting
import ClassicalFPP.ProjectiveExtConeLift

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Abelian CochainComplex.HomComplex

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{v} C] {X : C}

/-- The covariant native Ext connecting operation has the explicit degree
sign on projective-resolution representatives, in every degree including zero. -/
theorem projectiveExt_comp_extClass (P : ProjectiveResolution X)
    (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)
    (z : P.complex.X n ⟶ S.X₃) (hz : P.complex.d (n + 1) n ≫ z = 0)
    (y : P.complex.X n ⟶ S.X₂) (hy : y ≫ S.g = z)
    (x : P.complex.X (n + 1) ⟶ S.X₁)
    (hx : P.complex.d (n + 2) (n + 1) ≫ x = 0)
    (hxy : x ≫ S.f = P.complex.d (n + 1) n ≫ y) :
    (P.extMk z (n + 1) rfl hz).comp hS.extClass rfl =
      ((n + 1 : ℕ) : ℤ).negOnePow • P.extMk x (n + 2) rfl hx := by
  let z' := projectiveResolutionExtCocycle P n z hz
  let x' := projectiveResolutionExtCocycle P (n + 1) x hx
  have hz' : (projectiveResolutionExtCochain P n y).comp
      (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.g)) (add_zero _) = z'.1 := by
    rw [← projectiveResolutionExtCochain_postcomp, hy]
    rfl
  have h := projectiveExt_comp_extClass_of_cone P S hS n z'
    ((n : ℤ).negOnePow • x') (projectiveResolutionExtCochain P n y)
    (projectiveResolution_cone_relation P S n x hx y hxy) hz'
  change (P.extMk z (n + 1) rfl hz).comp hS.extClass rfl =
    P.extEquivCohomologyClass.symm (.mk (-((n : ℤ).negOnePow • x'))) at h
  rw [h]
  let F := P.extAddEquivCohomologyClass.symm.toAddMonoidHom.comp
    (CohomologyClass.mkAddMonoidHom P.cochainComplex
      ((CochainComplex.singleFunctor C 0).obj S.X₁) ((n + 1 : ℕ) : ℤ))
  change F (-((n : ℤ).negOnePow • x')) =
    ((n + 1 : ℕ) : ℤ).negOnePow • F x'
  rw [map_neg, map_zsmul_unit]
  simp only [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.neg_smul]

end ClassicalFPP
