import ClassicalFPP.PairComplex
import ClassicalFPP.LieRestrictionInduction
import Mathlib.CategoryTheory.Abelian.LeftDerived

/-! Short exact sequences detected after restriction of the Lie algebra. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

section Categories

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

/-- A zero morphism of coefficients has the zero morphism of projective
resolutions as a lift, and hence induces zero in every derived degree. -/
theorem leftDerived_preservesZeroMorphisms [EnoughProjectives C]
    (F : C ⥤ D) [F.Additive] (n : ℕ) : (F.leftDerived n).PreservesZeroMorphisms where
  map_zero X Y := by
    rw [Functor.leftDerived_map_eq F n (0 : X ⟶ Y)
      (P := ProjectiveResolution.of X) (Q := ProjectiveResolution.of Y) 0 (by simp)]
    simp
    exact Limits.zero_comp

/-- A natural comparison which is invertible on the three objects
identifies the corresponding short exactness assertions. -/
theorem shortExact_map_iff_of_comparison {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (α : F ⟶ G)
    (Y : ShortComplex C) (h₁ : IsIso (α.app Y.X₁)) (h₂ : IsIso (α.app Y.X₂))
    (h₃ : IsIso (α.app Y.X₃)) : (Y.map F).ShortExact ↔ (Y.map G).ShortExact := by
  let φ := Y.mapNatTrans α
  have : IsIso φ := (ShortComplex.isIso_iff φ).mpr ⟨h₁, h₂, h₃⟩
  exact ⟨ShortComplex.shortExact_of_iso (asIso φ),
    ShortComplex.shortExact_of_iso (asIso φ).symm⟩

end Categories

namespace Representations

universe u

variable {B g h : Type u} [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp Q.inclusion = P.inclusion)
  (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp j.toLinearMap)

/-- Lie restriction neither loses nor creates exactness since the
underlying vector spaces and both linear maps are unchanged. -/
theorem shortExact_restrictLie_iff (Y : ShortComplex (Representations.{u} P)) :
    (Y.map (restrictLieFunctor j hj ha)).ShortExact ↔ Y.ShortExact := by
  let Z := Y.map (restrictLieFunctor j hj ha)
  constructor
  · intro h
    have : Mono Z.f := h.mono_f
    have : Epi Z.g := h.epi_g
    exact ShortComplex.ShortExact.mk'
      ((shortComplex_exact_iff_range Y).mpr ((shortComplex_exact_iff_range Z).mp h.exact))
      (mono_of_injective Y.f (injective_of_mono Z.f))
      (epi_of_surjective Y.g (surjective_of_epi Z.g))
  · intro h
    have : Mono Y.f := h.mono_f
    have : Epi Y.g := h.epi_g
    exact ShortComplex.ShortExact.mk'
      ((shortComplex_exact_iff_range Z).mpr ((shortComplex_exact_iff_range Y).mp h.exact))
      (mono_of_injective Z.f (injective_of_mono Y.f))
      (epi_of_surjective Z.g (surjective_of_epi Y.g))

end Representations

end ClassicalFPP
