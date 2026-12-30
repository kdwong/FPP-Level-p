import AlgebraicFPP.NormalizerInduction

/-! Naturality of the Harish–Chandra character for any automorphism
normalizing the full Cartan, without a chamber hypothesis. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.PositiveCartan

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (C : PositiveCartan g)

open InnerConjugacy Normalizer
local notation "uMap" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ

/-- Pullback of an infinitesimal character by an arbitrary automorphism
normalizing the Cartan amounts to pullback of the parameter. -/
theorem normalizer_character :
    ∀ (f : g ≃ₗ⁅ℂ⁆ g) (hf : C.h.map f.toLieHom = C.h), CharacterIdentity C f hf := by
  apply by_chambers C (CharacterIdentity C) (of_positive C)
  intro f hf α s hs hz hr ht h x
  let e := s.ofSubalgebras C.h C.h hs
  let y := x.comp e.symm.toLinearEquiv.toLinearMap
  have hy (T : C.h) : y (e T) = x T := congrArg x (e.symm_apply_apply T)
  have hc : C.centralCharacter x = C.centralCharacter y := by
    have h' : y.comp e.toLinearEquiv.toLinearMap = x := LinearMap.ext hy
    have hh := reflected C α e (fun H ↦ Subtype.ext (hr H)) y
    rwa [h'] at hh
  have heq : y.comp ((f.trans s).ofSubalgebras C.h C.h ht).toLinearEquiv.toLinearMap =
      x.comp (f.ofSubalgebras C.h C.h hf).toLinearEquiv.toLinearMap :=
    LinearMap.ext fun H ↦ hy (f.ofSubalgebras C.h C.h hf H)
  have he : envelopingCenterMapOfLieEquiv (f.trans s) = envelopingCenterMapOfLieEquiv f := by
    apply AlgHom.ext
    intro z
    apply Subtype.ext
    change uMap (f.trans s) z.val = uMap f z.val
    rw [← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_trans,AlgEquiv.trans_apply]
    exact congrArg Subtype.val (hz (envelopingCenterMapOfLieEquiv f z))
  have hh := h y
  rw [he,heq,← hc] at hh
  exact hh

end ClassicalFPP.PositiveCartan
