import AlgebraicFPP.CartanAdjointRoots
import AlgebraicFPP.CorootRealSpan

/-! Compact-adjoint symmetry of a character trivial on the compact Lie
algebra and defined over the real form. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 410000
set_option quotPrecheck false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (P : CartanPair A g)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "θ" => complexificationLieEquiv P.theta


namespace CartanPair


variable (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hC : P.StableCartan C)

theorem adjointCartan_coroot (a : C.h.root) :
    P.adjointCartan C hC (C.rootSystem.coroot a) = C.rootSystem.coroot a := by
  apply C.rootSystem.flip.toPerfPair.injective
  apply LinearMap.ext_on (s := Set.range C.rootSystem.root) (by simp)
  rintro _ ⟨b,rfl⟩
  exact (P.adjointCartan_root C hC b (C.rootSystem.coroot a)).trans
    (Complex.conj_eq_iff_im.mpr (C.root_coroot_real b a))

include hC in
theorem real_restriction_of_compact_zero (ζ : Dual ℂ 𝔤)
    (hr : ∀ X, ζ (σ X) = conj (ζ X)) (hk : ∀ X : P.k, ζ X.val = 0) :
    ζ.comp C.h.incl.toLinearMap ∈ C.rootSystem.rootSpan ℝ := by
  have hs (X : 𝔤) : ζ (θ X) = - ζ X := by
    have h : X ∈ P.k.toSubmodule ⊔ P.p := by rw [P.isCompl_k_p.sup_eq_top]; trivial
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    have hu' : ζ u = 0 := hk ⟨u,hu⟩
    rw [map_add,P.complexificationTheta_fixed hu,P.complexificationTheta_neg hv,
      map_add,map_neg,map_add,hu',zero_add,zero_add]
  apply C.mem_rootSpan_of_coroots
  intro a
  let T := C.rootSystem.coroot a
  have he : P.compactAdjoint T.val = T.val :=
    congrArg Subtype.val (P.adjointCartan_coroot C hC a)
  apply Complex.conj_eq_iff_im.mp
  change conj (ζ T.val) = ζ T.val
  exact (hr T.val).symm.trans (by
    rw [show ζ (σ T.val) = ζ (P.compactAdjoint T.val) by
      rw [compactAdjoint,map_neg,hs,neg_neg],he])

end CartanPair
end ClassicalFPP
