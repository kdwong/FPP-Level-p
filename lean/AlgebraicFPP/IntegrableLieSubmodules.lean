import SharedGK.Modules.Basic
import AlgebraicFPP.IntegrableLieModules

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {B L : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing L] [LieAlgebra ℂ L] (j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ L)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hs : AlgebraicPointsSeparate B) (hc : ∀ b : B, b * b = b → b = 0 ∨ b = 1)

include hs hc in
theorem rationalOn_embedding (f : V →ₗ[ℂ] W) (hf : Function.Injective f)
    (he : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) v, f ⁅j D,v⁆ = ⁅j D,f v⁆)
    (hW : RationalOn j W) : RationalOn j V := by
  obtain ⟨c,hc'⟩ := hW
  letI := c
  have hstable (D : AlgebraicGroupLieAlgebra ℂ B) (w : W) (hw : w ∈ f.range) :
      lieAction W D w ∈ f.range := by
    obtain ⟨v,rfl⟩ := hw
    exact ⟨⁅j D,v⁆,(he D v).trans (hc' D (f v)).symm⟩
  let S := lieStableSubcomoduleOfConnected hs hc f.range hstable
  letI : TauCeti.Comodule ℂ B f.range := S.instComodule
  let e := LinearEquiv.ofInjective f hf
  letI := transport S.instComodule e
  refine ⟨transport S.instComodule e,fun D v ↦ ?_⟩
  have h₁ : e (lieAction V D v) = lieAction f.range D (e v) :=
    (differential_natural D (transportHom S.instComodule e) v).symm
  have h₂ : f.range.subtype (lieAction f.range D (e v)) = lieAction W D (f v) :=
    (differential_natural D S.subtype (e v)).symm
  apply hf
  exact (congrArg f.range.subtype h₁).trans (h₂.trans ((hc' D _).trans (he D v).symm))

include hs hc in
theorem rationalOn_submodule (S : LieSubmodule ℂ L V) (h : RationalOn j V) :
    RationalOn j S :=
  rationalOn_embedding j hs hc S.toSubmodule.subtype S.toSubmodule.subtype_injective
    (fun _ _ ↦ rfl) h

end InvariantDifferentials
end ABPTV
end ClassicalFPP
