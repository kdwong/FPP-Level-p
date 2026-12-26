import ClassicalFPP.RationalTangentJordan
import ClassicalFPP.CompactLeviLieCartan
import ClassicalFPP.LeviCartanTriangular
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

noncomputable section

open LieAlgebra LieModule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "L" => AlgebraicGroupLieAlgebra ℂ

include C

private theorem compact_group_center_eigenspaces_span
    {F V : Type u} [CommRing F] [HopfAlgebra ℂ F]
    [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ F V]
    (c : TauCeti.Comodule ℂ F 𝔤)
    (j : L F →ₗ⁅ℂ⁆ P.k) (hj : Function.Injective j)
    (hcartan : ∀ x : D.h, ∃ t, j t = (x : P.k))
    (hact : letI := c; ∀ t, lieAction 𝔤 t = ad ℂ 𝔤 ((j t : P.k) : 𝔤))
    (x : center ℂ (L F)) :
    (⨆ a : ℂ, (lieAction V x.val).eigenspace a) = ⊤ := by
  letI := c
  have hinj : Function.Injective (lieAction (B := F) 𝔤) := by
    intro y z he
    apply hj
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hcenter : ((j y : P.k) : 𝔤) - ((j z : P.k) : 𝔤) ∈ center ℂ 𝔤 := by
      refine (mem_maxTrivSubmodule ℂ 𝔤 𝔤 _).mpr fun v ↦ ?_
      have hv := LinearMap.congr_fun ((hact y).symm.trans (he.trans (hact z))) v
      rw [lie_sub, ← lie_skew v ((j y : P.k) : 𝔤), ← lie_skew v ((j z : P.k) : 𝔤),
        show ⁅((j y : P.k) : 𝔤), v⁆ = ⁅((j z : P.k) : 𝔤), v⁆ from hv, sub_self]
    rwa [LieAlgebra.center_eq_bot (R := ℂ) («L» := 𝔤), LieSubmodule.mem_bot] at hcenter
  have hx : j x.val ∈ D.h := by
    have hn : j x.val ∈ D.h.normalizer := by
      apply (D.h.mem_normalizer_iff _).mpr
      intro y hy
      obtain ⟨z, rfl⟩ := hcartan ⟨y, hy⟩
      have hz : ⁅z, x.val⁆ = 0 := (mem_maxTrivSubmodule ℂ (L F) (L F) x.val).mp x.property z
      have h' : ⁅j x.val, j z⁆ = 0 := by
        rw [← j.map_lie, ← lie_skew x.val z, hz, neg_zero, map_zero]
      rw [h']
      exact D.h.zero_mem
    rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn
  let v : D.h := ⟨j x.val, hx⟩
  have hv : ((j x.val : P.k) : 𝔤) ∈ Q.C.h :=
    C.include_eq v ▸ (C.includeCompact v).property
  have hs : (lieAction 𝔤 x.val).IsSemisimple := by
    rw [hact]
    exact IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := Q.C.h) hv
  exact tangent_eigenspaces_span_of_detecting_representation hinj x.val hs.iSup_eigenspace_eq_top

/-- Central algebraic tangents of the original compact group act
semisimply in rational representations. -/
theorem ambientCompact_center_eigenspaces_span
    {V : Type u} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ A V]
    (x : center ℂ (L A)) :
    (⨆ a : ℂ, (lieAction V x.val).eigenspace a) = ⊤ := by
  let j := (P.compactLiePair C.ambientPoints).inclusion
  have hj : Function.Injective j := fun _ _ he ↦ P.injective_inclusion
    (show P.inclusion _ = P.inclusion _ from congrArg Subtype.val he)
  apply C.compact_group_center_eigenspaces_span P.adjoint j hj
    (fun y ↦ P.compactLiePair_full C.ambientPoints (y : P.k)) _ x
  intro t
  apply LinearMap.ext
  intro v
  exact P.adjoint_differential t v

/-- Central algebraic tangents of the compact Levi group act
semisimply in rational representations. -/
theorem leviCompact_center_eigenspaces_span
    {V : Type u} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
    (x : center ℂ (L B)) :
    (⨆ a : ℂ, (lieAction V x.val).eigenspace a) = ⊤ := by
  let j := (Q.compactLieAtLeviGroup C.ambientPoints).inclusion
  have he (t : L B) : ((j t : P.k) : 𝔤) = Q.ambientPair.inclusion t :=
    DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) t
  have hj : Function.Injective j := C.compactInclusion_injective
  apply C.compact_group_center_eigenspaces_span Q.ambientPair.adjoint j hj ?_ ?_ x
  · intro y
    refine ⟨C.tangent y, Subtype.ext ?_⟩
    exact (he _).trans ((DFunLike.congr_fun Q.levi_inclusion _).symm.trans (C.tangent_eq y))
  · intro t
    apply LinearMap.ext
    intro v
    change LinearMap.tensorComponent (tangentFunctional B t) (Q.ambientPair.adjoint.coact v) =
      ⁅((j t : P.k) : 𝔤), v⁆
    rw [Q.ambient_adjoint_differential, he]

end ClassicalFPP.BottomLayerCartan
