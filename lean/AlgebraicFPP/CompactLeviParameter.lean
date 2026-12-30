import ClassicalFPP.BottomLayerGradingScalar

/-! The infinitesimal character on the compact centre of a Levi subalgebra. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g

/-- On every compact Cartan element annihilated by all Levi roots, the
normalized infinitesimal character agrees with the highest weight of
each occurring compact type. -/
theorem parameter_eq_of_levi_roots_zero
    {Z : Representations.{u} Q.leviPair} {lam : Module.Dual ℂ Q.C.h}
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    {τ : LeviCompactType B} {ξ : C.Weight}
    (hξ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs Z.coaction)
    (H : D.h) (hroot : ∀ α : Q.C.h.root, (α.1 Q.grading).re = 0 →
      α.1 (C.includeCompact H) = 0) :
    lam (C.includeCompact H) = ξ H := by
  let T := C.includeCompact H
  let j := LieSubalgebra.inclusion Q.cartan_le_levi
  have hc : j T ∈ Q.leviCenter := by
    let E := LieAlgebra.ad ℂ (𝔤) (T : 𝔤)
    have hle : Q.l.toSubmodule ≤ LinearMap.ker E := by
      rw [Q.levi_space]
      refine sup_le (fun y hy ↦ ?_) (iSup₂_le fun α hα y hy ↦ ?_)
      · change ⁅(T : 𝔤), y⁆ = 0
        exact congrArg Subtype.val (LieModule.IsTrivial.trivial T (⟨y,hy⟩ : Q.C.h))
      · change ⁅(T : 𝔤), y⁆ = 0
        have he : ⁅(T : 𝔤), y⁆ = α.1 (C.includeCompact H) • y :=
          IsKilling.lie_eq_smul_of_mem_rootSpace hy T
        rw [he,hroot α hα,zero_smul]
    apply (mem_maxTrivSubmodule ℂ Q.l Q.l _).mpr
    intro y
    apply Subtype.ext
    have he : ⁅(T : 𝔤), (y : 𝔤)⁆ = 0 := hle y.property
    change ⁅(y : 𝔤), (T : 𝔤)⁆ = 0
    rw [← lie_skew,he,neg_zero]
  let z : Q.leviCenter := ⟨j T,hc⟩
  obtain ⟨v,hv,he⟩ := C.exists_leviWeightVector_of_occurs Z τ ξ hξ hocc
  have hz := (Q.hasLeviInfinitesimalCharacter_restrictions Z lam hχ).2 z v
  exact (smul_left_injective ℂ hv) (hz.symm.trans (he H))

end ClassicalFPP.BottomLayerCartan
