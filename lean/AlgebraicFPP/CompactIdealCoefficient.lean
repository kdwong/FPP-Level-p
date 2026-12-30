import AlgebraicFPP.Symplectic.CompactLeviCoefficient

/-! Matrix coefficients with prescribed scalar action on one compact ideal. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 990000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)


local notation "L" => Q.l.comap P.k.incl
open PolarRestriction

local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

open HighestVector

/-- The character only has to agree with the given weight on the
Cartan subspace in the kernel of the complementary projection. -/
theorem compact_ideal_coefficient (X : Representations.{u} Q.leviPair)
    (τ : LeviCompactType B) (ζ : C.Weight)
    (ho : τ.Occurs X.coaction) (hζ : C.IsLeviHighestWeight τ ζ)
    {S : Type u} [LieRing S] [LieAlgebra ℂ S] (M : Q.l →ₗ⁅ℂ⁆ S)
    (f : Q.l →ₗ[ℂ] ℂ) (hf : ∀ A B : Q.l, A.val ∈ P.k → f ⁅A,B⁆ = 0)
    (ht : ∀ T, M ((j) (C.includeCompact T)) = 0 → f ((j) (C.includeCompact T)) = ζ T) :
    ∃ (v : X.V) (p : X.V →ₗ[ℂ] (Fin τ.dim → ℂ)), p v ≠ 0 ∧
      (∀ T, M ((j) (C.includeCompact T)) = 0 → ScalarOn X.action v p ((j) (C.includeCompact T)) (ζ T)) ∧
      (∀ A : Q.l, M A = 0 → A.val ∈ P.k → f A = 0 → ScalarOn X.action v p A 0) := by
  let F := f.comp (compactLeviEmbedding Q).toLinearMap
  have hF (A B : L) : F ⁅A,B⁆ = 0 := by
    change f (compactLeviEmbedding Q ⁅A,B⁆) = 0
    rw [(compactLeviEmbedding Q).map_lie]
    exact hf _ _ A.val.property
  let G := M.comp (compactLeviEmbedding Q)
  let I : LieIdeal ℂ (L) := G.ker ⊓ characterKernel F hF
  have hI (T : D.h) (h : C.compactCartanIntoLevi T ∈ I) : ζ T = 0 := by
    have h₁ : M (compactLeviEmbedding Q (C.compactCartanIntoLevi T)) = 0 := h.1
    have h₂ : f (compactLeviEmbedding Q (C.compactCartanIntoLevi T)) = 0 := h.2
    rw [C.compactLeviEmbedding_cartan] at h₁ h₂
    exact (ht T h₁).symm.trans h₂
  letI := τ.action
  let J := AlgebraicGroupLieAlgebra ℂ B
  let V := Fin τ.dim → ℂ
  let d := RationalComodule.lieAction (B := B) V
  let e := C.compactLeviLieEquiv
  letI : FiniteDimensional ℂ J := Module.Finite.of_injective e.toLinearEquiv.toLinearMap e.injective
  letI : Nontrivial V := τ.simple.1
  letI : LieRingModule J V := LieRingModule.compLieHom V d
  letI : LieModule ℂ J V := LieModule.compLieHom V d
  letI : LieModule.IsIrreducible ℂ J V :=
    RationalComodule.lieIrreducible_of_simple_of_connected C.leviPoints C.leviConnected τ.simple
  have hk := C.leviType_ideal_trivial τ ζ hζ I hI
  obtain ⟨v,p,hn,hs⟩ := RationalComodule.compact_scalar_coefficient X τ.action τ.simple ho
  refine ⟨v,p,hn,?_,?_⟩
  · intro T hT
    have he : Q.leviPair.inclusion (C.tangent T) = (j) (C.includeCompact T) :=
      Subtype.ext ((C.tangent_eq T).trans (C.include_eq T).symm)
    rw [← he]
    apply hs
    obtain ⟨w,hw,hc,_⟩ := hζ
    apply scalar_of_commuting (C.tangent T) (ζ T) w hw (hc T)
    intro Y t
    refine hk _ ?_ t
    rw [e.map_lie]
    refine ⟨?_,hF _ _⟩
    have hx : G (e (C.tangent T)) = 0 := by
      change M (compactLeviEmbedding Q (C.compactLeviLieEquiv (C.tangent T))) = 0
      rw [C.compactLeviEmbedding_inclusion,he,hT]
    change G ⁅e (C.tangent T), e Y⁆ = 0
    rw [G.map_lie,hx,zero_lie]
  · intro A hm hA hz
    let Y : L := ⟨⟨A.val,hA⟩,A.property⟩
    let U := C.compactLeviLieEquiv.symm Y
    have he : C.compactLeviLieEquiv U = Y := C.compactLeviLieEquiv.apply_symm_apply Y
    have he' : Q.leviPair.inclusion U = A := by
      rw [← C.compactLeviEmbedding_inclusion,he]
      rfl
    have hz' : F (C.compactLeviLieEquiv U) = 0 := by rw [he]; exact hz
    rw [← he']
    apply hs
    intro z
    rw [zero_smul]
    have hm' : G (C.compactLeviLieEquiv U) = 0 := by rw [he]; exact hm
    exact hk U ⟨hm',hz'⟩ z

end ClassicalFPP.BottomLayerCartan
