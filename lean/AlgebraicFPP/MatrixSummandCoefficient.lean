import AlgebraicFPP.MatrixSummandCartan

/-! A simultaneous compact character on the designated matrix summands. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace PolarRestriction.Fibre.Realization
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (V : BottomLayerCartan D Q)
  {S L : Type} [LieRing S] [LieAlgebra ℂ S] [LieRing L] [LieAlgebra ℂ L]
  {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ}
  (M : Realization L w) (E : (L × S) ≃ₗ⁅ℂ⁆ Q.l)
  (a : I → D.h)
  (ha : ∀ i, ∃ X : L, M.matrix X = single i i 1 ∧
    LieSubalgebra.inclusion Q.cartan_le_levi (V.includeCompact (a i)) = E (X,0))

local notation "j₀" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "j₁" => (j₀).toLinearMap.comp V.includeCompact
local notation "f₁" => (LieHom.fst ℂ L S).comp E.symm.toLieHom
local notation "f₂" => (LieHom.snd ℂ L S).comp E.symm.toLieHom
local notation "p₁" => M.matrix.comp (f₁)
variable [IsLieAbelian Q.C.h]
include ha

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

/-- The same vector realizes the compact character on every block in
the designated summand. The representation of the complementary ideal
may have an arbitrary compact highest weight. -/
theorem summand_compact_vector
    (X : Representations.{0} Q.leviPair) (τ : LeviCompactType B) (ζ : Module.Dual ℂ D.h)
    (ho : τ.Occurs X.coaction) (hζ : V.IsLeviHighestWeight τ ζ)
    (hw : ∀ Y : Q.l, Y.val ∈ P.k → ∀ i k, (p₁) Y i k ≠ 0 → ζ (a i) = ζ (a k)) :
    ∃ v : X.V, v ≠ 0 ∧ ∀ y : L, (E (y,0)).val ∈ P.k →
      X.action (E (y,0)) v = weightedTrace (ζ ∘ a) (M.matrix y) • v := by
  let f := (weightedTrace (ζ ∘ a)).comp (p₁).toLinearMap
  have hf (Y Z : Q.l) (hy : Y.val ∈ P.k) : f ⁅Y,Z⁆ = 0 := by
    change weightedTrace (ζ ∘ a) ((p₁) ⁅Y,Z⁆) = 0
    rw [(p₁).map_lie]
    exact weightedTrace_bracket _ _ _ (hw Y hy)
  have ht (T : D.h) (hT : (f₂) ((j₁) T) = 0) : f ((j₁) T) = ζ T := by
    conv_rhs => rw [M.summand_combination V E a ha T hT]
    change weightedTrace (ζ ∘ a) ((p₁) ((j₁) T)) = _
    simp [weightedTrace,mul_comm]
  obtain ⟨v,p,hn,hd,hz⟩ := V.compact_ideal_coefficient X τ ζ ho hζ (f₂) f hf ht
  refine ⟨v,fun h ↦ hn (by rw [h,map_zero]),?_⟩
  intro y hy
  let T := ∑ i, M.matrix y i i • a i
  have h₂ (i : I) : (f₂) ((j₁) (a i)) = 0 := by
    obtain ⟨x,_,hi⟩ := ha i
    change (E.symm ((j₀) (V.includeCompact (a i)))).2 = _
    rw [hi,E.symm_apply_apply]
  have hT : (f₂) ((j₁) T) = 0 := by simp only [T,map_sum,map_smul,h₂,smul_zero,Finset.sum_const_zero]
  have he : ζ T = weightedTrace (ζ ∘ a) (M.matrix y) := by simp [T,weightedTrace,mul_comm]
  have hx : (f₂) (E (y,0) - (j₁) T) = 0 := by
    rw [map_sub,hT,sub_zero]
    exact congrArg Prod.snd (E.symm_apply_apply _)
  have hk : (E (y,0) - (j₁) T).val ∈ P.k := by
    refine P.k.sub_mem hy ?_
    change (V.includeCompact T).val ∈ P.k
    rw [V.include_eq]
    exact T.val.property
  have h₀ : f (E (y,0) - (j₁) T) = 0 := by
    rw [map_sub,ht T hT,he,sub_eq_zero]
    change weightedTrace (ζ ∘ a) (M.matrix (E.symm (E (y,0))).1) = _
    rw [E.symm_apply_apply]
  have h := (hz _ hx hk h₀).1
  rw [map_sub,LinearMap.sub_apply,zero_smul,sub_eq_zero] at h
  rw [h,← he]
  exact (hd T hT).1

end PolarRestriction.Fibre.Realization

end ClassicalFPP
