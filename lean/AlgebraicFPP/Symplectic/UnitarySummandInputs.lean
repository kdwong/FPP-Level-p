import AlgebraicFPP.UnitaryLeviCharacter
import AlgebraicFPP.UnitaryInducingCharacter
import AlgebraicFPP.UnitaryAngularLine
import AlgebraicFPP.MatrixSummandCharacter
import AlgebraicFPP.MatrixSummandCoefficient

/-! Restriction of the infinitesimal character and of the scalar compact line to the
first factor of an intermediate Levi. -/

noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.HarishChandra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable {A' B' g' : Type} [CommRing A'] [HopfAlgebra ℝ A']
  [LieRing g'] [LieAlgebra ℝ g'] [FiniteDimensional ℝ g'] [IsSemisimple ℝ g']
  [IsKilling ℂ (ℂ ⊗[ℝ] g')] [CommRing B'] [HopfAlgebra ℂ B']
  {P' : CartanPair A' g'} {Q' : ProperThetaStableParabolic P' B'}
  {D' : CompactWeightData P'} (V : BottomLayerCartan D' Q')
  {S : Type} [LieRing S] [LieAlgebra ℂ S]
  (E : (Q.levi × S) ≃ₗ⁅ℂ⁆ Q'.l)
  (a : Fin (p+q) → D'.h)
  (ha : ∀ i, ∃ X : Q.levi, Q.blockRealization.matrix X = single i i 1 ∧
    LieSubalgebra.inclusion Q'.cartan_le_levi (V.includeCompact (a i)) = E (X,0))
  [IsLieAbelian Q'.C.h] [P'.pairCoordinates.Presentation] [Q'.ambientPair.Presentation]

include ha
local notation "ι₁" => E.toLieHom.comp (LieHom.inl ℂ Q.levi S)

theorem block_of_cartan (U : Representations.{0} Q'.leviPair) (φ : Module.Dual ℂ Q'.C.h)
    (hχ : Q'.HasLeviInfinitesimalCharacter U φ) (u : ℝ)
    (h : d.InducingCharacter u (fun j ↦ φ (V.includeCompact (a (finSumFinEquiv j))))) :
    Q.HasBlockCharacter u (U.action.comp (ι₁)) := by
  obtain ⟨σ,hs,hσ⟩ := h
  refine ⟨σ,hs,fun k ↦ ?_⟩
  let b := blockAxes σ k hs
  have ht := Q.blockRealization.summand_character V E a ha b U φ hχ
  have hw (i : Fin ((d.block k).topSize + (d.block k).bottomSize)) :
      φ (V.includeCompact (a (b i).val)) =
        (d.leviContent k : ℂ) + (d.splitExponent ⟨k,i⟩ : ℂ) - (u : ℂ) :=
    hσ ⟨k,i⟩
  simp only [hw] at ht
  exact ht

theorem angular_of_cartan (U : Representations.{0} Q'.leviPair)
    (τ : LeviCompactType B') (ζ : Module.Dual ℂ D'.h)
    (ho : τ.Occurs U.coaction) (hζ : V.IsLeviHighestWeight τ ζ)
    (u : ℝ)
    (hw : ζ ∘ a = fun i ↦ (d.angularWeight (finSumFinEquiv.symm i) : ℂ) - (u : ℂ))
    (he : ∀ Y : Q'.l, Y.val ∈ P'.k → ∀ i k,
      Q.blockRealization.matrix (E.symm Y).1 i k ≠ 0 → ζ (a i) = ζ (a k))
    (hc : ∀ (x : Q.levi) (b : Matrix (Fin p) (Fin p) ℂ)
      (c : Matrix (Fin q) (Fin q) ℂ),
      C.lie x.val = unitaryBlockDiagonal b c → (E (x,0)).val ∈ P'.k) :
    Q.HasAngularLine u (U.action.comp (ι₁)) := by
  obtain ⟨v,hv,ht⟩ := Q.blockRealization.summand_compact_vector V E a ha U τ ζ ho hζ he
  rw [hw] at ht
  exact ⟨v,hv,fun x b c h ↦ ht x (hc x b c h)⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates
end ClassicalFPP
