import ClassicalFPP.SectionTenCartanFactors
import ClassicalFPP.SectionTenSplitSubalgebra
import ClassicalFPP.WeaklyGoodRealization

/-! The parabolic, its Levi and its nilradical in two commuting summands. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open ProductSystem

variable {A B U g h n : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [CommRing U] [HopfAlgebra ℝ U]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [LieRing n] [LieAlgebra ℝ n] [FiniteDimensional ℝ n] [IsSemisimple ℝ n]
  {R : CartanPair U n} {P : CartanPair A g} {S : CartanPair B h}

local notation "L" => ℂ ⊗[ℝ] g
local notation "M" => ℂ ⊗[ℝ] h
local notation "N" => ℂ ⊗[ℝ] n


variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] n)]
  {I J : Type} [CommRing I] [HopfAlgebra ℂ I] [CommRing J] [HopfAlgebra ℂ J]
  {F : RealFactors R P S} {Q : ProperThetaStableParabolic P I} {Q' : ProperThetaStableParabolic R J}


/-- The parabolic and Levi contain the full second summand, and
the nilradical is contained in the first summand. -/
structure ParabolicFactors (F : RealFactors R P S) (Q : ProperThetaStableParabolic P I)
    (Q' : ProperThetaStableParabolic R J) : Prop where
  parabolic : ∀ x, x ∈ Q'.q ↔ (F.e x).1 ∈ Q.q
  levi : ∀ x, x ∈ Q'.l ↔ (F.e x).1 ∈ Q.l
  radical : ∀ x, x ∈ Q'.u ↔ (F.e x).1 ∈ Q.u ∧ (F.e x).2 = 0

namespace ParabolicFactors
variable (a : ParabolicFactors F Q Q')
include a

def parabolicEquiv : Q'.q ≃ₗ⁅ℂ⁆ Q.q × (M) :=
  fullSecond F.e _ _ a.parabolic

def leviEquiv : Q'.l ≃ₗ⁅ℂ⁆ Q.l × (M) :=
  fullSecond F.e _ _ a.levi

def radicalEquiv : Q'.u ≃ₗ⁅ℂ⁆ Q.u :=
  zeroSecond F.e _ _ a.radical

def compactRadicalEquiv : (Q'.u ⊓ R.k : LieSubalgebra ℂ (N)) ≃ₗ⁅ℂ⁆
    (Q.u ⊓ P.k : LieSubalgebra ℂ (L)) := by
  refine zeroSecond F.e _ _ ?_
  intro x
  change (x ∈ Q'.u ∧ x ∈ R.k) ↔
    ((F.e x).1 ∈ Q.u ∧ (F.e x).1 ∈ P.k) ∧ (F.e x).2 = 0
  rw [a.radical,F.compact_iff]
  exact ⟨fun ⟨⟨hu,hz⟩,hk,_⟩ ↦ ⟨⟨hu,hk⟩,hz⟩,
    fun ⟨⟨hu,hk⟩,hz⟩ ↦ ⟨⟨hu,hz⟩,hk,hz.symm ▸ S.k.zero_mem⟩⟩

theorem degree : Q'.degree = Q.degree :=
  a.compactRadicalEquiv.toLinearEquiv.finrank_eq

theorem projection (x : Q'.q) : a.leviEquiv (Q'.projection x) =
      (Q.projection (a.parabolicEquiv x).1,(a.parabolicEquiv x).2) := by
  let y := a.parabolicEquiv x
  let b := a.leviEquiv (Q'.projection x)
  have h := (Q'.projection_kernel (x - LieSubalgebra.inclusion Q'.levi_le_parabolic
      (Q'.projection x))).mp (by rw [map_sub,Q'.projection_levis,sub_self])
  have hs := (a.radical (x.val - (Q'.projection x).val)).mp h
  rw [map_sub,Prod.fst_sub,Prod.snd_sub] at hs
  have h₁ : Q.projection (y.1 - LieSubalgebra.inclusion Q.levi_le_parabolic b.1) = 0 :=
    (Q.projection_kernel _).mpr hs.1
  rw [map_sub,Q.projection_levis,sub_eq_zero] at h₁
  exact Prod.ext h₁.symm (sub_eq_zero.mp hs.2).symm

end ParabolicFactors
end ClassicalFPP.SectionTen
