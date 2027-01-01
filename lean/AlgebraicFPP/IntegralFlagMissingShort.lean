import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalMissingShort
import AlgebraicFPP.IntegralFlagFrame
import AlgebraicFPP.IntegralFlagSplitOrder
import AlgebraicFPP.IntegralFlagCentre

/-! When the two rows have equal dimension, the block ordering has no one-axis restricted root. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
open SectionSeven SectionSeven.SignedOrder
namespace OrthogonalAxes

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)
local notation "J₀" => signatureRealTensor P hθ f.rectangle
local notation "u₀" => firstAxes R.c R.d


variable (M : LineAxes P hθ f) (hf : 0 < R.f)


local notation "Ix" => Fin R.blockNumber ⊕ Fin R.blockNumber
local notation "ax" => (Sum.elim id id : Ix → Fin R.blockNumber)
local notation "M₀" => (M.blocks hf).F
variable {P hθ f}

theorem LineAxes.blocks_missing_short (hd : R.d = 0) {u v : Grade R.blockNumber} {i j : Ix}
    (hw : Adjacent u v) (hs : Crosses u v i j) (hj : ax i = ax j)
    (η : Dual ℂ (Fin R.blockNumber → ℂ)) :
    (M₀).BlockCone (R := R) η v u := by
  have hb := block_bijective R hd
  let e := Equiv.ofBijective R.blockAt hb
  let T : PairedLines (Fin R.blockNumber) (Idx) :=
    ⟨⟨fun l ↦ f.axis (.inl ((u₀) (e.symm l))),
      fun l t h ↦ e.symm.injective ((u₀).injective (Sum.inl.inj (f.axis.injective h)))⟩,
     ⟨fun l ↦ f.axis (.inr (e.symm l)),fun _ _ h ↦ e.symm.injective (Sum.inr.inj (f.axis.injective h))⟩,
     fun _ _ h ↦ by cases f.axis.injective h⟩
  have full (t : Idx) : ∃ l, t = T.u l ∨ t = T.v l := by
    obtain ⟨l,rfl⟩ := f.axis.surjective t
    rcases l with l|l
    · have he : Function.Bijective (u₀) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨(u₀).injective,by simp [hd]⟩
      obtain ⟨o,rfl⟩ := he.2 l
      obtain ⟨l,rfl⟩ := e.symm.surjective o
      exact ⟨l,Or.inl rfl⟩
    · obtain ⟨l,rfl⟩ := e.symm.surjective l
      exact ⟨l,Or.inr rfl⟩
  have hR (l : Fin R.blockNumber) : (M₀).L ((M₀).axis l) = T.axis l := by
    obtain ⟨k,rfl⟩ := e.surjective l
    change M.F.L ((M.F.grouped R.blockAt).axis (R.blockAt k)) = _
    rw [grouped_equiv M.F R.blockAt hb, M.matrix, M.axes]
    simp only [T,PairedLines.axis,Function.Embedding.coeFn_mk,e.symm_apply_apply]
    exact signatureFrame_entry P hθ f ((u₀) k) k
  have hr : Adjacent v u := fun p q r s h₁ h₂ k ↦ by
    exact or_comm.trans ((hw q p s r ⟨h₁.2,h₁.1⟩ ⟨h₂.2,h₂.1⟩ k).trans or_comm)
  intro β hβ hv hu
  exact ((M₀).no_short T full M.diagonal hR hr (p := j) (q := i) ⟨hs.2,hs.1⟩ hj.symm hβ hv hu).elim

#print axioms LineAxes.blocks_missing_short
end OrthogonalAxes
end ClassicalFPP.OrdinaryGrading
