import AlgebraicFPP.UnitaryChainSigns
import AlgebraicFPP.OrthogonalGradeChains
import AlgebraicFPP.IntegralCoveredTransfer
import AlgebraicFPP.OrthogonalUnitaryWeights
import ClassicalFPP.SectionSevenPositive

/-! A common placement criterion for the integral and spin lattices.
The only shifts are differences of the two unitary weights. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFive
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3072

namespace ClassicalFPP.SectionSix

open SectionSeven

variable {a b ε δ p q : ℕ} {t z : ℝ} {α : Weight a} {β : Weight b}
  {v : FullIndex a b ε δ → ℝ}
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {X : HC.{0} ρP.pair}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)} {μ : CompactType A}
  {h23 : ABPTV.Theorem23Statement P}
  {A₁ g₁ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℂ g₁]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [M.Presentation]



namespace GradedRows

/-- Each occurring first-level shift has a bottom-layer realization
through the original covering Levi. -/
def Placed (R : GradedRows α β ε δ t z p q)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP.pair) (μ : CompactType A) (η : Dual ℂ D.h)
    (h23 : ABPTV.Theorem23Statement P) (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (F : UnitarySignatureContext M p q) : Prop :=
  CompactRealization F.conjugation ∧
  ∀ (u : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hτ : (d.lowestWeight.shift u i j).IsDominantIntegral),
    (F.compactType (d.lowestWeight.shift u i j) hτ).Occurs (F.representation d).coaction →
    SpinPosition D X μ η
      (orthogonalUnitaryWeight e R.top R.bottom (d.lowestWeight.shift u i j) -
        orthogonalUnitaryWeight e R.top R.bottom d.lowestWeight)
      h23 F.conjugation (F.representation d) (F.compactType d.lowestWeight hd.2.2.2.2.2.2)
      (F.compactType (d.lowestWeight.shift u i j) hτ)

variable {d : UnitaryBlockDatum p q} {r : ℝ} {hd : d.IsValid}
  {F : UnitarySignatureContext M p q}
  {H : (F.representation d).InvariantHermitianForm F.conjugation}

section
variable {R : GradedRows α β ε δ 0 z p q}

theorem Placed.integral_blocks (h : R.Placed e X μ (integralRows e α β) h23 d hd F)
    (hm : R.Matches d r) (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
    (hs : ∀ k, BlockSpectrum (integralContents α β ε δ) v (d.block k) (R.shift r))
    (hF : F.ChainSigns) (hH : F.Normalized d H)
    (i : Fin a ⊕ Fin b) (hi : planeGrade α β ε δ 0 i = z) :
    ∃ (T : PositiveChain α β ε δ v) (k : Fin T.d.length),
      integralContents α β ε δ (.inl i) = (T.d.block k).content - T.s ∧
      BlockSpectrum (integralContents α β ε δ) v (T.d.block k) T.s ∧
      T.Covered e X μ h23 := by
  let T := hm.integralChain hα hβ hz hd ⟨i,hi⟩ hs F hF H hH
  obtain ⟨k,hk⟩ := hm.cover hα hβ hz hd i hi
  refine ⟨T,k,hk.symm,hs k,h.1,?_⟩
  intro u l l' ht ho
  rw [← T.rows.unitary_shift e T.d.lowestWeight u l l']
  exact h.2 u l l' ht ho

end

section
variable {R : GradedRows α β ε δ (1 / 2) z p q}

theorem Placed.spin_blocks (h : R.Placed e X μ (spinRows e α β) h23 d hd F)
    (hm : R.Matches d r) (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
    (hs : ∀ k, BlockSpectrum (contents α β ε δ) v (d.block k) (R.shift r))
    (hF : F.ChainSigns) (hH : F.Normalized d H)
    (i : Fin a ⊕ Fin b) (hi : planeGrade α β ε δ (1 / 2) i = z) :
    ∃ (T : Chain α β ε δ v) (k : Fin T.d.length),
      contents α β ε δ (.inl i) = (T.d.block k).content - T.s ∧
      BlockSpectrum (contents α β ε δ) v (T.d.block k) T.s ∧
      T.Located e X μ h23 := by
  let T := hm.spinChain hα hβ hz hd ⟨i,hi⟩ hs F hF H hH
  obtain ⟨k,hk⟩ := hm.cover hα hβ hz hd i hi
  refine ⟨T,k,hk.symm,hs k,h.1,?_⟩
  intro u l l' ht ho
  rw [← T.rows.unitary_shift e T.d.lowestWeight u l l']
  exact h.2 u l l' ht ho

end

end GradedRows
end ClassicalFPP.SectionSix
