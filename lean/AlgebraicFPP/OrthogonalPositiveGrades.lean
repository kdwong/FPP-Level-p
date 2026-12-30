import AlgebraicFPP.OrthogonalRealizedComponent
import AlgebraicFPP.IntegralBlockFactors
import AlgebraicFPP.SpinBlockFactors

/-! The positive blocks in each orthogonal lattice are obtained by
restricting once to each nonempty positive grade. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFive
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3072

namespace ClassicalFPP.SectionSix

open SectionSeven SectionFour

variable {a b ε δ p q : ℕ} {t z : ℝ} {α : Weight a} {β : Weight b}
  {v : FullIndex a b ε δ → ℝ}
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P} {X : HC.{0} ρP.pair}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)} {μ : CompactType A}
  {h23 : ABPTV.Theorem23Statement P}

def RealizedGrades (α : Weight a) (β : Weight b) (ε δ : ℕ) (t : ℝ)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP.pair) (μ : CompactType A) (η : Dual ℂ D.h)
    (h23 : ABPTV.Theorem23Statement P) (v : FullIndex a b ε δ → ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → (∃ i, planeGrade α β ε δ t i = z) →
    ∃ (A₁ g₁ : Type) (_ : CommRing A₁) (_ : HopfAlgebra ℝ A₁)
      (_ : LieRing g₁) (_ : LieAlgebra ℂ g₁) (M : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁)
      (_ : M.Presentation),
      (GradedRows.atGrade α β ε δ t z).Realized e X μ η h23 M v

theorem RealizedGrades.integral
    (h : RealizedGrades α β ε δ 0 e X μ (integralRows e α β) h23 v)
    (hα : Antitone α) (hβ : Antitone β) :
    SectionSix.PositiveBlockFactors e X μ h23 α β ε δ v := by
  rintro (i|k) hi
  · have hg : 0 < planeGrade α β ε δ 0 i :=
      (contentChainGrading_pos_iff (compactPlaneContent α β ε δ 0) i).mpr hi
    obtain ⟨A₁,g₁,c,hA,l,m,M,ρ,hM⟩ := h _ hg ⟨i,rfl⟩
    exact hM.integral_blocks hα hβ hg i rfl
  exact (lt_irrefl (0 : ℝ) hi).elim

theorem RealizedGrades.spin
    (h : RealizedGrades α β ε δ (1 / 2) e X μ (spinRows e α β) h23 v)
    (hα : Antitone α) (hβ : Antitone β) :
    SectionSeven.PositiveBlockFactors e X μ h23 α β ε δ v := by
  rintro (i|k) hi
  · have hg : 0 < planeGrade α β ε δ (1 / 2) i :=
      (contentChainGrading_pos_iff (compactPlaneContent α β ε δ (1 / 2)) i).mpr hi
    obtain ⟨A₁,g₁,c,hA,l,m,M,ρ,hM⟩ := h _ hg ⟨i,rfl⟩
    exact hM.spin_blocks hα hβ hg i rfl
  exact (lt_irrefl (0 : ℝ) hi).elim

end ClassicalFPP.SectionSix
