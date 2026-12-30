import AlgebraicFPP.UnitaryChainSigns
import AlgebraicFPP.OrthogonalGradeSpectrum
import AlgebraicFPP.OrthogonalComponentPlacement

/-! Unitary constituents and spectra for both lattices. -/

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

/-- The same normalized unitary family accounts for the projected
lowest compact type, the infinitesimal character and all first-level shifts. -/
def Realized (R : GradedRows α β ε δ t z p q)
    (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP.pair) (μ : CompactType A) (η : Dual ℂ D.h)
    (h23 : ABPTV.Theorem23Statement P) (M : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁)
    [M.Presentation] (v : FullIndex a b ε δ → ℝ) : Prop :=
  ∃ (r : ℝ) (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (F : UnitarySignatureContext M p q), R.Matches d r ∧
    (∀ k, BlockSpectrum (fullPlaneContent α β ε δ t) v (d.block k) (R.shift r)) ∧
    F.ChainSigns ∧ (∃ H, F.Normalized d H) ∧ R.Placed e X μ η h23 d hd F

section
variable {R : GradedRows α β ε δ 0 z p q}

theorem Realized.integral_blocks (h : R.Realized e X μ (integralRows e α β) h23 M v)
    (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
    (i : Fin a ⊕ Fin b) (hi : planeGrade α β ε δ 0 i = z) :
    ∃ (T : PositiveChain α β ε δ v) (k : Fin T.d.length),
      integralContents α β ε δ (.inl i) = (T.d.block k).content - T.s ∧
      BlockSpectrum (integralContents α β ε δ) v (T.d.block k) T.s ∧
      T.Covered e X μ h23 := by
  obtain ⟨r,d,hd,F,hm,hs,hF,⟨H,hH⟩,hp⟩ := h
  exact hp.integral_blocks hm hα hβ hz hs hF hH i hi

end

section
variable {R : GradedRows α β ε δ (1 / 2) z p q}

theorem Realized.spin_blocks (h : R.Realized e X μ (spinRows e α β) h23 M v)
    (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
    (i : Fin a ⊕ Fin b) (hi : planeGrade α β ε δ (1 / 2) i = z) :
    ∃ (T : Chain α β ε δ v) (k : Fin T.d.length),
      contents α β ε δ (.inl i) = (T.d.block k).content - T.s ∧
      BlockSpectrum (contents α β ε δ) v (T.d.block k) T.s ∧
      T.Located e X μ h23 := by
  obtain ⟨r,d,hd,F,hm,hs,hF,⟨H,hH⟩,hp⟩ := h
  exact hp.spin_blocks hm hα hβ hz hs hF hH i hi

end

end GradedRows
end ClassicalFPP.SectionSix
