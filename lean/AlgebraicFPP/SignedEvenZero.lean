import SharedGK.Modules.Basic
import AlgebraicFPP.LeviEvenZero
import AlgebraicFPP.AmbientEvenZero
import AlgebraicFPP.CoordinateVanishing

/-! Vanishing on the indicated zero summand is independent of
the orientations of the compact planes. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "basis₁" => signatureOriginalFullCartanDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P hθ D Q C hD


open OrthogonalReflection
variable (s : PlaneSigns a b ε δ) {α : Weight a} {β : Weight b}
local notation "e₀" => s.basis (basis₀)
local notation "e₁" => s.fullBasis (basis₁)
local notation "top₀" => rowContent α β ε δ 0
local notation "bot₀" => rowContent β α δ ε 0
local notation "c" => integralContents α β ε δ

variable [IsEmpty (Fin ε)] [IsEmpty (Fin δ)]

theorem signed_even_zero (σ : ℝ) (hl : Larger σ (top₀) (bot₀))
    (hz : ∀ p : Fin a ⊕ Fin b, σ * planeSign p = 1 → (c) (.inl p) = 0 →
      (e₀).repr (integralRows (e₀) α β) p = 0) :
    CoordinateVanishing C (e₁) α β (integralRows (e₀) α β) := by
  have hw (p : Fin a ⊕ Fin b) (hp : σ * planeSign p = 1) (hc : (c) (.inl p) = 0) :
      (basis₀).repr (integralRows (e₀) α β) p = 0 := by
    have h := hz p hp hc
    rw [s.repr,Units.smul_def,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Units.ne_zero _)
  constructor
  · intro hzero Y τ ho hτ x hχ
    have hlarge : Larger σ (fun _ : Fin a ↦ 0) (fun _ : Fin b ↦ 0) := by
      apply Larger.congr (I := Fin a) (K := Fin b) (σ := σ) (a := top₀) (b := bot₀) hl
      · intro i
        exact iff_of_true (hzero (.inl (.inl i))) rfl
      intro i
      exact iff_of_true (hzero (.inl (.inr i))) rfl
    obtain ⟨i,hi⟩ := ambient_even_zero (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD σ
      hlarge Y τ ho _ hτ (fun p hp ↦ hw p hp (hzero _)) x hχ
    exact ⟨i,s.full_zero (basis₁) hi⟩
  intro Y Z h23 he hg
  let t := Sum.elim (top₀) (bot₀)
  let r := flipBy s.flip t
  have hr (p : Fin a ⊕ Fin b) : r p = 0 ↔ (c) (.inl p) = 0 := by
    change flipBy s.flip t p = 0 ↔ t p = 0
    cases hf : s.flip p <;> simp [flipBy,hf]
  have hlarge : Larger σ (fun i ↦ r (.inl i)) (fun k ↦ r (.inr k)) :=
    Larger.congr (I := Fin a) (K := Fin b) (σ := σ) (a := top₀) (b := bot₀) hl (fun i ↦ (hr (.inl i)).symm)
      (fun k ↦ (hr (.inr k)).symm)
  have hc (p : Fin a ⊕ Fin b) : ((e₀) p C.compactGrading).re = t p := by
    have h := hg (.inl p)
    rw [← C.grading_eq] at h
    exact (congrArg Complex.re (s.full_restrict (basis₁) (basis₀) C.includeCompact p
      (signature_full_dualBasis_restrict_plane (Fin ε) (Fin a) (Fin δ) (Fin b)
        P hθ D Q C hD p) C.compactGrading)).symm.trans h
  obtain ⟨i,hi,hρ⟩ := levi_even_zero (Fin ε) (Fin a) (Fin δ) (Fin b) P hθ D Q C hD σ
    r hlarge (s.grading (basis₀) _ t hc) Z h23
    (fun p hp h ↦ by rw [he]; exact hw p hp ((hr _).mp h))
  exact ⟨i,s.full_zero (basis₁) hi,s.full_zero (basis₁) hρ⟩

end ClassicalFPP.SectionSix
