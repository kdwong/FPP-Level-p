import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRealFrame
import AlgebraicFPP.SignatureTensorCentralizer
import AlgebraicFPP.RegularSplitChamber
import AlgebraicFPP.PairedCovectorReal

/-! The real split chamber on the two rows in Proposition 7.2. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

open Module SectionSeven.Axes OrdinaryGrading
variable {E I F K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)

local notation "L₁" => CompactRowIndex E I
local notation "L₂" => CompactRowIndex F K
local notation "g₀" => SignatureRealLieAlgebra E I F K
local notation "Φ" => signatureComplexificationEquiv E I F K

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {c d : ℕ}

section Regular
variable (y : Fin c → ℝ)
local notation "x₀" => fun i : Fin c ↦ (y i : ℂ)
local notation "V₀" => pairedElement (firstAxes c d) (x₀)
local notation "H₀" e:max => (signatureRealTensor P hθ e (V₀)).val

theorem real_tensor_frame_centralizer (hy₀ : ∀ i, 0 < y i)
    (hi : Function.Injective y) (hd : d ≤ 1) (f : RealFrame L₁ L₂ (c+d) c) :
    ∀ Z : P.k, ⁅H₀ f.rectangle,Z.val⁆ = 0 → Z.val = 0 := by
  have hy (i : Fin c) : (x₀) i ≠ 0 := Complex.ofReal_ne_zero.mpr (hy₀ i).ne'
  have hs : Function.Injective fun i ↦ (x₀) i * (x₀) i := by
    intro i j he
    change (y i : ℂ) * (y i : ℂ) = (y j : ℂ) * (y j : ℂ) at he
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_inj] at he
    have hp : y i + y j ≠ 0 := (add_pos (hy₀ i) (hy₀ j)).ne'
    have hu : (y i - y j) * (y i + y j) = 0 := by
      linear_combination he
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hp)
    exact hi hh
  cases f with
  | first u v => exact firstTensor_regular P hθ (x₀) hd hy hs u v
  | second u v => exact secondTensor_regular P hθ (x₀) hd hy hs u v

theorem real_tensor_frame_chamber_of_order (hy₀ : ∀ i, 0 < y i)
    (hi : Function.Injective y) (hd : d ≤ 1) (f : RealFrame L₁ L₂ (c+d) c) :
    complexificationConjugation (g₀) (H₀ f.rectangle) = H₀ f.rectangle ∧
    complexificationLieEquiv P.theta (H₀ f.rectangle) = -(H₀ f.rectangle) ∧
    ∃ D : PositiveCartan (ℂ ⊗[ℝ] g₀), D.positiveElement.val = H₀ f.rectangle := by
  have hz := real_tensor_frame_centralizer P hθ y hy₀ hi hd f
  have hr : complexificationConjugation (g₀) (H₀ f.rectangle) = H₀ f.rectangle :=
    pairedElement_real (signatureRealTensor P hθ f.rectangle) (firstAxes c d)
      (signatureRealTensor_real P hθ f.rectangle) y
  have hp : complexificationLieEquiv P.theta (H₀ f.rectangle) = -(H₀ f.rectangle) :=
    (cartan_noncompact_iff_complexTheta_neg (P := P) _).mp
      (signatureRealTensor P hθ f.rectangle (V₀)).property
  exact ⟨hr,hp,regularSplitChamber P (H₀ f.rectangle) hr hp hz,rfl⟩

end Regular

local notation "Y₀" => fun i : Fin c ↦ ((i.val : ℝ) + 1 : ℝ)
local notation "x₀" => fun i : Fin c ↦ ((Y₀) i : ℂ)
local notation "V₀" => pairedElement (firstAxes c d) (x₀)
local notation "H₀" e:max => (signatureRealTensor P hθ e (V₀)).val

theorem real_tensor_frame_chamber (hd : d ≤ 1) (f : RealFrame L₁ L₂ (c+d) c) :
    complexificationConjugation (g₀) (H₀ f.rectangle) = H₀ f.rectangle ∧
    complexificationLieEquiv P.theta (H₀ f.rectangle) = -(H₀ f.rectangle) ∧
    ∃ D : PositiveCartan (ℂ ⊗[ℝ] g₀), D.positiveElement.val = H₀ f.rectangle := by
  refine real_tensor_frame_chamber_of_order P hθ (Y₀) (fun _ ↦ by positivity) ?_ hd f
  intro i j h
  exact Fin.ext (by exact_mod_cast add_right_cancel h)

/-- In either orientation the tensor with coefficients $1,\ldots,c$
is a regular split grading element and determines a positive Cartan. -/
theorem exists_real_tensor_chamber (hd : d ≤ 1)
    (hsize : (Fintype.card L₁ = c + d ∧ Fintype.card L₂ = c) ∨
      (Fintype.card L₂ = c + d ∧ Fintype.card L₁ = c)) :
    ∃ e : Fin (c+d) × Fin c ≃ L₁ × L₂,
      complexificationConjugation (g₀) (H₀ e) = H₀ e ∧
      complexificationLieEquiv P.theta (H₀ e) = -(H₀ e) ∧
      ∃ D : PositiveCartan (ℂ ⊗[ℝ] g₀), D.positiveElement.val = H₀ e := by
  have hu : Nonempty (RealFrame L₁ L₂ (c+d) c) := by
    rcases hsize with ⟨hl,hr⟩ | ⟨hr,hl⟩
    · exact ⟨.first (Fintype.equivFinOfCardEq hl).symm (Fintype.equivFinOfCardEq hr).symm⟩
    · exact ⟨.second (Fintype.equivFinOfCardEq hr).symm (Fintype.equivFinOfCardEq hl).symm⟩
  obtain ⟨f⟩ := hu
  exact ⟨f.rectangle,real_tensor_frame_chamber P hθ hd f⟩

end ClassicalFPP.SectionSix
