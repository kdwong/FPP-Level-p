import AlgebraicFPP.QuaternionicCompactRoots
import AlgebraicFPP.QuaternionicLists
import AlgebraicFPP.TypeACartan
import AlgebraicFPP.ImaginaryCompact
import AlgebraicFPP.CompactChamber

/-! Diagonal Cartan subalgebras of the quaternionic special linear group. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

theorem imaginary_diagonal (hD : D.HasKillingNorm) (r : Fin n → ℝ) :
    ∃ T : P.kReal, ((TypeC.diag C.q r : D.h) : P.k).val =
      Complex.I ⊗ₜ[ℝ] (T : g₀) := by
  let S := TypeC.diag C.q (fun i ↦ r i / 2)
  obtain ⟨Y,hY,hy⟩ := D.imaginary_projection hD S
  have he : Y = TypeC.diag C.q r := by
    apply C.q.injective
    funext i
    obtain ⟨α,_,hα⟩ := C.long_root i
    have hr := hy α
    have hi := Complex.conj_eq_iff_im.mp (D.imaginary_root_real α hY)
    let f : Module.Dual ℂ D.h := α.val.toLinear
    change (f Y).re = 2 * (f S).re at hr
    change (f Y).im = 0 at hi
    have hf : f = weight C.q (axis i + axis i) := hα
    simp only [hf,map_add,LinearMap.add_apply,C.axis_eval,S,TypeC.diag,
      LinearEquiv.apply_symm_apply,Complex.add_re,Complex.ofReal_re,
      Complex.add_im] at hr hi
    simp only [TypeC.diag,LinearEquiv.apply_symm_apply]
    exact Complex.ext (by rw [Complex.ofReal_re]; linarith)
      (by rw [Complex.ofReal_im]; linarith)
  rw [← he]
  exact imaginary_compact_of_involutions _ _
    ((cartan_compact_iff_complexTheta_fixed P _).mp Y.val.property) hY

def matrixRealization : MatrixRealization 𝔤 (J) :=
  ⟨C.phi,C.injective,C.units⟩

def embed (H : D.h) : C.matrixRealization.h :=
  ⟨H.val.val,C.matrixRealization.contains (C.diagonal H)⟩

theorem coordinates_inl (T : C.matrixRealization.h) (i : Fin n) (H : D.h) :
    (C.matrixRealization.coordinates T).e (.inl i) (C.embed H) = C.q H i := by
  change C.phi H.val.val (.inl i) (.inl i) = _
  rw [C.diagonal,Matrix.diagonal_apply_eq]
  rfl

theorem coordinates_inr (T : C.matrixRealization.h) (i : Fin n) (H : D.h) :
    (C.matrixRealization.coordinates T).e (.inr i) (C.embed H) = -C.q H i := by
  change C.phi H.val.val (.inr i) (.inr i) = _
  rw [C.diagonal,Matrix.diagonal_apply_eq]
  rfl

/-- The two halves of an imaginary compact diagonal have opposite entries. -/
theorem compact_diagonal (hD : D.HasKillingNorm) (T : C.matrixRealization.h)
    (z : (J) → ℝ) (hz : ∀ i, z (.inr i) = -z (.inl i)) :
    ∃ (H : (C.matrixRealization.positive T).h) (X : P.kReal),
      H.val = Complex.I ⊗ₜ[ℝ] (X : g₀) ∧
      ∀ j, (C.matrixRealization.coordinates T).e j H = (z j : ℂ) := by
  let r : Fin n → ℝ := fun i ↦ z (.inl i)
  obtain ⟨X,hX⟩ := C.imaginary_diagonal hD r
  refine ⟨C.embed (TypeC.diag C.q r),X,hX,?_⟩
  rintro (i|i)
  · rw [C.coordinates_inl]
    simp [TypeC.diag,r]
  · rw [C.coordinates_inr,hz]
    simp [TypeC.diag,r]

def grading (μ : Fin n → ℕ) : C.matrixRealization.h :=
  C.embed (TypeC.diag C.q (fun i ↦ quaternionicGrading μ (.inl i)))

theorem grading_entry (μ : Fin n → ℕ) (j : J) :
    (C.matrixRealization.coordinates (C.grading μ)).e j (C.grading μ) =
      (quaternionicGrading μ j : ℂ) := by
  cases j with
  | inl i =>
    unfold grading
    rw [C.coordinates_inl]
    simp [TypeC.diag]
  | inr i =>
    unfold grading
    rw [C.coordinates_inr]
    simp [TypeC.diag,quaternionicGrading,apply_ite Complex.ofReal] <;> split_ifs <;> simp

end Matrices
end TypeC
end ClassicalFPP.SectionNine
