import AlgebraicFPP.OrientedRectangle
import ClassicalFPP.SectionSevenResidualShift

/-! The trace of the noncompact nilradical in oriented
orthogonal coordinates. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)
local notation "L" => compactRowWeight (Fin ε) (Fin a)
local notation "R" => compactRowWeight (Fin δ) (Fin b)
local notation "Idx" => Fin a ⊕ Fin b

def orientedElement (x : Idx → ℝ) : D.h :=
  (coords).symm (fun i ↦ (flipBy s.flip x i : ℂ))

local notation "T" => orientedElement P hθ D hD s

private theorem repr_of_element {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] (e : Basis I ℂ (Dual ℂ V))
    (u : (I → ℝ) → V) (hu : ∀ x i, e i (u x) = (x i : ℂ))
    (ν : Dual ℂ V) (i : I) :
    e.repr ν i = ν (u (Pi.single i 1)) := by
  conv => rhs; lhs; rw [← e.sum_repr ν]
  rw [LinearMap.sum_apply,Finset.sum_eq_single i]
  · rw [LinearMap.smul_apply,hu,Pi.single_eq_same,Complex.ofReal_one,
      smul_eq_mul,mul_one]
  · intro j _ hji
    rw [LinearMap.smul_apply,hu,Pi.single_eq_of_ne hji,
      Complex.ofReal_zero,smul_zero]
  simp

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
    [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] in
theorem orientedElement_apply (x : Idx → ℝ) (i : Idx) :
    (e₀) i (T x) = (x i : ℂ) := by
  rw [s.apply,signatureChosenCompactDualBasis_apply]
  change s.units i • ((coords) ((coords).symm (fun j ↦ (flipBy s.flip x j : ℂ))) i) = _
  rw [LinearEquiv.apply_symm_apply]
  cases i with
  | inl j => cases h : s.top.flip j <;>
      simp [PlaneSigns.units,PlaneSigns.flip,flipBy,RowSigns.unit,h,Units.smul_def]
  | inr j => cases h : s.bottom.flip j <;>
      simp [PlaneSigns.units,PlaneSigns.flip,flipBy,RowSigns.unit,h,Units.smul_def]

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
    [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))] in
theorem orientedElement_coordinate (ν : Dual ℂ D.h) (i : Idx) :
    (e₀).repr ν i = ν (T (Pi.single i 1)) := 
  repr_of_element (e₀) (T) (orientedElement_apply P hθ D hD s) ν i

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem oriented_grading_coordinates (x : Idx → ℝ)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = x i) :
    (Q.grading : 𝔤) =
      Complex.I ⊗ₜ[ℝ] signatureRotation (Fin ε) (Fin a) (Fin δ) (Fin b)
        (fun i ↦ flipBy s.flip x (.inl i)) (fun j ↦ flipBy s.flip x (.inr j)) := by
  have h : T x = C.compactGrading := by
    apply (coords).injective
    rw [orientedElement,LinearEquiv.apply_symm_apply]
    funext i
    have hi := s.grading (basis₀) C.compactGrading x hg i
    rw [signatureChosenCompactDualBasis_apply] at hi
    exact Complex.ext hi.symm (compact_grading_real (Fin ε) (Fin a) (Fin δ) (Fin b)
      P D hθ hD Q C i).symm
  rw [← C.grading_eq,C.include_eq,← h]
  exact signature_compact_real_coordinates_ambient (Fin ε) (Fin a) (Fin δ) (Fin b)
    P hθ D hD (flipBy s.flip x)

omit [Subsingleton (Fin ε)] [Subsingleton (Fin δ)] in
theorem oriented_trace (x : Fin a → ℝ) (y : Fin b → ℝ)
    (hg : ∀ i, ((e₀) i C.compactGrading).re = Sum.elim x y i)
    (x' : Fin a → ℝ) (y' : Fin b → ℝ) :
    C.noncompactShift (T (Sum.elim x' y')) =
      ∑ p : NoncompactPositiveRectangle (L x) (R y),
        ((L x' p.val.1 : ℂ) - (R y' p.val.2 : ℂ)) := by
  have h := oriented_grading_coordinates P hθ D Q C hD s (Sum.elim x y) hg
  exact (signature_bottomLayer_shift_trace_rectangle (Fin ε) (Fin a) (Fin δ) (Fin b)
    Q C hθ (flipBy s.top.flip x) (flipBy s.bottom.flip y) h _
    (flipBy s.top.flip x') (flipBy s.bottom.flip y')
    (signature_compact_real_coordinates_ambient (Fin ε) (Fin a) (Fin δ) (Fin b)
      P hθ D hD (flipBy s.flip (Sum.elim x' y')))).trans
    (s.trace_rectangle x x' y y')

end ClassicalFPP.SectionSix
