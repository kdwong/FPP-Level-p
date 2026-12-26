import ClassicalFPP.OriginalCompactTypeCoinvariants
import ClassicalFPP.CompactQuotientHighestWeight

/-! The compact quotient for the symplectic Cartan pair. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification

local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "F" => originalNativeCompactLieEquiv (n + 1)

/-- Evaluation of an original compact weight on an original diagonal parameter. -/
theorem originalNativeCompactWeight_parameter (a : Fin (n + 1) → ℂ)
    (c : Fin (n + 1) → ℝ) :
    originalNativeCompactWeight (n + 1) a
      ⟨⟨originalNativeParameterElement (n + 1) c,
        originalNativeParameterElement_compact (n + 1) c⟩,
        originalNativeParameterElement_mem_compactCartan (n + 1) c⟩ =
      ∑ i, a i * (c i : ℂ) := by
  simp only [originalNativeCompactWeight, Module.Basis.constr_apply_fintype,
    originalNativeCompactCartanBasis]
  change (∑ i, ((F)
    ⟨originalNativeParameterElement (n + 1) c,
      originalNativeParameterElement_compact (n + 1) c⟩).diag i • a i) = _
  rw [originalNativeCompactLieEquiv_parameter]
  simp only [Matrix.diag_diagonal, smul_eq_mul, mul_comm]

/-- In the actual original symplectic quotient, the canonical image of an
original highest vector is nonzero and has the prescribed Levi highest weight. -/
theorem originalCompactType_nilradical_highest_of_parameter
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (Q : ProperThetaStableParabolic (P) B) (C : BottomLayerCartan (D) Q)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (c : Fin (n + 1) → ℝ) (hc : Antitone c)
    (hG : (Q.grading : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) =
      originalNativeParameterElement (n + 1) c)
    (ν : Fin (n + 1) → ℤ)
    (hδ : (D).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ)))) :
    let T := (P).compactTypeGKModule C.ambientPoints δ
    let OT := Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints T
    C.HasLeviHighestWeight
      (Q.compactOppositeNilradicalCoinvariantCoaction C.ambientPoints C.leviPoints OT)
      (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))) := by
  let T := (P).compactTypeGKModule C.ambientPoints δ
  letI : FiniteDimensional ℂ T.V := by
    change FiniteDimensional ℂ (Fin δ.dim → ℂ)
    infer_instance
  let ξ := originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))
  let z : ℂ := ∑ i, (ν i : ℂ) * (c i : ℂ)
  let G : (P).k := ⟨originalNativeParameterElement (n + 1) c,
    originalNativeParameterElement_compact (n + 1) c⟩
  have hCG : (C.compactGrading : (P).k) = G := by
    apply Subtype.ext
    exact ((C.include_eq C.compactGrading).symm.trans
      (congrArg Subtype.val C.grading_eq)).trans hG
  have hQG : Q.compactGradingElement = G := Subtype.ext hG
  have hz : ξ C.compactGrading = z := by
    have he : C.compactGrading =
        ⟨G, originalNativeParameterElement_mem_compactCartan (n + 1) c⟩ := Subtype.ext hCG
    exact (congrArg ξ he).trans (originalNativeCompactWeight_parameter n _ c)
  have hs := originalCompactType_diagonalGrading n C.ambientPoints δ
    C.ambientConnected ν hδ c hc
  let assertion (U : Module.End ℂ (Fin δ.dim → ℂ)) : Prop :=
    (⨆ t : ℂ, U.eigenspace t) = ⊤ ∧ ∀ t : ℂ, z.re < t.re → U.eigenspace t = ⊥
  have hd : assertion ((P).compactRationalAction δ.action G) := ⟨hs.1, hs.2.2⟩
  have he : T.action Q.compactGradingElement = (P).compactRationalAction δ.action G :=
    (congrArg (fun X : (P).k ↦ T.action X) hQG).trans rfl
  have hg : assertion (T.action Q.compactGradingElement) := (congrArg assertion he).mpr hd
  exact Q.compactType_nilradical_highest_of_grading C δ ξ hδ hg.1 fun t ht ↦
    hg.2 t ((congrArg (fun a : ℂ ↦ a.re < t.re) hz).mp ht)

end ClassicalFPP.SectionFour
