import ClassicalFPP.SectionFourCentralLinearLeviCoordinates
import ClassicalFPP.SectionFourCentralCompensatedFine

/-! The compact Harish--Chandra parameter of the actual linear Levi. -/

noncomputable section

open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem plane_eq_smul_H_of_commutes (X : planeLie) (hX : ⁅planeH, X⁆ = 0) :
    X = planeIsotropicLieMatrix X 0 0 • planeH := by
  have hmem : X ∈ plane_sl2.toLieSubalgebra ℂ := by rw [plane_sl2_spans]; trivial
  obtain ⟨a, b, c, he⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hmem
  rw [plane_sl2.lie_e_f] at he
  have hi := congrArg planeIsotropicLieMatrix he
  rw [map_add, map_add, map_smul, map_smul, map_smul,
    planeIsotropicLieMatrix_E, planeIsotropicLieMatrix_F, planeIsotropicLieMatrix_H] at hi
  rw [he, lie_add, lie_add, lie_smul, lie_smul, lie_smul,
    plane_sl2.lie_h_e_smul ℂ, plane_sl2.lie_h_f_nsmul, lie_self,
    smul_zero, add_zero] at hX
  have hz := congrArg planeIsotropicLieMatrix hX
  simp only [map_add, map_smul, map_neg, map_nsmul, map_zero,
    planeIsotropicLieMatrix_E, planeIsotropicLieMatrix_F] at hz
  have ha := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hz
  have hb := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hz
  have ha0 : a = 0 := by simp at ha; exact ha
  have hb0 : b = 0 := by simp at hb; exact hb
  have hc : planeIsotropicLieMatrix X 0 0 = c := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hi
  rw [hc, he, ha0, hb0, zero_smul, zero_smul, zero_add, zero_add]


variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "Fib" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos mu hmu hlen hform
local notation "J" => centralOriginalInductionGeometry s hs hpos mu hmu hlen hform
local notation "C" => centralLinearLeviCoordinates s hs hpos mu hmu hlen hform

theorem centralLinearLevi_plane_apply (q : LinearLeviPlaneIndices (Fib)) (X : (G).levi) :
    LinearLeviCoordinates.plane (Fib) (P) (C) q X =
      centralOrdinaryDerivedPlaneProjection s hs q.val
        ((centralLinearLevi_plane_iff s hs q.val).mp q.property) ((E).symm X) := rfl

/-- The actual Cartan parameter is the sum of the positive rank-one
parameters, each with value one on its paired circle. -/
theorem centralLinearLevi_parameter (H : (G).cartan) :
    (G).lambda H = ∑ q : LinearLeviPlaneIndices (Fib),
      LinearLeviCoordinates.compactParameter (Fib) (P) (C) q
        (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H) := by
  rw [centralOriginal_lambda_eq_rhoM s hs hpos mu hmu hlen hform,
    centralOriginal_rhoM_plane_formula]
  let e : centralPairedFiberIndices n s ≃ LinearLeviPlaneIndices (Fib) :=
    (Equiv.subtypeEquivRight (fun q ↦ centralLinearLevi_plane_iff s hs q)).symm
  apply Fintype.sum_equiv e
  intro q
  have hlift : ((J).cartanLift H).val =
      LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H :=
    Subtype.ext ((J).cartanLift_include H)
  change planeIsotropicLieMatrix (centralOrdinaryDerivedPlaneProjection s hs q.val q.property
    ((E).symm ((J).cartanLift H).val)) 0 0 = _
  rw [hlift]
  rfl

/-- On each paired plane the traceless projection of the common Cartan
is the prescribed compact parameter times the plane generator. -/
theorem centralLinearLevi_cartan_smul_H
    (H : (G).cartan) (q : LinearLeviPlaneIndices (Fib)) :
    let Y := LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H
    LinearLeviCoordinates.plane (Fib) (P) (C) q Y =
      LinearLeviCoordinates.compactParameter (Fib) (P) (C) q Y • planeH := by
  let hq := (centralLinearLevi_plane_iff s hs q.val).mp q.property
  let a := centralSplitAxisRepresentative s q.val
  let Hq := centralOriginalPairedCartan s hs hpos mu hmu hlen hform a hq
  let p := (LinearLeviCoordinates.plane (Fib) (P) (C) q).comp
    (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi)
  have hp : p Hq = planeH := by
    have hZ : (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi Hq).val =
        originalNativeParameterElement n (centralCircleCoordinates a) := by
      change ((centralPairedCartanDirection a).val :
        ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) = _
      rw [centralPairedCartanDirection_parameter]
    have h := centralOrdinaryDerivedPlaneProjection_parameter s hs
      (centralCircleCoordinates a) (centralCircleCoordinates_paired s hs a hq)
      (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi Hq)
      hZ q.val hq
    have hne : a ≠ a.rev := by
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_rev] at hv
      have ha : a.val < s := hq
      omega
    have hc : centralCircleCoordinates a a = 1 := by
      simp [centralCircleCoordinates, hne, Ne.symm hne]
    rw [hc, Complex.ofReal_one, one_smul] at h
    exact h
  apply plane_eq_smul_H_of_commutes
  change ⁅planeH, p H⁆ = 0
  rw [← hp, ← p.map_lie]
  have hz : ⁅Hq, H⁆ = 0 := trivial_lie_zero (G).cartan (G).cartan Hq H
  rw [hz, map_zero]

/-- The same Cartan acts diagonally on the two isotropic axes of
each paired plane. -/
theorem centralLinearLevi_cartan_diagonal
    (H : (G).cartan) (q : LinearLeviPlaneIndices (Fib)) :
    let X := planeIsotropicLieMatrix
      (LinearLeviCoordinates.plane (Fib) (P) (C) q
        (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H))
    X 0 1 = 0 ∧ X 1 0 = 0 := by
  dsimp only
  rw [centralLinearLevi_cartan_smul_H s hs hpos mu hmu hlen hform H q,
    map_smul, planeIsotropicLieMatrix_H]
  simp

end ClassicalFPP.SectionFour
