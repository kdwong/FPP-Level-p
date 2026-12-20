import ClassicalFPP.SectionFourCentralOrdinaryNestedRelativeData
import ClassicalFPP.SectionFourCentralOrdinaryRadicalIdentification
import ClassicalFPP.SectionFourOriginalRealConjugation

/-! The positive radicals of the two nested relative induction data as
actual intersections in the ambient complex symplectic Lie algebra. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "I" => centralOriginalInnerParabolic s hs hpos μ hμ hlen hform
local notation "U" => positiveRootSubalgebra (G).cartan (G).splitGrading
local notation "N" => centralOriginalCommonInnerRelativeData s hs hpos μ hμ hlen hform

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The radical of the actual inner ordinary parabolic is precisely
the intersection of the outer positive-root radical with the original
content Levi, as a subspace of the ambient Lie algebra. -/
theorem centralOriginalCommonInnerRadicalEmbedding_range :
    LinearMap.range ((R).l.incl.toLinearMap.comp (N).radicalEmbedding) =
      (U).toSubmodule ⊓ (R).l.toSubmodule := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    have hv : (N).radicalEmbedding v ∈ LinearMap.range (N).radicalEmbedding :=
      ⟨v, rfl⟩
    rw [(N).radical_range] at hv
    obtain ⟨y, hy, hval⟩ := hv
    change (centralOriginalInnerLeviProjection s hs hpos μ hμ hlen hform) y = 0 at hy
    have hzero :
        (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform)
          (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform y) = 0 := by
      have h :
          (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi)
            (centralOriginalInnerLeviProjection s hs hpos μ hμ hlen hform y) =
          (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform)
            (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform y) := rfl
      rw [hy] at h
      simpa using h.symm
    have hu :
        (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform y).val ∈ U :=
      (centralOriginalOrdinaryLeviProjection_kernel
        s hs hpos μ hμ hlen hform _).mp hzero
    constructor
    · have hx : ((R).l.incl ((N).radicalEmbedding v)) = y.val.val := by
        exact congrArg Subtype.val hval.symm
      change ((R).l.incl ((N).radicalEmbedding v)) ∈ U
      rw [hx]
      exact hu
    · exact ((N).radicalEmbedding v).property
  · intro hx
    obtain ⟨hu, hR⟩ := hx
    let y : I := ⟨⟨x, hR⟩,
      (centralOriginalOrdinaryRadical_le_parabolic
        s hs hpos μ hμ hlen hform) hu⟩
    have hOuter :
        (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform)
          (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform y) = 0 :=
      (centralOriginalOrdinaryLeviProjection_kernel
        s hs hpos μ hμ hlen hform _).mpr hu
    have hInner :
        (centralOriginalInnerLeviProjection s hs hpos μ hμ hlen hform) y = 0 := by
      apply Subtype.ext
      have h := centralOriginalInnerOuterProjection_compatible
        s hs hpos μ hμ hlen hform y
        (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform y) rfl
      rw [hOuter] at h
      simpa using h
    have hy : (y.val : (R).l) ∈ LinearMap.range (N).radicalEmbedding := by
      rw [(N).radical_range]
      exact ⟨y, hInner, rfl⟩
    obtain ⟨v, hv⟩ := hy
    refine ⟨v, ?_⟩
    change ((R).l.incl ((N).radicalEmbedding v)) = (R).l.incl y.val
    exact congrArg (R).l.incl hv

local notation "J" => centralOriginalCartanParabolic s hs hpos μ hμ hlen hform
local notation "M" => centralOriginalCommonCartanRelativeData s hs hpos μ hμ hlen hform

/-- The radical of the actual compact-Cartan parabolic is precisely
the intersection of the original theta-stable radical with the
ordinary Levi, as a subspace of the ambient Lie algebra. -/
theorem centralOriginalCommonCartanRadicalEmbedding_range :
    LinearMap.range ((G).levi.incl.toLinearMap.comp (M).radicalEmbedding) =
      (R).u.toSubmodule ⊓ (G).levi.toSubmodule := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    have hv : (M).radicalEmbedding v ∈ LinearMap.range (M).radicalEmbedding :=
      ⟨v, rfl⟩
    rw [(M).radical_range] at hv
    obtain ⟨y, hy, hval⟩ := hv
    change (centralOriginalCartanLeviProjection s hs hpos μ hμ hlen hform) y = 0 at hy
    have hzero :
        (R).projection
          (centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform y) = 0 := by
      have h :
          (LieSubalgebra.inclusion (G).cartan_le_levi)
            (centralOriginalCartanLeviProjection s hs hpos μ hμ hlen hform y) =
          (R).projection
            (centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform y) := rfl
      rw [hy] at h
      simpa using h.symm
    have hu :
        (centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform y).val ∈ (R).u :=
      ((R).projection_kernel _).mp hzero
    constructor
    · have hx : ((G).levi.incl ((M).radicalEmbedding v)) = y.val.val := by
        exact congrArg Subtype.val hval.symm
      change ((G).levi.incl ((M).radicalEmbedding v)) ∈ (R).u
      rw [hx]
      exact hu
    · exact ((M).radicalEmbedding v).property
  · intro hx
    obtain ⟨hu, hG⟩ := hx
    let y : J := ⟨⟨x, hG⟩, (R).radical_le_parabolic hu⟩
    have hOriginal :
        (R).projection
          (centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform y) = 0 :=
      ((R).projection_kernel _).mpr hu
    have hCartan :
        (centralOriginalCartanLeviProjection s hs hpos μ hμ hlen hform) y = 0 := by
      apply Subtype.ext
      have h := centralOriginalCartanProjection_compatible
        s hs hpos μ hμ hlen hform y
        (centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform y) rfl
      rw [hOriginal] at h
      simpa using h
    have hy : (y.val : (G).levi) ∈ LinearMap.range (M).radicalEmbedding := by
      rw [(M).radical_range]
      exact ⟨y, hCartan, rfl⟩
    obtain ⟨v, hv⟩ := hy
    refine ⟨v, ?_⟩
    change ((G).levi.incl ((M).radicalEmbedding v)) = (G).levi.incl y.val
    exact congrArg (G).levi.incl hv

/-- The actual inner ordinary radical is defined over the original
real symplectic Lie algebra. -/
theorem centralOriginalCommonInnerRadical_conjugation
    (x : g)
    (hx : x ∈ LinearMap.range
      ((R).l.incl.toLinearMap.comp (N).radicalEmbedding)) :
    complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) x ∈
      LinearMap.range ((R).l.incl.toLinearMap.comp (N).radicalEmbedding) := by
  rw [centralOriginalCommonInnerRadicalEmbedding_range] at hx ⊢
  refine ⟨centralOriginalOrdinaryRadical_conjugation
    s hs hpos μ hμ hlen hform x hx.1, ?_⟩
  change complexificationConjugation (LieAlgebra.Symplectic.sp (Fin n) ℝ) x ∈
    originalRotationLeviLie n (signedContent μ)
  exact originalRotationLeviLie_conjugation_mem n (signedContent μ) x hx.2

end ClassicalFPP.SectionFour
