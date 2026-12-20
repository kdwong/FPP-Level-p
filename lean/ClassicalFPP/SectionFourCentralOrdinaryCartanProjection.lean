import ClassicalFPP.SectionFourCentralOrdinaryInnerProjection

/-! The original theta-stable Levi retraction on the ordinary Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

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
local notation "Q" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)

/-- The actual compact-Cartan parabolic inside the ordinary Levi. -/
def centralOriginalCartanParabolic : LieSubalgebra ℂ (G).levi :=
  (Q).q.comap (G).levi.incl

/-- Inclusion of the compact-Cartan parabolic into the original
theta-stable parabolic. -/
def centralOriginalCartanToOriginal :
    centralOriginalCartanParabolic s hs hpos μ hμ hlen hform →ₗ⁅ℂ⁆ (Q).q where
  toFun X := ⟨X.val.val, X.property⟩
  map_add' X Y := by apply Subtype.ext; rfl
  map_smul' a X := by apply Subtype.ext; rfl
  map_lie' := by
    intro X Y
    apply Subtype.ext
    rfl

/-- The original theta-stable Levi retraction preserves the centralizer
of the real split element on the intersection of the two parabolics. -/
theorem centralOriginalProjection_preserves_ordinaryLevi
    (X : (Q).q) (hX : X.val ∈ (G).levi) :
    (((Q).projection X : (Q).l) : g) ∈ (G).levi := by
  let Y : g := ((G).splitGrading : g)
  let yL : (Q).l := ⟨Y, (G).split_in_levi⟩
  let yQ : (Q).q := LieSubalgebra.inclusion (Q).levi_le_parabolic yL
  have hy : (Q).projection yQ = yL := (Q).projection_levis yL
  have hYX : ⁅Y, X.val⁆ = 0 := hX
  have hbr : ⁅yQ, X⁆ = 0 := by
    apply Subtype.ext
    exact hYX
  have hcomm : ⁅yL, (Q).projection X⁆ = 0 := by
    calc
      ⁅yL, (Q).projection X⁆ = ⁅(Q).projection yQ, (Q).projection X⁆ := by rw [hy]
      _ = (Q).projection ⁅yQ, X⁆ := (LieHom.map_lie (Q).projection yQ X).symm
      _ = 0 := by rw [hbr, map_zero]
  exact congrArg (fun Z : (Q).l ↦ (Z : g)) hcomm

/-- The original Levi retraction on the compact-Cartan parabolic takes
values in the actual common Cartan. -/
def centralOriginalCartanLeviProjection :
    centralOriginalCartanParabolic s hs hpos μ hμ hlen hform →ₗ⁅ℂ⁆ (G).cartan where
  toFun X := by
    let i := centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform
    have hXL : (i X).val ∈ (G).levi := by
      change X.val.val ∈ (G).levi
      exact X.val.property
    have hG : (((Q).projection (i X) : (Q).l) : g) ∈ (G).levi :=
      centralOriginalProjection_preserves_ordinaryLevi s hs hpos μ hμ hlen hform
        (i X) hXL
    have hH : (((Q).projection (i X) : (Q).l) : g) ∈ (G).cartan := by
      rw [(G).cartan_eq]
      exact ⟨((Q).projection (i X)).property, hG⟩
    exact ⟨(((Q).projection (i X) : (Q).l) : g), hH⟩
  map_add' X Y := by
    apply Subtype.ext
    let i := centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform
    change (((Q).projection (i (X + Y)) : (Q).l) : g) =
      (((Q).projection (i X) : (Q).l) : g) +
        (((Q).projection (i Y) : (Q).l) : g)
    rw [map_add i, map_add (Q).projection]
    rfl
  map_smul' a X := by
    apply Subtype.ext
    let i := centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform
    change (((Q).projection (i (a • X)) : (Q).l) : g) =
      a • (((Q).projection (i X) : (Q).l) : g)
    rw [map_smul i, map_smul (Q).projection]
    rfl
  map_lie' := by
    intro X Y
    apply Subtype.ext
    have h := LieHom.map_lie (Q).projection
      (centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform X)
      (centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform Y)
    exact congrArg (fun Z : (Q).l ↦ (Z : g)) h

/-- Inclusion of the common Cartan into the parabolic in the ordinary Levi. -/
def centralOriginalCartanLift :
    (G).cartan →ₗ⁅ℂ⁆ centralOriginalCartanParabolic s hs hpos μ hμ hlen hform where
  toFun H := by
    have hL : H.val ∈ (G).levi := (G).cartan_le_ordinaryLevi H.property
    have hQ : H.val ∈ (Q).q :=
      (Q).levi_le_parabolic ((G).cartan_le_levi H.property)
    exact ⟨⟨H.val, hL⟩, hQ⟩
  map_add' H K := by apply Subtype.ext; apply Subtype.ext; rfl
  map_smul' a H := by apply Subtype.ext; apply Subtype.ext; rfl
  map_lie' := by
    intro H K
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The restricted theta-stable Levi projection is the identity on the
common Cartan. -/
theorem centralOriginalCartanLeviProjection_retraction (H : (G).cartan) :
    centralOriginalCartanLeviProjection s hs hpos μ hμ hlen hform
      (centralOriginalCartanLift s hs hpos μ hμ hlen hform H) = H := by
  apply Subtype.ext
  let Hl : (Q).l := LieSubalgebra.inclusion (G).cartan_le_levi H
  have h := (Q).projection_levis Hl
  exact congrArg (fun Y : (Q).l ↦ (Y : g)) h

/-- The restricted and original theta-stable Levi projections agree
on their common domain, as elements of the ambient Lie algebra. -/
theorem centralOriginalCartanProjection_compatible
    (X : centralOriginalCartanParabolic s hs hpos μ hμ hlen hform)
    (Y : (Q).q) (hXY : ((X.val : (G).levi) : g) = Y.val) :
    ((centralOriginalCartanLeviProjection s hs hpos μ hμ hlen hform X :
      (G).cartan) : g) = (((Q).projection Y : (Q).l) : g) := by
  have h : centralOriginalCartanToOriginal s hs hpos μ hμ hlen hform X = Y :=
    Subtype.ext hXY
  subst Y
  rfl

end ClassicalFPP.SectionFour
