import ClassicalFPP.SectionFourCentralOrdinaryRelativeGeometry

/-! The ordinary Levi projection preserves the original content Levi. -/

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
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "Q" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)

/-- The ordinary Levi retraction preserves the actual original Levi.
The two grading elements commute, and equivariance of the retraction
under the compact grading follows from its Lie-homomorphism property. -/
theorem centralOriginalOrdinaryLeviProjection_preserves_contentLevi
    (X : S) (hX : X.val ∈ (Q).l) :
    ((centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform X :
      (G).levi) : g) ∈ (Q).l := by
  let Z : g := originalContentGrading μ
  let f := centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform
  have hYQ : ((G).splitGrading : g) ∈ (Q).l := (G).split_in_levi
  have hZY : ⁅Z, ((G).splitGrading : g)⁆ = 0 :=
    (originalContentGrading_centralizer μ _).mpr hYQ
  have hYZ : ⁅((G).splitGrading : g), Z⁆ = 0 := by
    rw [← lie_skew, hZY, neg_zero]
  let zL : (G).levi := ⟨Z, hYZ⟩
  let zS : S := LieSubalgebra.inclusion
    (centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform) zL
  have hz : f zS = zL :=
    centralOriginalOrdinaryLeviProjection_retraction s hs hpos μ hμ hlen hform zL
  have hZX : ⁅Z, X.val⁆ = 0 :=
    (originalContentGrading_centralizer μ X.val).mpr hX
  have hbr : ⁅zS, X⁆ = 0 := by
    apply Subtype.ext
    exact hZX
  have hcomm : ⁅zL, f X⁆ = 0 := by
    calc
      ⁅zL, f X⁆ = ⁅f zS, f X⁆ := by rw [hz]
      _ = f ⁅zS, X⁆ := (LieHom.map_lie f zS X).symm
      _ = 0 := by rw [hbr, map_zero]
  have hcomm' : ⁅Z, (f X : g)⁆ = 0 :=
    congrArg (fun Y : (G).levi ↦ (Y : g)) hcomm
  exact (originalContentGrading_centralizer μ (f X : g)).mp hcomm'

/-- The actual inner parabolic is the intersection of the original
content Levi with the ordinary root parabolic. -/
def centralOriginalInnerParabolic : LieSubalgebra ℂ (Q).l :=
  (S).comap (Q).l.incl

/-- Inclusion of the inner parabolic into the outer ordinary parabolic. -/
def centralOriginalInnerToOuter :
    centralOriginalInnerParabolic s hs hpos μ hμ hlen hform →ₗ⁅ℂ⁆ S where
  toFun X := ⟨X.val.val, X.property⟩
  map_add' X Y := by apply Subtype.ext; rfl
  map_smul' a X := by apply Subtype.ext; rfl
  map_lie' := by
    intro X Y
    apply Subtype.ext
    rfl

/-- The genuine inner Levi retraction takes values in the common Cartan,
because the outer retraction preserves both grading centralizers. -/
def centralOriginalInnerLeviProjection :
    centralOriginalInnerParabolic s hs hpos μ hμ hlen hform →ₗ⁅ℂ⁆ (G).cartan where
  toFun X := by
    let f := centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform
    let Y := centralOriginalInnerToOuter s hs hpos μ hμ hlen hform X
    have hYQ : Y.val ∈ (Q).l := by
      change X.val.val ∈ (Q).l
      exact X.val.property
    have hQ : ((f Y : (G).levi) : g) ∈ (Q).l :=
      centralOriginalOrdinaryLeviProjection_preserves_contentLevi
        s hs hpos μ hμ hlen hform Y hYQ
    have hH : ((f Y : (G).levi) : g) ∈ (G).cartan := by
      rw [(G).cartan_eq]
      exact ⟨hQ, (f Y).property⟩
    exact ⟨((f Y : (G).levi) : g), hH⟩
  map_add' X Y := by
    apply Subtype.ext
    let f := centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform
    let i := centralOriginalInnerToOuter s hs hpos μ hμ hlen hform
    change ((f (i (X + Y)) : (G).levi) : g) =
      ((f (i X) : (G).levi) : g) + ((f (i Y) : (G).levi) : g)
    rw [map_add i, map_add f]
    rfl
  map_smul' a X := by
    apply Subtype.ext
    let f := centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform
    let i := centralOriginalInnerToOuter s hs hpos μ hμ hlen hform
    change ((f (i (a • X)) : (G).levi) : g) =
      a • ((f (i X) : (G).levi) : g)
    rw [map_smul i, map_smul f]
    rfl
  map_lie' := by
    intro X Y
    apply Subtype.ext
    have h := LieHom.map_lie
      (centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform)
      (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform X)
      (centralOriginalInnerToOuter s hs hpos μ hμ hlen hform Y)
    exact congrArg (fun Z : (G).levi ↦ (Z : g)) h

/-- Inclusion of the actual common Cartan into the inner parabolic. -/
def centralOriginalInnerCartanLift :
    (G).cartan →ₗ⁅ℂ⁆ centralOriginalInnerParabolic s hs hpos μ hμ hlen hform where
  toFun H := by
    have hQ : H.val ∈ (Q).l := (G).cartan_le_levi H.property
    have hS : H.val ∈ S :=
      centralOriginalOrdinaryParabolic_cartan_le s hs hpos μ hμ hlen hform H.property
    exact ⟨⟨H.val, hQ⟩, hS⟩
  map_add' H K := by apply Subtype.ext; apply Subtype.ext; rfl
  map_smul' a H := by apply Subtype.ext; apply Subtype.ext; rfl
  map_lie' := by
    intro H K
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- The inner Levi retraction is the identity on the common Cartan. -/
theorem centralOriginalInnerLeviProjection_retraction (H : (G).cartan) :
    centralOriginalInnerLeviProjection s hs hpos μ hμ hlen hform
      (centralOriginalInnerCartanLift s hs hpos μ hμ hlen hform H) = H := by
  apply Subtype.ext
  let Hlevi : (G).levi :=
    LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H
  have h := centralOriginalOrdinaryLeviProjection_retraction
    s hs hpos μ hμ hlen hform Hlevi
  exact congrArg (fun Y : (G).levi ↦ (Y : g)) h

/-- The inner and outer retractions agree on the actual intersection
of their domains, as elements of the ambient symplectic Lie algebra. -/
theorem centralOriginalInnerOuterProjection_compatible
    (X : centralOriginalInnerParabolic s hs hpos μ hμ hlen hform)
    (Y : S) (hXY : ((X.val : (Q).l) : g) = Y.val) :
    ((centralOriginalInnerLeviProjection s hs hpos μ hμ hlen hform X :
      (G).cartan) : g) =
    ((centralOriginalOrdinaryLeviLieProjection s hs hpos μ hμ hlen hform Y :
      (G).levi) : g) := by
  have h : centralOriginalInnerToOuter s hs hpos μ hμ hlen hform X = Y :=
    Subtype.ext hXY
  subst Y
  rfl

end ClassicalFPP.SectionFour
