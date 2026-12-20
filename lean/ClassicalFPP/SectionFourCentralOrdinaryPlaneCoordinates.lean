import ClassicalFPP.SectionFourCentralOrdinaryLieFibers
import ClassicalFPP.SectionFourPlaneLevi

/-! Ordered plane coordinates on the actual central ordinary Levi. -/

noncomputable section

open Matrix LieAlgebra
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

/-- The two axes of a paired positive split eigenspace, in the order
given by the original axis and its reflected axis. -/
def centralOrdinaryPlaneIndex (q : Fin (n - s)) (hq : q.val < s) :
    Fin 2 ≃ {i : Fin n // centralSplitAxis s hs i = q} := by
  let a := centralSplitAxisRepresentative s q
  have ha : a ≠ a.rev := by
    intro h
    have he := congrArg Fin.val h
    simp only [a, centralSplitAxisRepresentative, Fin.val_mk, Fin.val_rev] at he
    have hn := q.isLt
    omega
  let f : Fin 2 → {i : Fin n // centralSplitAxis s hs i = q} :=
    fun i ↦ ⟨if i = 0 then a else a.rev, by
      apply (centralSplitAxis_eq_iff s hs q _).mpr
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨hq, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro i l h
    have he := congrArg Subtype.val h
    fin_cases i <;> fin_cases l <;> simp [f, ha, Ne.symm ha] at he ⊢
  · intro i
    rcases (centralSplitAxis_eq_iff s hs q i.val).mp i.property with h | ⟨_, h⟩
    · exact ⟨0, Subtype.ext (by simpa [f, a] using h.symm)⟩
    · exact ⟨1, Subtype.ext (by simpa [f, a] using h.symm)⟩

@[simp] theorem centralOrdinaryPlaneIndex_zero (q : Fin (n - s)) (hq : q.val < s) :
    (centralOrdinaryPlaneIndex s hs q hq 0).val = centralSplitAxisRepresentative s q := rfl

@[simp] theorem centralOrdinaryPlaneIndex_one (q : Fin (n - s)) (hq : q.val < s) :
    (centralOrdinaryPlaneIndex s hs q hq 1).val =
      (centralSplitAxisRepresentative s q).rev := rfl

/-- Projection of the actual ordinary Levi to a paired general linear
factor, in the ordered original real frame. -/
def centralOrdinaryPlaneLieProjection (q : Fin (n - s)) (hq : q.val < s) :
    centralOrdinaryFiberLieAlgebras s hs →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.reindexLieEquiv (centralOrdinaryPlaneIndex s hs q hq).symm).toLieHom.comp
    { toFun := fun X ↦ X q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }

theorem centralOrdinaryPlaneLieProjection_apply
    (q : Fin (n - s)) (hq : q.val < s)
    (X : centralOrdinaryFiberLieAlgebras s hs) (i l : Fin 2) :
    centralOrdinaryPlaneLieProjection s hs q hq X i l =
      X q (centralOrdinaryPlaneIndex s hs q hq i)
        (centralOrdinaryPlaneIndex s hs q hq l) := rfl

/-- The derived plane projection. Its scalar matrix direction acts
trivially, as required for the untwisted real discrete series. -/
def centralOrdinaryDerivedPlaneProjection (q : Fin (n - s)) (hq : q.val < s) :
    centralOrdinaryFiberLieAlgebras s hs →ₗ⁅ℂ⁆ RealPlane.planeLie :=
  RealPlane.planeTracelessProjection.comp (centralOrdinaryPlaneLieProjection s hs q hq)

theorem centralOrdinaryDerivedPlaneProjection_scalar
    (q : Fin (n - s)) (hq : q.val < s) (z : ℂ) :
    centralOrdinaryDerivedPlaneProjection s hs q hq (fun _ ↦ z • 1) = 0 := by
  have he : centralOrdinaryPlaneLieProjection s hs q hq (fun _ ↦ z • 1) = z • 1 := by
    change (Matrix.reindexLieEquiv (centralOrdinaryPlaneIndex s hs q hq).symm)
      (z • (1 : Matrix _ _ ℂ)) = z • 1
    rw [map_smul]
    congr 1
    exact map_one (Matrix.reindexAlgEquiv ℂ ℂ
      (centralOrdinaryPlaneIndex s hs q hq).symm)
  change RealPlane.planeTracelessProjection
    (centralOrdinaryPlaneLieProjection s hs q hq (fun _ ↦ z • 1)) = 0
  rw [he]
  apply Subtype.ext
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [RealPlane.planeTracelessProjection]

end ClassicalFPP.SectionFour
