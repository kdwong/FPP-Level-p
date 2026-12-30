import AlgebraicFPP.RealCompactDiagonal
import ClassicalFPP.SectionNineRealRoots
import ClassicalFPP.OppositeCompactRoot
import AlgebraicFPP.DiagonalInvolution

/-! A regular full chamber for the real special linear group. The
strictly decreasing positive plane coordinates also work in type D
when the final coordinate of the original positive element is zero. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n

def planeOrder (i : Fin n) : ℝ := ((n - i.val : ℕ) : ℝ)

theorem planeOrder_anti : StrictAnti (planeOrder (n := n)) := by
  intro i j h
  unfold planeOrder
  exact_mod_cast (show n - j.val < n - i.val by omega)

theorem planeOrder_pos (i : Fin n) : 0 < planeOrder i := by
  unfold planeOrder
  exact_mod_cast (show 0 < n - i.val by omega)

def planeEntries (v : Fin n → ℝ) : J → ℝ :=
  Sum.elim 0 (Sum.elim v (-v))

theorem planeEntries_injective :
    Function.Injective (planeEntries (odd := odd) (planeOrder (n := n))) := by
  rintro (i|i|i) (j|j|j) h <;>
    simp only [planeEntries,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,Pi.neg_apply] at h
  · have hle : odd.toNat ≤ 1 := by cases odd <;> decide
    exact congrArg Sum.inl (Fin.ext (by omega))
  · exact ((planeOrder_pos j).ne h).elim
  · linarith [planeOrder_pos j]
  · exact ((planeOrder_pos i).ne' h).elim
  · rw [planeOrder_anti.injective h]
  · linarith [planeOrder_pos i,planeOrder_pos j]
  · linarith [planeOrder_pos i]
  · linarith [planeOrder_pos i,planeOrder_pos j]
  · rw [planeOrder_anti.injective (neg_injective h)]

namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

def regularElement : D.h := TypeC.diag C.q planeOrder

theorem compact_chamber (a : D.h.root) :
    0 < (a.val C.regularElement).re ↔ 0 < (a.val D.positiveElement).re := by
  apply BottomLayerCartan.same_positive_compactRoots
  intro α hα
  obtain ⟨w,m,hw,he⟩ := C.positive_root 0 α hα
  change 0 < ((α.val.toLinear : Module.Dual ℂ D.h) (TypeC.diag C.q planeOrder)).re
  rw [he,weight_real]
  cases hw with
  | diff i j h =>
    rw [sub_dotProduct,dotProduct_comm (axis i),dotProduct_comm (axis j),dot_axis,dot_axis]
    exact sub_pos.mpr (planeOrder_anti h)
  | sum i j h =>
    rw [add_dotProduct,dotProduct_comm (axis i),dotProduct_comm (axis j),dot_axis,dot_axis]
    exact add_pos (planeOrder_pos _) (planeOrder_pos _)
  | short i _ => rw [dotProduct_comm,dot_axis]; exact planeOrder_pos _

theorem regular_entry (T : C.matrixRealization.h) (i : J) :
    ((C.matrixRealization.coordinates T).e i (C.embed C.regularElement)).re =
      planeEntries planeOrder i := by
  rw [C.entry_embed]
  rcases i with i|i|i <;> simp [regularElement,TypeC.diag,entries,planeEntries]

theorem regular_compact (α : C.matrixRealization.h.root) :
    (α.val (C.embed C.regularElement)).re ≠ 0 := by
  obtain ⟨i,j,hij,hr⟩ := (C.matrixRealization.coordinates 0).roots α
  change ((C.matrixRealization.positive 0).rootSystem.root α (C.embed C.regularElement)).re ≠ 0
  rw [hr,LinearMap.sub_apply,Complex.sub_re,C.regular_entry,C.regular_entry]
  exact sub_ne_zero.mpr (planeEntries_injective.ne hij)

def fullCartan : PositiveCartan 𝔤 where
  h := C.matrixRealization.h
  positiveElement := C.embed C.regularElement
  regular := C.regular_compact

def fullCoordinates : DiagonalRepresentation C.fullCartan (J) :=
  ⟨C.phi,C.injective,C.units,fun S ↦ C.matrixRealization.diagonal_eq S.property⟩

theorem stable_cartan : C.fullCartan.h.map (θ).toLieHom = C.fullCartan.h := by
  apply stable_under_cartan_involution
  intro X hX i j hij
  change C.phi (θ X) i j = 0
  have h0 : C.phi X (opposite j) (opposite i) = 0 :=
    hX _ _ (opposite_twice.injective.ne hij.symm)
  rw [C.theta,h0,neg_zero]


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
