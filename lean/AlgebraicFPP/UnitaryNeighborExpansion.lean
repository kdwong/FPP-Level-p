import AlgebraicFPP.UnitarySingleNegative
import AlgebraicFPP.BalancedTraceEquivariance

/-! Infinitesimal equivariance under the full compact algebra for a single block. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitaryDeterminant
variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k

variable {X : Representations.{0} P} {s : ℂ}
  {t : Fin (min (d.block k).topSize (d.block k).bottomSize) → Fin (min (d.block k).topSize (d.block k).bottomSize) → X.V}

/-- Extension by the trace pairing from the paired noncompact
matrix units to the adjoint representation. -/
def neighborMap (s : ℂ) (t : Fin (r) → Fin (r) → X.V) : g →ₗ[ℂ] X.V :=
  (BalancedTrace.expansion (a₀) s t).comp Q.splitCoordinates.toLinearMap

theorem neighborMap_unit (hs : s*s = 1) (i j : Fin (r)) :
    Q.neighborMap k (X := X) s t (Q.definiteUnit k (-s) s i j).val = t i j := by
  change BalancedTrace.expansion (a₀) s t (Q.splitCoordinates _) = _
  rw [Q.split_definiteUnit,BalancedTrace.expansion_unit _ hs]

theorem neighborMap_compact (h : d.length = 1)
    (hb : (d.block k).topSize = (d.block k).bottomSize) (hs : s*s = 1)
    (ht : Q.NeighborFamily k (fun _ ↦ false) s (X.action.comp Q.levi.incl) t)
    (D₀ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (y : g) :
    X.action (P.inclusion D₀) (Q.neighborMap k (X := X) s t y) =
      d.angularTrace 0 (C.lie (P.inclusion D₀)) • Q.neighborMap k (X := X) s t y +
        Q.neighborMap k (X := X) s t ⁅P.inclusion D₀,y⁆ := by
  haveI : Subsingleton (Fin d.length) := by rw [h]; infer_instance
  let x : Q.levi := ⟨P.inclusion D₀,by rw [Q.single_levi h]; exact LieSubalgebra.mem_top _⟩
  have hx : ∃ T, Q.leviPair.inclusion T = x :=
    (Q.compact_levi x).mpr ((UnitarySection.compact_iff _).mpr ⟨_,_,C.inclusion D₀⟩)
  let f := Q.neighborMap k (X := X) s t
  let α := (d.angularTrace 0).comp (C.lie.toLieHom.comp Q.levi.incl).toLinearMap
  let R₁ := X.action.comp Q.levi.incl
  let R₂ := (LieAlgebra.ad ℂ g).comp Q.levi.incl
  let U := LinearMap.ker (R₁.toLinearMap.flip (f y) -
    (α.smulRight (f y) + f.comp (R₂.toLinearMap.flip y)))
  have hu (z : Q.levi) : z ∈ U ↔
      X.action z.val (f y) = d.angularTrace 0 (C.lie z.val) • f y + f ⁅z.val,y⁆ := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    rfl
  apply (hu x).mp
  have hf (z) : f z = BalancedTrace.expansion (a₀) s t (Q.splitCoordinates z) := rfl
  have hw (c : ℂ) (hc : c*c = 1) (i j : Fin (r)) :
      d.angularTrace 0 (C.lie (Q.definiteUnit k c c i j).val) =
        if i = j then rowExponent d k (fun _ ↦ false) c else 0 :=
    Q.oriented_definite_weight k (fun _ ↦ false) hc i j
  refine Q.compact_of_units k hb hs U ?_ ?_ ?_ x hx
  · intro i j
    rw [hu,hw s hs,hf,hf,LieEquiv.map_lie,Q.split_definiteUnit]
    exact BalancedTrace.right_expansion (a₀) hs ht.2.1 i j (Q.splitCoordinates y)
  · intro i j
    rw [hu,hw (-s) (by simpa using hs),hf,hf,LieEquiv.map_lie,Q.split_definiteUnit]
    exact BalancedTrace.left_expansion (a₀) hs ht.1 i j (Q.splitCoordinates y)
  intro z _ ho
  have hz : z = 0 := by
    apply Subtype.ext
    apply Q.splitCoordinates.injective
    change Q.splitCoordinates z.val = Q.splitCoordinates 0
    rw [map_zero]
    ext i j
    exact ho i j (Or.inl (Subsingleton.elim _ _))
  rw [hz]
  exact U.zero_mem

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
