import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvenTurns
import AlgebraicFPP.PlaneOddAction
import AlgebraicFPP.PlaneFirstProduct
import AlgebraicFPP.PlaneBlockGenerators

/-! Preservation of the two compact factors at every compact point. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 2700
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.OrthogonalAxes
open SectionSix SectionSeven SectionSeven.Axes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r b : ℕ} (fit : r ≤ b) (o : PlaneSigns r b 0 1)
local notation "J" => OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "g" => SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)
local notation "mat" => signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b)
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
local notation "d" => signatureChosenCompactCartanEquiv (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD
local notation "e" => Basis.ofEquivFun (d)



local notation "R" => CompactRowIndex (Fin 1) (Fin b)


open SpinClifford RationalComodule

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [P.pairCoordinates.Presentation]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)
  {σ : CompactType A} {ψ : Dual ℂ D.h}


local notation "L" => CompactRowIndex (Fin 0) (Fin r)
open TwoRows Axes.RealFrame
variable (N : CompactRowIndex (Fin 0) (Fin r) → CompactRowIndex (Fin 0) (Fin r) → P.k)
  (K : CompactRowIndex (Fin 1) (Fin b) → CompactRowIndex (Fin 1) (Fin b) → P.k)
  (hn : ∀ i j, (signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b)) (N i j).val =
    skewUnit (.inl j) (.inl i))
  (hk : ∀ i j, (signatureMatrices (Fin 0) (Fin r) (Fin 1) (Fin b)) (K i j).val =
    skewUnit ((oddEntry r b) j) ((oddEntry r b) i))


variable {E : Fin r → P.k} {l : Fin r → ℕ}
include hθ hn hk in
theorem product_at_point (hc : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (U : CompactFactors (P.compactRationalAction σ.action) N K E l)
    (p : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) :
    ∃ (a : U.first ≃ₗ[ℂ] U.first) (q : U.second ≃ₗ[ℂ] U.second),
      ∀ v x, atPoint p.ofConv σ.action (U.basis v x) = U.basis (a v) (q x) := by
  refine at_point_product P hc σ.action N K ?_ U p
  let M := (mat).comp P.k.incl
  have hm : Function.Injective M := fun _ _ h ↦ Subtype.ext
    ((signatureComplexificationEquiv (Fin 0) (Fin r) (Fin 1) (Fin b)).injective (Subtype.ext h))
  have hb (i : (J)) :
      (Sum.elim (fun _ : L ↦ true) (fun _ : R ↦ false)) i =
      orthogonalRowColor (Fin 0) (Fin r) (Fin 1) (Fin b) i := by cases i <;> rfl
  have hm' (x : P.k) : M x = signatureRealCompactMatrix P (P.compactTangentEquiv x) := by
    change (mat) x.val = (mat) (P.inclusion _)
    rw [P.compactTangentEquiv_inclusion]

  have sk (z : P.k) : (M z).transpose = -M z := by
    rw [hm']; exact (signatureRealCompactMatrix_properties P hθ _).1
  have blk (z : P.k) (i j : (J))
      (hij : Sum.elim (fun _ ↦ true) (fun _ ↦ false) i ≠
        Sum.elim (fun _ ↦ true) (fun _ ↦ false) j) : M z i j = 0 := by
    rw [hb,hb] at hij
    rw [hm']
    exact (signatureRealCompactMatrix_properties P hθ _).2 _ _ hij
  let a := fun i : (L) × (L) ↦ N i.1 i.2
  let b := fun j : (R) × (R) ↦ K j.1 j.2
  have eq : Set.range (Sum.elim a b) = Set.range a ∪ Set.range b := by
    ext x
    constructor
    · rintro ⟨i|j,rfl⟩
      · exact .inl ⟨i,rfl⟩
      exact .inr ⟨j,rfl⟩
    rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr j,rfl⟩
  rw [←eq]
  refine span_of_skewUnits M.toLinearMap hm (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) sk blk _ ?_
  rintro (i|i) (j|j) h _
  · exact ⟨.inl (j,i),hn _ _⟩
  · cases h
  · cases h
  exact ⟨.inr (j,i),hk _ _⟩

#print axioms product_at_point
end ClassicalFPP.OrdinaryGrading.OrthogonalAxes
