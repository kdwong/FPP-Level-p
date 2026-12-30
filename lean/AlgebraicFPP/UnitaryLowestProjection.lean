import AlgebraicFPP.UnitaryLowestLine

/-! Lowest types under projection to summands of ordinary induction. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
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

/-- Project a lowest compact line to a nonzero component of a
summand. The inclusion of the summand compares the occurring weights. -/
theorem LowestCompactLine.project {Q : C.BlockInductionCoordinates d B D}
    {hd : d.IsValid} {X Y : Representations.{0} Q.leviPair} {v : X.V}
    (h : Q.LowestCompactLine hd X v)
    (p₀ : X.V →ₗ[ℂ] Y.V) (hp : ∀ x w, p₀ (X.action x w) = Y.action x (p₀ w))
    (i₀ : Y.V →ₗ[ℂ] X.V) (hi : ∀ x w, i₀ (Y.action x w) = X.action x (i₀ w))
    (hinj : Function.Injective i₀) (hv : p₀ v ≠ 0) : Q.LowestCompactLine hd Y (p₀ v) := by
  obtain ⟨_,hc,μ,hμ,hdiag,hmin⟩ := h
  refine ⟨hv,?_,μ,hμ,?_,?_⟩
  · intro T
    obtain ⟨a,ha⟩ := hc T
    exact ⟨a,by rw [← hp,ha,map_smul]⟩
  · intro X₀ a ha
    rw [← hp,hdiag X₀ a ha,map_smul]
  intro ν hν hY
  obtain ⟨w,hw,he⟩ := hY
  refine hmin ν hν ⟨i₀ w,fun h ↦ hw (hinj (h.trans (map_zero i₀).symm)),?_⟩
  intro x a hx
  rw [← hi,he x a hx,map_smul]

/-- A finite decomposition by retractions, and the retention of
lowest compact lines in the irreducible image on each summand. -/
structure LowestLineImages (hd : d.IsValid) (Z : Representations.{0} Q.leviPair) where
  n : ℕ
  summand : Fin n → Representations.{0} Q.leviPair
  inclusion : ∀ i, summand i ⟶ Z
  projection : ∀ i, Z ⟶ summand i
  retract : ∀ i, inclusion i ≫ projection i = 𝟙 (summand i)
  decomposition : ∀ v : Z.V, (∑ i, linearMap (inclusion i) (linearMap (projection i) v)) = v
  image : Fin n → Representations.{0} Q.leviPair
  map : ∀ i, summand i ⟶ image i
  simple : ∀ i, (image i).IsIrreducible
  retains : ∀ i v, Q.LowestCompactLine hd (summand i) v → linearMap (map i) v ≠ 0

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
