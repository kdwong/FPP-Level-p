import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCoefficientEquality

/-! Weights on pairs of blocks and their support in the prescribed interval. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}
variable {μ ν : UnitaryWeight p q} {φ : Module.Dual ℂ (Fin τ.dim → ℂ)}
  {x : Fin τ.dim → ℂ} {G : PositiveForm (Fin τ.dim → ℂ)} {Q : PositiveForm (Fin σ.dim → ℂ)}
open UnitaryRows

/-- The first index is the block of the lowered source, and the
second index is the block of the raised target. -/
structure RowWeights (d : UnitaryBlockDatum p q) (r : Bool)
    (a z : Fin d.length) (l : (I) → (I) → ℝ)
    (w : Fin d.length → Fin d.length → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  support : ∀ i j, w i j ≠ 0 → a ≤ i ∧ j ≤ z
  positive : 0 < w a a
  entry : ∀ u v, raisedRow p q r u = true → raisedRow p q r v = false →
    l u v = w (d.coordinateBlock v) (d.coordinateBlock u)

theorem row_weights {a z : Fin d.length} (l : (I) → (I) → ℝ)
    (hn : ∀ u v, 0 ≤ l u v)
    (hs : ∀ u v, l u v ≠ 0 → a ≤ d.coordinateBlock v ∧ d.coordinateBlock u ≤ z)
    (hc : ∀ u v i j, raisedRow p q r u = true → raisedRow p q r v = false →
      raisedRow p q r i = true → raisedRow p q r j = false →
      d.coordinateBlock u = d.coordinateBlock i →
      d.coordinateBlock v = d.coordinateBlock j → l u v = l i j)
    (hp : ∃ u v, raisedRow p q r u = true ∧ raisedRow p q r v = false ∧
      d.coordinateBlock u = a ∧ d.coordinateBlock v = a ∧ 0 < l u v) :
    ∃ w, RowWeights d r a z l w := by
  have he (i j : Fin d.length) : ∃ t : ℝ, 0 ≤ t ∧ (t ≠ 0 → a ≤ i ∧ j ≤ z) ∧
      ∀ u v, raisedRow p q r u = true → raisedRow p q r v = false →
        d.coordinateBlock v = i → d.coordinateBlock u = j → l u v = t := by
    by_cases h : ∃ u v, raisedRow p q r u = true ∧ raisedRow p q r v = false ∧
        d.coordinateBlock v = i ∧ d.coordinateBlock u = j
    · obtain ⟨u,v,hu,hv,hi,hj⟩ := h
      subst i j
      exact ⟨l u v,hn _ _,hs u v,fun u' v' hu' hv' h₁ h₂ ↦
        hc u' v' u v hu' hv' hu hv h₂ h₁⟩
    exact ⟨0,le_rfl,fun h ↦ (h rfl).elim,fun u v hu hv hi hj ↦
      (h ⟨u,v,hu,hv,hi,hj⟩).elim⟩
  choose w hw using he
  refine ⟨w,fun i j ↦ (hw i j).1,fun i j ↦ (hw i j).2.1,?_,
    fun u v hu hv ↦ (hw _ _).2.2 _ _ hu hv rfl rfl⟩
  obtain ⟨u,v,hu,hv,h₁,h₂,hp⟩ := hp
  rwa [← (hw a a).2.2 u v hu hv h₂ h₁]

theorem raised_axis (hd : d.IsValid) (a : Fin d.length)
    (h : 0 < blockRowSize r (d.block a)) :
    ∃ u, raisedRow p q r u = true ∧ d.coordinateBlock u = a := by
  cases r
  · change 0 < (d.block a).bottomSize at h
    rw [← hd.2.2.2.1 a,Finset.card_pos] at h
    obtain ⟨j,hj⟩ := h
    refine ⟨finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q),by simp [raisedRow,UnitarySection.row],?_⟩
    simpa [UnitaryBlockDatum.coordinateBlock] using (Finset.mem_filter.mp hj).2
  change 0 < (d.block a).topSize at h
  rw [← hd.2.2.1 a,Finset.card_pos] at h
  obtain ⟨i,hi⟩ := h
  refine ⟨finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q),by simp [raisedRow,UnitarySection.row],?_⟩
  simpa [UnitaryBlockDatum.coordinateBlock] using (Finset.mem_filter.mp hi).2

end UnitaryMatrixCoordinates

end ClassicalFPP
