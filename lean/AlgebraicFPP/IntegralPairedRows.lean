import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralPairedCompact

/-! Simultaneous algebraic rotations in the two defining rows of the residual orthogonal group. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups Representation
open ClassicalFPP.RationalComodule WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 710000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix
open SectionSeven VectorIndex


variable {V W G I J : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Both real rows have compact rotations on the same number of
coordinate pairs.  The order of the real axes is immaterial. -/
def PairedRows (γ : G → G) (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (b : Basis I ℂ V) (c : Basis J ℂ W) : Prop :=
  ∃ (a ε d δ : ℕ) (p : VectorIndex a ε ≃ I) (q : VectorIndex d δ ≃ J),
    ε ≤ 1 ∧ δ ≤ 1 ∧ ∀ n, 2*n ≤ Fintype.card I → 2*n ≤ Fintype.card J → ∀ z : ℂˣ, conj (z : ℂ) = (z : ℂ) →
    ∃ k : G, γ k = k⁻¹ ∧
      RotatesPairs (ρ k) (b.reindex p.symm) n z ∧
      RotatesPairs (σ k) (c.reindex q.symm) n z

theorem PairedRows.swap {γ : G → G} {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {b : Basis I ℂ V} {c : Basis J ℂ W} (h : PairedRows γ ρ σ b c) : PairedRows γ σ ρ c b := by
  obtain ⟨a,ε,d,δ,p,q,hε,hδ,H⟩ := h
  refine ⟨d,δ,a,ε,q,p,hδ,hε,?_⟩
  intro n hi hj z hz
  obtain ⟨k,hk,h₁,h₂⟩ := H n hj hi z hz
  exact ⟨k,hk,h₂,h₁⟩

variable {A g K : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  [Group K] {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  {ρ : Representation ℂ K V} {X : RationalAction κ ρ}
  {σ : Representation ℂ K W} {Y : RationalAction κ σ}
  {a ε d δ : ℕ} {b : Basis I ℂ V} {c : Basis J ℂ W}
  {E : Basis (Fin a ⊕ Fin d) ℂ D.h}

theorem paired_rows_of_cartan (T : SpinTorus D E)
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (p : VectorIndex a ε ≃ I) (q : VectorIndex d δ ≃ J)
    (hL : RealRow P (D := D) (fun i ↦ E.dualBasis (.inl i)) X (b.reindex p.symm))
    (hR : RealRow P (D := D) (fun i ↦ E.dualBasis (.inr i)) Y (c.reindex q.symm))
    (γ : CoordinateConjugation (ℂ ⊗[ℝ] A))
    (hi : ∀ i, γ.tangent (P.compactTangentEquiv (E i)) = - P.compactTangentEquiv (E i)) :
    PairedRows γ.point (pointRepresentation X.action) (pointRepresentation Y.action) b c := by
  refine ⟨a,ε,d,δ,p,q,hε,hδ,?_⟩
  intro n h₁ h₂ z hz
  rw [←Fintype.card_congr p] at h₁
  rw [←Fintype.card_congr q] at h₂
  simp only [VectorIndex,Fintype.card_sum,Fintype.card_fin] at h₁ h₂
  let u : Fin n → Fin a := Fin.castLE (by omega)
  let v : Fin n → Fin d := Fin.castLE (by omega)
  refine joint_compact_point T hL hR (fun i ↦ .inl (u i)) (fun i ↦ .inr (v i))
    ?_ ?_ γ hi z hz
  · intro i j
    have e : i = u j ↔ i.val = j.val := Fin.ext_iff
    simp [Finsupp.single_apply,show u j = i ↔ i.val = j.val from eq_comm.trans e]
  intro i j
  have e : i = v j ↔ i.val = j.val := Fin.ext_iff
  simp [Finsupp.single_apply,show v j = i ↔ i.val = j.val from eq_comm.trans e]

#print axioms paired_rows_of_cartan
end ClassicalFPP.SectionSix
