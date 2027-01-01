import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTorusRotations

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

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n s δ : ℕ}


variable {A g K I W : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} [P.pairCoordinates.Presentation] {D : CompactWeightData P}
  [Group K] {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
  [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {X : RationalAction κ ρ}
  {σ : Representation ℂ K W} {Y : RationalAction κ σ}
  {u ε : ℕ} {a : Basis (VectorIndex u ε) ℂ V} {b : Basis (VectorIndex s δ) ℂ W}
  {l : Fin u → Dual ℂ D.h} {r : Fin s → Dual ℂ D.h}
  {E : Basis I ℂ D.h} [Fintype I] [DecidableEq I]
local notation "B" => ℂ ⊗[ℝ] A

private theorem tangent_add (γ : CoordinateConjugation (B))
    (x y : AlgebraicGroupLieAlgebra ℂ (B)) : γ.tangent (x + y) = γ.tangent x + γ.tangent y := by
  apply Subtype.ext
  ext v
  exact map_add γ.equiv _ _

theorem joint_compact_point (T : SpinTorus D E)
    (hL : RealRow P (D := D) l X a) (hR : RealRow P (D := D) r Y b)
    (p q : Fin n → I)
    (hl : ∀ i j, l i (E (p j) + E (q j)) = if i.val = j.val then 1 else 0)
    (hr : ∀ i j, r i (E (p j) + E (q j)) = if i.val = j.val then 1 else 0)
    (γ : CoordinateConjugation (B))
    (hi : ∀ i, γ.tangent (P.compactTangentEquiv (E i)) = - P.compactTangentEquiv (E i))
    (z : ℂˣ) (hz : conj (z : ℂ) = (z : ℂ)) :
    ∃ k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ), γ.point k = k⁻¹ ∧
      RotatesPairs (pointRepresentation X.action k) a n z ∧
      RotatesPairs (pointRepresentation Y.action k) b n z := by
  obtain ⟨f,hf⟩ := paired_rotation p q T.restrict
    (fun i ↦ (T.full_rotation (p i)).trans (T.full_rotation (q i)).symm)
    (fun i ↦ P.compactTangentEquiv (E i)) T.tangent
  let w := fun i ↦ E (p i) + E (q i)
  have he (i) : coordinateTangentMap f (diagonalLaurentTangent i) = P.compactTangentEquiv (w i) :=
    (hf i).trans (map_add P.compactTangentEquiv _ _).symm
  refine ⟨compactEvaluation f (fun _ ↦ z),compactEvaluation_real f γ ?_ _ (fun _ ↦ hz),
    hL.rotate f w he hl z,hR.rotate f w he hr z⟩
  intro i
  dsimp only
  rw [hf,tangent_add,hi,hi,neg_add]

#print axioms joint_compact_point
end ClassicalFPP.SectionSix
