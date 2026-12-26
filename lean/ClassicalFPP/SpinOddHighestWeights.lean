import ClassicalFPP.SpinHighestDominance

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CliffordAlgebra Module Representation RealCoveringGroup
open Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace ClassicalFPP.SpinClifford

attribute [local instance] LieRing.ofAssociativeRing
  canonicalComplexRealModule canonicalComplexScalarTower

private local instance exteriorFinite (k : ℕ) :
    Module.Finite ℂ (ExteriorAlgebra ℂ (Fin k → ℂ)) :=
  Module.Finite.of_basis (Pi.basisFun ℂ (Fin k)).ExteriorAlgebra

variable {n : ℕ} {L X : Type*} [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L]
  [TopologicalSpace (CliffordAlgebra (realForm (Fin (n + 1))))]
  [IsModuleTopology ℝ (CliffordAlgebra (realForm (Fin (n + 1))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (E : L ≃ₜ* compactSpin (Fin (n + 1)))
  (hz : (E C.z : CliffordAlgebra (realForm (Fin (n + 1)))) = -1)
  (hx : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (realForm (Fin (n + 1))) (E g) : Module.End ℝ (Fin (n + 1) → ℝ)))
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- In dimension one there are no Cartan coordinates or positive roots. -/
theorem compact_rankZero_highestWeight [Nontrivial X]
    (ρ : Representation ℂ L X) (hρ : IsCompactSpinSmooth C hp inferInstance ρ)
    (Ξ : TypeBRightCompactRowCoordinates C hp) (hn : n = 0) :
    HasCompactSpinHighestWeight C hp inferInstance ρ hρ Ξ (fun _ ↦ 1 / 2) := by
  subst n
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  refine ⟨v, hv, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i j hij
    have he : i = j := by
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    subst j
    exact (lt_irrefl _ hij).elim

variable [ConnectedSpace L]

include hz hx

/-- A surjective odd-dimensional even Clifford action has the positive spin highest weight. -/
theorem evenAction_oddHighestWeight [Nontrivial X]
    (A : CliffordAlgebra.even (form (Fin (n + 1))) →ₐ[ℂ] Module.End ℂ X)
    (hA : Function.Surjective A) (hn : 1 ≤ n) (ho : Odd (Fintype.card (Fin (n + 1))))
    (Ξ : TypeBRightCompactRowCoordinates C hp) :
    let ρ := A.toMonoidHom.comp (typeBRightComplexCliffordHom E.toMulEquiv)
    ∃ hρ : IsCompactSpinSmooth C hp inferInstance ρ,
      HasCompactSpinHighestWeight C hp inferInstance ρ hρ Ξ (fun _ ↦ 1 / 2) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro ρ
  have hhalf := typeBRight_complexEvenAction_halfLevel C hp E hx A
  let Γ := C.preimage (diagonalSignsToSpecialOrthogonal (ι := Fin (n + 1))).range
  obtain ⟨hi, hgΓ⟩ := typeBRightCartan_irreducible_genuine_of_clifford
    C E.toMulEquiv hx form_ortho hz A hA
  letI : IsIrreducible (ρ.comp Γ.subtype) := hi
  have hg : C.IsGenuine ρ := fun v ↦ hgΓ v
  obtain ⟨ν, hν, a⟩ := exists_typeBRightCompactTwoRow_petite
    C hp E hz hx hn ρ hg hhalf 0 (Nat.zero_le _)
  let b : TypeASpinLabel n := ⟨false, by simp⟩
  have hodd : Odd (n + 1) := by simpa using ho
  have hw := (typeBRightCompactTwoRow_highestWeights C hp E hz hx hn Ξ ρ hg hhalf b
    (fun he ↦ (Nat.not_even_iff_odd.mpr hodd he).elim)
    0 (Nat.zero_le _) ν hν a).1
  obtain ⟨hρ, hρw⟩ := hw
  refine ⟨hρ, ?_⟩
  simpa [HasCompactSpinHighestWeight, typeAGenuinePetiteDoubledWeight,
    typeAPetiteLastNegative, b, Nat.not_even_iff_odd.mpr hodd] using hρw

/-- The highest vector belongs to the original odd spin representation on its original exterior space. -/
theorem oddRepresentation_highestWeight (hn : 1 ≤ n) (ho : Odd (Fintype.card (Fin (n + 1))))
    (Ξ : TypeBRightCompactRowCoordinates C hp) :
    let ρ := (oddRepresentation (I := Fin (n + 1)) ho).comp E.toMulEquiv.toMonoidHom
    ∃ hρ : IsCompactSpinSmooth C hp inferInstance ρ,
      HasCompactSpinHighestWeight C hp inferInstance ρ hρ Ξ (fun _ ↦ 1 / 2) := by
  exact evenAction_oddHighestWeight C hp E hz hx
    (oddCliffordEquiv ho).toAlgHom (oddCliffordEquiv ho).surjective hn ho Ξ

end ClassicalFPP.SpinClifford
