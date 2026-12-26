import ClassicalFPP.SectionFiveQuaternionicCompactDiagonalWeights
import ClassicalFPP.SectionFiveQuaternionicRationalIrreducible
import ClassicalFPP.HighestWeightLine

/-! The original compact highest-character space, by the existing highest-line theorem. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

/-- The character space of an original compact representation for its prescribed integral row. -/
def quaternionicCompactDiagonalWeightSpace (r : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra r) V) (β : Fin r → ℤ) :
    Submodule ℂ V :=
  ⨅ z : Fin r → ℂˣ, Module.End.eigenspace (atPoint (quaternionicCompactDiagonalPoint r z) c)
    (∏ i, (((z i) ^ β i : ℂˣ) : ℂ))

theorem mem_quaternionicCompactDiagonalWeightSpace (r : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation (quaternionicCompactCoordinateAlgebra r) V) (β : Fin r → ℤ) (v : V) :
    v ∈ quaternionicCompactDiagonalWeightSpace r c β ↔
      ∀ i, quaternionicCompactMatrixAction r c (minusculeDiagonal (Pi.single i 1)).val v =
        (β i : ℂ) • v := by
  constructor
  · intro hv
    apply quaternionicCompactDiagonalWeight_of_atPoint r c β v
    intro z
    exact Module.End.mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hv) z)
  · intro hv
    apply (Submodule.mem_iInf _).mpr
    intro z
    exact Module.End.mem_eigenspace_iff.mpr (quaternionicCompactDiagonalWeight_atPoint r c β v hv z)

/-- The original symplectic highest-character space is exactly the prescribed highest line. -/
theorem originalCompactType_highest_torusSpace_eq_span (n : ℕ)
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (n + 1))) (β : Fin (n + 1) → ℤ) :
    letI := τ.action
    let d := (lieAction (Fin τ.dim → ℂ)).comp
      (quaternionicCompactDefiningLieEquiv (n + 1)).symm.toLieHom
    letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
    letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
    ∀ v : Fin τ.dim → ℂ,
      IsHighestWeightVector (minusculeCartan (I := Fin (n + 1))) (minusculePositiveAlgebra n)
        (minusculeRowWeight (fun i ↦ (β i : ℂ))) v →
      quaternionicCompactDiagonalWeightSpace (n + 1) τ.action β = ℂ ∙ v := by
  intro d
  letI := τ.action
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
    (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℂ)
    (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
  letI := originalCompactType_symplecticIrreducible (n + 1) τ
  intro v hv
  let h := minusculeCartan (I := Fin (n + 1))
  let ψ := minusculeRowWeight (fun i ↦ (β i : ℂ))
  obtain ⟨_, _, H, _, _, hreg, hpos⟩ := exists_minusculePositiveAlgebra n
  have hv' : IsHighestWeightVector h (positiveRootSubalgebra h H) ψ v := by
    change IsHighestWeightVector (minusculeCartan (I := Fin (n + 1)))
      (positiveRootSubalgebra (minusculeCartan (I := Fin (n + 1))) H)
      (minusculeRowWeight (fun i ↦ (β i : ℂ))) v
    rwa [← hpos]
  have hline := highestWeight_weightSpace_eq_span h H hreg ψ v hv'
  apply le_antisymm
  · intro w hw
    rw [← hline]
    have hi := (mem_quaternionicCompactDiagonalWeightSpace (n + 1) τ.action β w).mp hw
    let B := (Pi.basisFun ℂ (Fin (n + 1))).map minusculeCartanEquiv.symm
    have hB (i : Fin (n + 1)) : B i = minusculeDiagonal (Pi.single i 1) := by
      apply minusculeCartanEquiv.injective
      simp only [B, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.apply_symm_apply]
      ext j
      change (Pi.single i 1 : Fin (n + 1) → ℂ) j =
        minusculeCartanCoordinate j (minusculeDiagonal (Pi.single i 1))
      rw [minusculeCartanCoordinate_diagonal]
    have he : ((quaternionicCompactMatrixAction (n + 1) τ.action).flip w).comp h.incl.toLinearMap =
        ψ.smulRight w := by
      apply B.ext
      intro i
      rw [hB]
      change quaternionicCompactMatrixAction (n + 1) τ.action
        (minusculeDiagonal (Pi.single i 1)).val w = ψ (minusculeDiagonal (Pi.single i 1)) • w
      simpa [ψ, minusculeRowWeight_diagonal, Pi.single_apply] using hi i
    apply (LieModule.mem_weightSpace _ _).mpr
    intro A
    exact LinearMap.congr_fun he A
  · apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    apply (mem_quaternionicCompactDiagonalWeightSpace (n + 1) τ.action β v).mpr
    intro i
    have hi := (LieModule.mem_weightSpace _ _).mp hv.2.1 (minusculeDiagonal (Pi.single i 1))
    change quaternionicCompactMatrixAction (n + 1) τ.action (minusculeDiagonal (Pi.single i 1)).val v =
      minusculeRowWeight (fun j ↦ (β j : ℂ)) (minusculeDiagonal (Pi.single i 1)) • v at hi
    simpa [minusculeRowWeight_diagonal, Pi.single_apply] using hi

end ClassicalFPP.SectionFive
