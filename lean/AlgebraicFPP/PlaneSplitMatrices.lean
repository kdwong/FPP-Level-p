import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneGradingBlocks

/-! The stabilizer of a split grading fixes every coarsening of its eigenspaces. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
  (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
local notation "G" => ℂ ⊗[ℝ] g
local notation "O" => compactPair P u

variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- Joint weight decomposition in the defining representation, for a
family of real split elements and its compact adjoint action. -/
structure SplitMatrices (P : CartanPair A g) (r : ℕ) (J : Type) [Fintype J] [DecidableEq J] where
  L : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Matrix J J ℂ
  faithful : Function.Injective L
  H : (Fin r → ℝ) → (ℂ ⊗[ℝ] g)
  real : ∀ z, complexificationConjugation g (H z) = H z
  split : ∀ z, complexificationLieEquiv P.theta (H z) = -H z
  R : MatrixResolution (SectionSeven.SignedOrder.Spaces r) J
  axes : ∀ z, R.Grading (L (H z)) (SectionSeven.SignedOrder.eigenvalue z)
  adjoint : ∀ k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ, ∃ T : (Matrix J J ℂ)ˣ,
    ∀ X, L (atPoint k P.adjoint X) * T.val = T.val * L X

open SectionSeven.SignedOrder
namespace SplitMatrices
variable {P} (F : SplitMatrices P r J) {x y : Fin r → ℝ}

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem fixed (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
    (hx : atPoint k P.adjoint (F.H x) = F.H x)
    (he : ∀ i j, eigenvalue x i = eigenvalue x j → eigenvalue y i = eigenvalue y j) :
    atPoint k P.adjoint (F.H y) = F.H y := by
  obtain ⟨T,hT⟩ := F.adjoint k
  have h : ⁅F.L (F.H x),T.val⁆ = 0 := by
    rw [Ring.lie_def]
    exact sub_eq_zero.mpr ((congrArg (fun z ↦ F.L z * T.val) hx.symm).trans (hT _))
  have hh := (F.axes x).commutes (F.axes y) he T.val h
  apply F.faithful
  calc
    _ = F.L (atPoint k P.adjoint (F.H y)) * T.val * T.inv := by rw [mul_assoc,T.val_inv,mul_one]
    _ = F.L (F.H y) := by rw [hT,← sub_eq_zero.mp hh,mul_assoc,T.val_inv,mul_one]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem centralizer (a : Grade r) (y : Fin r → ℝ) :
    SRV.elementCentralizer (F.H a.val) ≤ SRV.elementCentralizer (F.H y) :=
  (F.axes a.val).centralizer_le (F.axes y) F.faithful
    (fun _ _ h ↦ congrArg (eigenvalue y) (grade_injective a h))

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem fixed_coaction (X : ℂ ⊗[ℝ] g) (hB : AlgebraicPointsSeparate B)
    (h : ∀ f : B →ₐ[ℂ] ℂ, atPoint (f.comp u.toAlgHom) P.adjoint X = X) :
    (compactPair P u).adjoint.coact X = X ⊗ₜ[ℂ] (1:B) := by
  apply tensor_eq_of_algebraicPoints hB
  intro f
  rw [LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]
  change LinearMap.tensorComponent f.toLinearMap
    (TensorProduct.map LinearMap.id u.toCoalgHom.toLinearMap (P.adjoint.coact _)) = _
  rw [LinearMap.tensorComponent_map,LinearMap.id_apply]
  exact h f

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "B₀" z:arg => rationalStabilizerCoordinate P.adjoint (F.H z)
local notation "φ" z:arg => rationalStabilizerRestriction P.adjoint (F.H z)

theorem fixes (a : Grade r) (y : Fin r → ℝ) :
    (compactPair P (φ a.val)).adjoint.coact (F.H y) = F.H y ⊗ₜ[ℂ] (1 : B₀ a.val) := by
  apply fixed_coaction (P := P) (φ a.val) (F.H y) (stabilizer_separates P (F.H a.val))
  intro f
  exact F.fixed (x := a.val) (y := y) (f.comp (φ a.val).toAlgHom) (stabilizer_point P (F.H a.val) f)
    (fun _ _ h ↦ congrArg (eigenvalue y) (grade_injective a h))

variable [P.pairCoordinates.Presentation] (K : ABPTV.CompactRealization A)
  (hP : P.AdjointDefinedOverReal) (a : Grade r) [pr : (splitLevi P (F.H a.val)).Presentation]

include K hP in
theorem flag (b : Grade r) :
    ∃ N : NormalizedData P.pairCoordinates (splitLevi P (F.H a.val)),
      IsFlag P (φ a.val) (F.H b.val) N := by
  let := stabilizerPresentation P _ K hP (F.real a.val)
  letI : (stablePair P (φ a.val) (stabilizer_separates P (F.H a.val))
    (SRV.elementCentralizer (F.H a.val))
    (tangent_centralizes P _ _ (stabilizer_fixes P (F.H a.val)))
    (stable_levi P _ _ (stabilizer_fixes P (F.H a.val)))).Presentation := pr
  exact exists_flag P (φ a.val) (stabilizer_separates P _) _ (F.real b.val) (F.split b.val)
    (F.fixes a b.val) (SRV.elementCentralizer (F.H a.val))
    (tangent_centralizes P _ _ (stabilizer_fixes P (F.H a.val)))
    (stable_levi P _ _ (stabilizer_fixes P (F.H a.val)))
    (stabilizer_tangent P _) (le_antisymm (F.centralizer a _) (F.centralizer b _))

#print axioms flag
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
