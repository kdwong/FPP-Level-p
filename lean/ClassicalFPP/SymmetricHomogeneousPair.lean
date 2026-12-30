import ClassicalFPP.SymmetricAlgebraPair

/-! Homogeneous symmetric coefficients as eigenspaces of the Euler derivation. -/

noncomputable section
open CategoryTheory TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P)

local notation "S" => SymmetricAlgebra ℂ X.V
local notation "ι" => SymmetricAlgebra.ι ℂ X.V
local notation "E" => SymmetricAlgebraDerivation.extension (LinearMap.id : Module.End ℂ X.V)

private theorem euler_coaction (a : S) :
    SymmetricAlgebraCoaction.algebraMap X.coaction (E a) =
      (E).toLinearMap.rTensor B (SymmetricAlgebraCoaction.algebraMap X.coaction a) := by
  let F := SymmetricAlgebraCoaction.algebraMap X.coaction
  let D : Derivation ℂ (S ⊗[ℂ] B) (S ⊗[ℂ] B) := TensorDerivation.rTensor E
  change F (E a) = D (F a)
  induction a using SymmetricAlgebra.induction with
  | algebraMap c => rw [Derivation.map_algebraMap, F.commutes, map_zero]; exact (D.map_algebraMap c).symm
  | «ι» v =>
    rw [SymmetricAlgebraDerivation.extension_ι, LinearMap.id_apply,
      SymmetricAlgebraCoaction.algebraMap_ι]
    generalize X.coact v = z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw =>
      simpa only [map_add] using congrArg₂ (fun u v : S ⊗[ℂ] B ↦ u + v) hz hw
    | tmul v b =>
      change ι v ⊗ₜ[ℂ] b = E (ι v) ⊗ₜ[ℂ] b
      rw [SymmetricAlgebraDerivation.extension_ι, LinearMap.id_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ha, hb]

/-- The Euler derivation is an endomorphism of the symmetric-algebra
joint module. -/
def symmetricEuler : symmetricAlgebra X ⟶ symmetricAlgebra X := by
  refine ofMap (E).toLinearMap ⟨?_, ?_⟩
  · intro x a
    have h : ⁅E, SymmetricAlgebraDerivation.extension (X.action x)⁆ = 0 := by
      apply SymmetricAlgebraDerivation.ext_ι
      intro v
      simp only [Derivation.commutator_apply, SymmetricAlgebraDerivation.extension_ι,
        LinearMap.id_apply, sub_self, Derivation.zero_apply]
    have ha := Derivation.congr_fun h a
    change E (SymmetricAlgebraDerivation.extension (X.action x) a) -
      SymmetricAlgebraDerivation.extension (X.action x) (E a) = 0 at ha
    exact sub_eq_zero.mp ha
  · have h : (symmetricAlgebra X).coaction = SymmetricAlgebraCoaction.comodule X.coaction := by
      unfold symmetricAlgebra
      exact coaction_ofCoefficients _ _ _ _
    unfold coact
    rw [h]
    exact LinearMap.ext (euler_coaction X)

/-- The homogeneous coefficient of degree $n$ is the eigenspace with
eigenvalue $n$ of the Euler derivation on the symmetric algebra. -/
def symmetricHomogeneousSubmodule (n : ℕ) : (symmetricAlgebra X).StableSubmodule :=
  stableKernel (morphism_intertwines (symmetricEuler X - (n : ℂ) • 𝟙 (symmetricAlgebra X)))

/-- The degree-$n$ symmetric coefficient inherits both actions of the
original algebraic pair. -/
def symmetricHomogeneous (n : ℕ) : Representations.{u} P :=
  (symmetricHomogeneousSubmodule X n).asGK

theorem mem_symmetricHomogeneousSubmodule (n : ℕ) (a : S) :
    a ∈ (symmetricHomogeneousSubmodule X n).carrier ↔ E a = (n : ℂ) • a := by
  change E a - (n : ℂ) • a = 0 ↔ _
  exact sub_eq_zero

/-- A diagonal product of $n$ linear generators belongs to the degree-$n$
coefficient, including when $n=0$. -/
theorem symmetric_generator_pow_mem (n : ℕ) (v : X.V) :
    (ι v) ^ n ∈ (symmetricHomogeneousSubmodule X n).carrier := by
  rw [mem_symmetricHomogeneousSubmodule, Derivation.leibniz_pow,
    SymmetricAlgebraDerivation.extension_ι, LinearMap.id_apply]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_one_sub_one, smul_eq_mul, ← pow_succ]
    exact Nat.cast_smul_eq_nsmul ℂ (n + 1) ((ι v) ^ (n + 1)) |>.symm

end ClassicalFPP.Representations
