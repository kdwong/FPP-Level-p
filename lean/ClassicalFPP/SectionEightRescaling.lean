import ClassicalFPP.SectionEightPlaneCommuting
import ClassicalFPP.IsotropicRescalingEquiv

/-! A diagonal change of isotropic coordinates fixing the compact Cartan and all its weights. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "A₀" i:arg => C.splitAxis hd i
open IsotropicRescaling
variable (s : Fin n → ℂˣ)
local notation "o₀" => opposite (n := n)
local notation "u₀" => Sum.elim s (fun i ↦ (s i)⁻¹)
local notation "R" => orthogonalPairingRootVector (o₀) opposite_twice

theorem reciprocal : ∀ i : J, (u₀) ((o₀) i) = ((u₀) i)⁻¹ := by
  rintro (i|i) <;> simp [opposite]

local notation "Z₀" => paired (u₀) (o₀) opposite_twice (reciprocal s)

/-- Conjugation by the diagonal isometry with entries $s_i,s_i^{-1}$. -/
def rescaled : StarCoordinates D n where
  phi := C.phi.trans (Z₀)
  theta X := by
    change rescale (u₀) (C.phi (complexificationLieEquiv P.theta X)).val =
      matrixTheta side (rescale (u₀) (C.phi X).val)
    rw [C.theta]
    ext i j
    simp only [rescale_apply,matrixTheta]
    ring
  coords := C.coords
  diag T := by
    change rescale (u₀) (C.phi ((T : P.k) : 𝔤)).val = _
    rw [C.diag,rescale_diagonal]
  order := C.order

theorem rescaled_positive (i j : Fin n) :
    (C.rescaled s).positivePlane i j =
      (ratio (u₀) (.inr j) (.inl i)) • C.positivePlane i j := by
  apply C.phi.injective
  change C.phi ((C.rescaled s).positivePlane i j) = C.phi _
  rw [map_smul,positivePlane,positivePlane,C.phi.apply_symm_apply]
  change C.phi (C.phi.symm ((Z₀).symm (R (.inl i) (.inr j)))) = _
  rw [C.phi.apply_symm_apply]
  apply (Z₀).injective
  change (Z₀) ((Z₀).symm _) = (Z₀) _
  rw [LieEquiv.apply_symm_apply,map_smul,paired_root,smul_smul,ratio_mul,ratio,div_self',
    Units.val_one,one_smul]

theorem rescaled_negative (i j : Fin n) :
    (C.rescaled s).negativePlane i j =
      (ratio (u₀) (.inl i) (.inr j)) • C.negativePlane i j := by
  apply C.phi.injective
  change C.phi ((C.rescaled s).negativePlane i j) = C.phi _
  rw [map_smul,negativePlane,negativePlane,C.phi.apply_symm_apply]
  change C.phi (C.phi.symm ((Z₀).symm (R (.inr j) (.inl i)))) = _
  rw [C.phi.apply_symm_apply]
  apply (Z₀).injective
  change (Z₀) ((Z₀).symm _) = (Z₀) _
  rw [LieEquiv.apply_symm_apply,map_smul,paired_root,smul_smul,ratio_mul,ratio,div_self',
    Units.val_one,one_smul]

end ClassicalFPP.SectionEight.StarCoordinates
