import ClassicalFPP.RationalCovariantMatrix
import ClassicalFPP.MatrixScalarExtensionNaturality
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Comparison of algebraic pairs through faithful defining matrices. -/

noncomputable section

open Matrix TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {B C g h I : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates C h} [Q.Presentation] [Fintype I] [DecidableEq I]
  (X : Representations P) (Y : Representations Q) (b : Module.Basis I ℂ X.V) (c : Module.Basis I ℂ Y.V)
  (f : C →ₐc[ℂ] B) (p : g →ₗ⁅ℂ⁆ h)

local notation "S" => (letI := X.coaction; coefficientMatrix (C := B) b)
local notation "T" => (letI := Y.coaction; coefficientMatrix (C := C) c)
local notation "M" => (LinearMap.toMatrix b b).toLinearMap.comp X.action.toLinearMap
local notation "N" => (LinearMap.toMatrix c c).toLinearMap.comp Y.action.toLinearMap

/-- A faithful defining matrix identifies the projected compact differential. -/
theorem pairMap_inclusion_of_actionMatrix
    (hc : (T).map f = S) (hm : M = (N).comp p.toLinearMap) (hi : Function.Injective (N)) :
    p.comp P.inclusion = (SectionFour.coordinateRestrictedPair Q f).inclusion := by
  apply LieHom.ext
  intro D
  apply hi
  change (N) (p (P.inclusion D)) =
    (N) (Q.inclusion (coordinateTangentMap f D))
  change ((N).comp p.toLinearMap) (P.inclusion D) = _
  rw [← hm]
  change LinearMap.toMatrix b b (X.action (P.inclusion D)) =
    LinearMap.toMatrix c c (Y.action (Q.inclusion (coordinateTangentMap f D)))
  rw [X.tangent_actionMatrix b, Y.tangent_actionMatrix c, ← hc]
  ext i j
  exact (LinearMap.congr_fun (coordinateTangentMap_functional f D) ((T) i j)).symm

/-- A faithful defining matrix identifies the projected rational adjoint coaction. -/
theorem pairMap_adjoint_of_actionMatrix
    (hc : (T).map f = S) (hm : M = (N).comp p.toLinearMap) (hi : Function.Injective (N)) :
    (p.toLinearMap.rTensor B).comp P.adjoint.coact =
      (SectionFour.coordinateRestrictedPair Q f).adjoint.coact.comp p.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply matrixScalarExtension_injective (N) hi
  change matrixScalarExtension (N) (p.toLinearMap.rTensor B (P.adjoint.coact x)) =
    matrixScalarExtension (N)
      (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (Q.adjoint.coact (p x)))
  have hn := LinearMap.congr_fun (matrixScalarExtension_natural (N) p.toLinearMap)
    (P.adjoint.coact x)
  dsimp only [LinearMap.comp_apply] at hn
  rw [hn, ← hm, matrixScalarExtension_coefficients]
  let _ := X.coaction
  have hX := X.adjoint_actionMatrix_mul b x
  have hY := congrArg (fun W : Matrix I I C ↦ W.map f) (Y.adjoint_actionMatrix_mul c (p x))
  dsimp only at hX hY
  rw [Matrix.map_mul, Matrix.map_mul, hc] at hY
  have hconst : (((N) (p x)).map (algebraMap ℂ C)).map f = ((M) x).map (algebraMap ℂ B) := by
    have h := LinearMap.congr_fun hm x
    change (M) x = (N) (p x) at h
    rw [h]
    ext i j
    exact f.toAlgHom.commutes (((N) (p x)) i j)
  rw [hconst, ← hX] at hY
  have hr := coefficientMatrix_mul_map_antipode (C := B) b
  have he := congrArg (fun W : Matrix I I B ↦ W * (S).map (HopfAlgebra.antipode ℂ)) hY.symm
  change matrixScalarExtension (M) (P.adjoint.coact x) =
    (matrixScalarExtension (N) (Q.adjoint.coact (p x))).map f
  simpa only [Matrix.mul_assoc, hr, mul_one] using he

end ClassicalFPP.Representations
