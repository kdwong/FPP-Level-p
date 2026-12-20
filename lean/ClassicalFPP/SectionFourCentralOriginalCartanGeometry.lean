import ClassicalFPP.SectionFourCentralParabolicRootSign

/-! The complete SR--V Cartan geometry for the original central
symplectic datum with a nonzero paired-plane parameter. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The actual common Cartan, regular real split element, compact
projection, and root-sign comparison required for ordinary induction.
The parabolic and compact weight are those attached to the prescribed
lowest compact type, with no substitute Levi or Cartan. -/
def centralOriginalCartanGeometry {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    OrdinaryInduction.SRV.CartanGeometry
      (originalContentParabolic n mu hmu
        (central_signedContent_ne_zero s hpos mu hlen hform))
      (originalNativeCompactWeightData n)
      (originalContentBottomLayerCartan n mu hmu
        (central_signedContent_ne_zero s hpos mu hlen hform))
      (originalNativeCompactWeight n (fun i ↦ (signedContent mu i : ℂ))) := by
  let hc := central_signedContent_ne_zero s hpos mu hlen hform
  refine {
    realSplit := centralRegularRealSplit s hs
    split_noncompact := centralRegularRealSplit_theta s hs
    split_in_levi := centralRegularSplit_in_actual_Levi s hs hpos mu hmu hlen hform
    cartan := centralCommonCartan s hs
    isCartan := inferInstance
    cartan_eq := centralCommonCartan_eq_actual_Levi_inf s hs hpos mu hmu hlen hform
    thetaCartan := centralCommonCartan_theta s hs mu hlen hform
    theta_include := fun H ↦ centralCommonCartan_theta_include s hs mu hlen hform H
    theta_involutive := centralCommonCartan_theta_involutive s hs mu hlen hform
    split_central := fun X H hθ ↦
      centralCommonCartan_split_central s hs mu hlen hform X H hθ
    compactLift := centralCommonCartan_compactLift s hs
    compactLift_include := fun H ↦ centralCommonCartan_compactLift_include s hs H
    ordinary_roots_real := fun beta H hH ↦
      centralOrdinaryRoots_real_on_regularSplit s hs beta H hH
    exact_parameter_parabolic := fun beta ↦
      originalContent_exact_parameter_parabolic n mu hmu hc beta }

end ClassicalFPP.SectionFour
