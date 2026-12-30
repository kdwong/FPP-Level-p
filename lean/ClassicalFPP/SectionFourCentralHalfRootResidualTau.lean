import ClassicalFPP.SectionFourCentralResidualRootScalar
import ClassicalFPP.OrdinaryHalfRootDeterminant
import ClassicalFPP.OrdinaryCompactPointRestriction

/-! The actual compensating character is trivial on the residual
sign subgroup, for every allowed SR--V half-root choice. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct BigOperators
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ} (hpos : 0 < s)
    (mu : Fin n → ℤ) (hmu : Antitone mu) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "P" => originalSymplecticCartanPair n

theorem pairedFiber_identity_of_point
    (pO : (O) →ₐ[ℂ] ℂ) (U : centralOrdinaryCompactFiberGroups s hs ℂ)
    (hU : centralOrdinaryCompactComplexFiberPoint s hs U = pO)
    (hpaired : ∀ q : Fin (n - s), q.val < s →
      (centralOrdinaryComplexFiberCoefficient s hs q).map pO = 1)
    (q : Fin (n - s)) (hq : q.val < s) : (U q).val = 1 := calc
  _ = (centralOrdinaryComplexFiberCoefficient s hs q).map
      (centralOrdinaryCompactComplexFiberPoint s hs U) :=
    (centralOrdinaryComplexFiberPoint_coefficient s hs U q).symm
  _ = (centralOrdinaryComplexFiberCoefficient s hs q).map pO :=
    congrArg (fun f : (O) →ₐ[ℂ] ℂ ↦
      (centralOrdinaryComplexFiberCoefficient s hs q).map f) hU
  _ = 1 := hpaired q hq

theorem pairedAxis_sign_one
    (U : centralOrdinaryCompactFiberGroups s hs ℂ)
    (hplanes : ∀ q : Fin (n - s), q.val < s → (U q).val = 1)
    (i : Fin n) (hi : i.val < s ∨ n - s ≤ i.val) :
    (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (U q).val)).diag i = 1 := by
  apply centralFiberAssembly_paired_diagonal s hs _ hplanes i
  rcases hi with hi | hi
  · have hlt : i.val < n - s := by omega
    simpa only [centralSplitAxis, dif_pos hlt] using hi
  · have hlt : ¬i.val < n - s := by omega
    simp only [centralSplitAxis, dif_neg hlt, Fin.val_rev]
    omega

private local instance (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    J.leviPair.Presentation := J.leviPresentation
private local instance (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T)) :
    J.cartanPair.Presentation := J.cartanPresentation

private theorem residualRoot_scalar_along_cartan
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (houter : J.data.outer.parabolicData.compact.coordinate =
      centralOriginalOrdinaryComplexRestriction s hs)
    (p : (T) →ₐ[ℂ] ℂ) (U : centralOrdinaryCompactFiberGroups s hs ℂ)
    (hU : centralOrdinaryCompactComplexFiberPoint s hs U =
      p.comp J.data.cartan.compact.coordinate.toAlgHom)
    (hplanes : ∀ q : Fin (n - s), q.val < s → (U q).val = 1)
    (F : (centralCommonCartan s hs).root ≃
      {v : Fin n → ℤ // v ∈ integerSymplecticRootSet n})
    (hF : ∀ (beta : (centralCommonCartan s hs).root) (H : centralCommonCartan s hs),
      beta.1 H = integerCoordinateFunctional (centralCommonCartanCoordinates s hs) (F beta).val H)
    (beta : (centralCommonCartan s hs).root)
    (v : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ)
    (hv : v ∈ rootSpace (centralCommonCartan s hs)
      (beta.1 : centralCommonCartan s hs → ℂ)) :
    atPoint (p.comp J.cartanRestriction.toAlgHom) (P).adjoint v =
      integerRootSignValue
        (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (U q).val)).diag
        (F beta).val • v := by
  let pO := p.comp J.data.cartan.compact.coordinate.toAlgHom
  have hU' : centralOrdinaryCompactComplexFiberPoint s hs U = pO := hU
  calc
    atPoint (p.comp J.cartanRestriction.toAlgHom) (P).adjoint v =
        atPoint pO (centralOriginalOrdinaryAmbientPair s hs).adjoint v :=
      J.outerRestriction_pointAction (centralOriginalOrdinaryComplexRestriction s hs) houter p v
    _ = atPoint (centralOrdinaryCompactComplexFiberPoint s hs U)
        (centralOriginalOrdinaryAmbientPair s hs).adjoint v :=
      congrArg (fun f : (O) →ₐ[ℂ] ℂ ↦
        atPoint f (centralOriginalOrdinaryAmbientPair s hs).adjoint v) hU'.symm
    _ = _ := centralResidualCompact_root_scalar s hs U hplanes F hF beta v hv

/-- The determinant character used in the actual SR--V coefficient
has value one at every point whose paired-plane matrices are identities.
The full rational compact action and every finite component are retained. -/
theorem centralHalfRoot_tau_residual_point
    (J : OrdinaryInduction.SRV.InductionGeometry (G) (O) (T))
    (houter : J.data.outer.parabolicData.compact.coordinate =
      centralOriginalOrdinaryComplexRestriction s hs)
    (K : OrdinaryInduction.SRV.HalfRootData J) (p : (T) →ₐ[ℂ] ℂ)
    (hpaired : ∀ q : Fin (n - s), q.val < s →
      (centralOrdinaryComplexFiberCoefficient s hs q).map
        (p.comp J.data.cartan.compact.coordinate.toAlgHom) = 1) :
    p ((OrdinaryInduction.SRV.HalfRootData.tau (g₀ := LieAlgebra.Symplectic.sp (Fin n) ℝ) («O» := (O)) («T» := (T)) («G» := (G)) (I := J) K).value : T) = 1 := by
  let pO := p.comp J.data.cartan.compact.coordinate.toAlgHom
  obtain ⟨U, hU⟩ := centralOrdinaryCompactComplexFiberPoint_surjective s hs pO
  have hplanes : ∀ q : Fin (n - s), q.val < s → (U q).val = 1 :=
    pairedFiber_identity_of_point s hs pO U hU hpaired
  let eps := (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (U q).val)).diag
  have hsquare (i : Fin n) : eps i ^ 2 = 1 :=
    centralFiberAssembly_diagonal_square s hs U hplanes i
  have heps : ∀ i : Fin n, i.val < s ∨ n - s ≤ i.val → eps i = 1 :=
    pairedAxis_sign_one s hs U hplanes
  obtain ⟨F, hF⟩ := centralCommon_exists_rootIntegerEquiv s hs
  calc
    p ((OrdinaryInduction.SRV.HalfRootData.tau (g₀ := LieAlgebra.Symplectic.sp (Fin n) ℝ) («O» := (O)) («T» := (T)) («G» := (G)) (I := J) K).value : T) = ∏ beta : K.chosen,
        integerRootSignValue eps (F beta.val).val := by
      apply OrdinaryInduction.SRV.HalfRootData.tau_atPoint_eq_prod (g₀ := LieAlgebra.Symplectic.sp (Fin n) ℝ) («O» := (O)) («T» := (T)) («G» := (G)) (I := J) K p
      intro beta v hv
      exact residualRoot_scalar_along_cartan s hs hpos mu hmu hlen hform
        J houter p U hU hplanes F hF beta.val v hv
    _ = 1 := centralHalfRoot_sign_product_one
      s hs hpos mu hmu hlen hform K F hF eps hsquare heps

end ClassicalFPP.SectionFour
