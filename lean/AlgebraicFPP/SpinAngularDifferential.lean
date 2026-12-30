import AlgebraicFPP.SpinVariationEvaluation
import AlgebraicFPP.SpinEndSpectrum
import AlgebraicFPP.DualPlaneSpectrum

/-! The circle differential on a compact type in the original pair. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule ClassicalFPP.CompactFactor
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.SignedOrder
open SectionSix Axes

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (K : ABPTV.CompactRealization A) (τ : CompactType A)
  {X : Representations.{0} P.pairCoordinates}

local notation "κ" => K.complexPoints
local notation "δ" => typeAt κ τ
local notation "Pl" m:max => {ij : Fin m × Fin m // ij.1 ≠ ij.2}

theorem compact_type_differential
    (j : (δ).IntertwiningMap (compactAt κ X))
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (v : Fin τ.dim → ℂ) :
    X.action (P.inclusion D) (j v) = j (infinitesimal τ.action D v) := by
  letI := τ.action
  letI := X.coaction
  obtain ⟨i,rfl⟩ := (restrictionHomEquiv (κ) K.separating τ.action X.coaction).surjective j
  change X.action (P.pairCoordinates.inclusion D) (i v) = i (infinitesimal τ.action D v)
  rw [X.differential]
  change LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A) D) (X.coaction.coact (i v)) = _
  rw [← show i.toLinearMap.rTensor (ℂ ⊗[ℝ] A) (τ.action.coact v) = X.coaction.coact (i v)
      from LinearMap.congr_fun i.map_coact v]
  exact LinearMap.tensorComponent_map (tangentFunctional (ℂ ⊗[ℝ] A) D)
    i.toLinearMap LinearMap.id (τ.action.coact v)

variable {n c : ℕ}
  (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))

/-- The generator of a simultaneous rotation in the two compact factors. -/
def exchangeAngularElement (P : CartanPair A g) (p : Pl n) (q : Pl c) : ℂ ⊗[ℝ] g :=
  Complex.I • (P.inclusion (D (.inl p)) + P.inclusion (D (.inr q)))

theorem exchange_angular_weight (p : Pl n) (q : Pl c)
    (j : (δ).IntertwiningMap (compactAt κ X)) {v : Fin τ.dim → ℂ} {z : ℂ}
    (hv : angularGenerator D τ.action p q v = z • v) :
    X.action (exchangeAngularElement D P p q) (j v) = z • j v := by
  rw [exchangeAngularElement,map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,
    compact_type_differential K τ j,compact_type_differential K τ j]
  rw [← map_add,← map_smul,← angularGenerator_apply,hv,map_smul]

theorem short_angular_weight (p : Pl n)
    (j : (δ).IntertwiningMap (compactAt κ X)) {v : Fin τ.dim → ℂ} {z : ℂ}
    (hv : endGenerator D τ.action p v = z • v) :
    X.action (Complex.I • P.inclusion (D (.inl p))) (j v) = z • j v := by
  rw [map_smul,LinearMap.smul_apply,compact_type_differential K τ j,← map_smul]
  exact (congrArg j hv).trans (map_smul j z v)

end ClassicalFPP.SectionSeven.SignedOrder
