import ClassicalFPP.SectionEightRetainedWeights
import ClassicalFPP.SectionEightOrdinaryCoordinates

/-! The two Cartan maps for a retained interval. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.Retains

variable {A g B A₁ g₁ : Type}
  [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  {P₁ : CartanPair A₁ g₁} {D₁ : CompactWeightData P₁}
  {n d : ℕ} {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2} {t : ℤ}
  (L : Retains (Sites.ofWeight m hm hp) d t)
  (C : StarCoordinates D n) (C₁ : StarCoordinates D₁ d) (U : BottomLayerCartan D Q)
  {z : Fin d → ℝ} (T : DiagonalChamber C₁ z)

local notation "H₁" => L.compactRestriction C C₁
local notation "A₀" i:arg => C.coords.symm (Pi.single (L.index i) 1)
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

/-- The inclusion of the retained directions, extended by zero. -/
def axisInclusion : T.cartan.h →ₗ⁅ℂ⁆ Q.C.h where
  toLinearMap := ∑ i, (T.basis i).smulRight (U.includeCompact (A₀ i))
  map_lie' {X Y} := by
    rw [LieModule.IsTrivial.trivial, LieModule.IsTrivial.trivial,
      LinearMap.toFun_eq_coe, map_zero]

/-- Projection retains the coordinates of the interval in their original order. -/
def axisProjection : Q.C.h →ₗ⁅ℂ⁆ T.cartan.h where
  toLinearMap := T.embed.toLinearEquiv.toLinearMap.comp
    (C₁.coords.symm.toLinearMap.comp (LinearMap.pi (fun i ↦ C.fullBasis U (L.index i))))
  map_lie' {X Y} := by
    rw [LieModule.IsTrivial.trivial, LieModule.IsTrivial.trivial,
      LinearMap.toFun_eq_coe, map_zero]

local notation "inc₀" => L.axisInclusion C C₁ U T
local notation "pr₀" => L.axisProjection C C₁ U T

theorem axisInclusion_apply (x : T.cartan.h) :
    (inc₀) x = ∑ i, T.basis i x • U.includeCompact (A₀ i) := by
  change (∑ i, (T.basis i).smulRight (U.includeCompact (A₀ i))) x = _
  simp only [LinearMap.sum_apply,LinearMap.smulRight_apply]

theorem axisInclusion_coordinate (i : Fin d) :
    (inc₀) (T.coordinateElement i) = U.includeCompact (A₀ i) := by
  rw [L.axisInclusion_apply]
  simp [T.basis_coordinate,ite_smul]

theorem axisProjection_apply (H : D.h) :
    (pr₀) (U.includeCompact H) = T.embed ((H₁) H) := by
  change T.embed (C₁.coords.symm (fun i ↦ C.fullBasis U (L.index i) (U.includeCompact H))) = _
  simp only [C.fullBasis_include,compactRestriction]

theorem restrict_parameter (ψ : Module.Dual ℂ Q.C.h) (i : Fin d) :
    T.basis.repr (ψ.comp (inc₀).toLinearMap) i = (C.fullBasis U).repr ψ (L.index i) := by
  rw [T.repr_coordinate,← C.repr_restrict]
  simp only [StarCoordinates.basis,Module.Basis.dualBasis_repr,Module.Basis.coe_ofEquivFun]
  change ψ ((inc₀) (T.coordinateElement i)) = ψ (U.includeCompact (A₀ i))
  rw [L.axisInclusion_coordinate]

end ClassicalFPP.SectionEight.Retains
