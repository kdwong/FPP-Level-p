import AlgebraicFPP.SpinLeviObstruction
import AlgebraicFPP.OrthogonalPlaneSigns
import AlgebraicFPP.IntegralBlockFactors

/-! A necessary condition on the rotation kernel in the integral branch of §6. -/
noncomputable section
open Langlands.HarishChandra Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {X : HC.{0} ρ.pair} {μ : CompactType A} {w : Dual ℂ D.h}
  {h23 : ABPTV.Theorem23Statement P}

/-- The specified axis belongs to an isolated rank-one factor for each
proper grading allowed by this lowest type. -/
def IsolatedAxis (D : CompactWeightData P) (X : HC.{0} ρ.pair) (μ : CompactType A)
    (w : Dual ℂ D.h) (H : D.h) : Prop :=
  ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
    [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q) (I : ABPTV.BottomLayerInput C X),
      I.lowestType = μ → I.weight = w → RankOneAxis (C.tangent H)

variable {A' g' : Type} [CommRing A'] [HopfAlgebra ℝ A'] [LieRing g'] [LieAlgebra ℝ g']
  [FiniteDimensional ℝ g'] [IsSemisimple ℝ g'] [IsKilling ℂ (ℂ ⊗[ℝ] g')]
  {P' : CartanPair A' g'} [P'.pairCoordinates.Presentation] {D' : CompactWeightData P'}
  {r : D.h →ₗ[ℂ] D'.h} {w' : Dual ℂ D'.h} {hr : P'.AdjointDefinedOverReal}
  {J : Representations.{0} P'.pairCoordinates}

theorem RetainedFactor.obstruction {ι : Type} {b : Basis ι ℂ D.h} (R : SpinTorus D b)
    (hz : R.z ≠ Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A))
    (i j : ι) (hi : r (b i) = 0) (hj : r (b j) ≠ 0)
    (ha : IsolatedAxis D X μ w (b j)) (F : RetainedFactor D X μ w h23 D' r w' hr J) :
    False := by
  cases F with
  | whole => exact b.ne_zero i hi
  | product I hμ hw L real irr σ S =>
    exact productCartan_obstruction R _ L.coordinates hz i j hi hj (ha _ I hμ hw) S

variable {m n ε δ : ℕ} {b : Basis (Fin m ⊕ Fin n) ℂ D.h}
    (R : SpinTorus D b) (s : PlaneSigns m n ε δ)
    {α : Weight m} {β : Weight n}

local notation "E" => s.basis b.dualBasis

theorem IntegralDatum.OrdinarySeries.obstruction {M : IntegralDatum}
    (hz : R.z ≠ Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A))
    (i : Fin m) (hi : i.val < m - zeroLength α)
    (j : Fin (retainedRank β (zeroLength α) ε δ))
    (ha : IsolatedAxis D X μ (integralRows E α β)
      (b (.inr (tailIndex (retained_le β (zeroLength α) ε δ) j))))
    (d : M.OrdinarySeries E X μ h23 α β ε δ) : False := by
  cases d with
  | positioned N Z κ S E' hP h24 hsep hc hK hZ hproj hspan hinter D₁ G Y D' e' X₁ X₂ hr
      left right large small r cartan J₀ base _ deform =>
    rcases base with F | hb
    case inr =>
      apply hz
      apply hb b R (.inl i)
      · intro k hk
        rw [PlaneSigns.apply]
        simp [hk, Ne.symm hk]
      rw [PlaneSigns.apply]
      simp only [PlaneSigns.units,Sum.elim_inl,RowSigns.unit]
      split <;> simp [Units.smul_def]
    apply F.obstruction R hz (.inl i) (.inr (tailIndex (retained_le β (zeroLength α) ε δ) j)) _ _ ha
    · apply (Module.evalEquiv ℂ D'.h).injective
      apply e'.ext
      rintro (k | k)
      · change e' (.inl k) _ = e' (.inl k) 0
        have hne : tailIndex (SectionFive.zeroLength_le α) k ≠ i := by
          intro h
          have hh := congrArg Fin.val h
          change m - zeroLength α + k.val = i.val at hh
          omega
        rw [cartan.1,PlaneSigns.apply,map_zero]
        simp [Ne.symm hne]
      · change e' (.inr k) _ = e' (.inr k) 0
        rw [cartan.2,PlaneSigns.apply,map_zero]
        simp
    · intro h
      have he := cartan.2 j (b (.inr (tailIndex (retained_le β (zeroLength α) ε δ) j)))
      rw [h,map_zero,PlaneSigns.apply] at he
      simp [Units.smul_def] at he
      exact Units.ne_zero _ he.symm

#print axioms IntegralDatum.OrdinarySeries.obstruction

end ClassicalFPP.SectionSix
