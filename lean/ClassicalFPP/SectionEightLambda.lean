import ClassicalFPP.SectionEightSignedDominance

/-! Identification of the projected weight with the signed content. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
namespace StarCoordinates
variable (C : StarCoordinates D n)
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)

variable [Nontrivial (Fin n)]

theorem signed_normal {S : Sites (Fin n)} (ho : StrictAnti S.val)
    (hz : T.Dominant (fun _ ↦ True) (C.weight S.val)) {q : Module.Dual ℂ D.h}
    (hq : T.Dominant (fun _ ↦ True) q) :
    let p := realCoordinateWeightMap C.basis S.signedContent
    0 ≤ D.weightForm (p - q) (C.weight S.val - T.rho (fun _ ↦ True) - p) := by
  intro p
  have hn := normal_inequality C.basis S D.weightForm (C.sign T) p q
    ((C.dominant_iff T q).mp hq).2.2 (C.signed_wall T) (C.signed_away T hz)
  have he : C.weight S.val - T.rho (fun _ ↦ True) - p =
      (1/2 : ℝ) • ((∑ t ∈ pairs n, sumRoot C.basis (sumPolarity S) t) -
        ∑ t ∈ pairs n, sumRoot C.basis (C.sign T) t) := by
    unfold p
    rw [signed_weight C.basis S ho,weight,C.full_rho T,
      show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,ofReal_scalar,smul_add,smul_add,smul_sub]
    abel
  rw [he,map_smul,smul_eq_mul]
  exact mul_nonneg (by norm_num) hn

theorem signed_projection {S : Sites (Fin n)} (ho : StrictAnti S.val)
    (hz : T.Dominant (fun _ ↦ True) (C.weight S.val)) {q : Module.Dual ℂ D.h}
    (hp : T.IsProjection (fun _ ↦ True) (C.weight S.val - T.rho (fun _ ↦ True)) q) :
    q = realCoordinateWeightMap C.basis S.signedContent := by
  let p := realCoordinateWeightMap C.basis S.signedContent
  apply nearest_of_normal D.weightForm D.symmetric D.positive _ p q
    (hp.2 p (C.signed_dominant T ho hz))
  exact C.signed_normal T ho hz hp.1

/-- The formula for $λ_a$ on both lattices, including zero and repeated absolute sites.
The weight $m$ is twice the highest weight. -/
theorem lambda_eq {m : Fin n → ℤ} (hm : Antitone m) (hp : ∀ i j, m i % 2 = m j % 2)
    {q : Module.Dual ℂ D.h} (hq : T.IsLambdaA (C.weight m) q) :
    q = realCoordinateWeightMap C.basis (Sites.ofWeight m hm hp).signedContent := by
  rw [BottomLayerCartan.IsLambdaA,C.shifted_weight hm hp] at hq
  exact C.signed_projection T (Sites.ofWeight_strictAnti hm hp) hq.1 hq.2

end StarCoordinates
end ClassicalFPP.SectionEight
