import SharedGK.Modules.Basic
import AlgebraicFPP.StarLeviGeometry
import AlgebraicFPP.OrthogonalCutCover
import AlgebraicFPP.OrthogonalCartanFactor
import ClassicalFPP.SectionEightRetainedPolarization
import ClassicalFPP.SectionEightPolarizedWeightData

/-! The real factor of the retained interval and its compact weights. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n d : ℕ} {t : ℤ}
  {ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)} {X : HC.{0} (ambient P ha)}
  {C : StarCoordinates D n} {μ : CompactType A}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}

local notation "E" => ambientPresentation P ha
local notation "S" => Sites.ofWeight m hm hp

open CompactFactor SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]
  (K : CompactRealization A) (hk : ∀ a : ℂ ⊗[ℝ] A, a * a = a → a = 0 ∨ a = 1)
  (hD : D.HasKillingNorm)
  (L : Longest (Sites.ofWeight m hm hp) d t) (U : BottomLayerCartan D Q)
  (O : OrthogonalCut Q C.phi (Set.range L.toRetains.doubleIndex))
local notation "j₀" => Retains.doubleIndex (Longest.toRetains L)
local notation "s₀" => Set.range (j₀)
local notation "H₀" => ((ProperThetaStableParabolic.grading Q) : ℂ ⊗[ℝ] g)
local notation "φ" => StarCoordinates.phi C
local notation "B₁" => block (φ) (s₀) (H₀)
local notation "B₂" => block (φ) (s₀)ᶜ (H₀)
local notation "U₁" => summandTangents Q (φ) (s₀)
local notation "U₂" => summandTangents Q (φ) (s₀)ᶜ
local notation "A₁" => coordinate (U₁)
local notation "A₂" => coordinate (U₂)
local notation "o₀" => SectionEight.opposite (n := d)
local notation "SO" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (o₀))

variable {l : Type} [LieRing l] [LieAlgebra ℝ l] [FiniteDimensional ℝ l]
  [IsSemisimple ℝ l] [IsKilling ℂ (ℂ ⊗[ℝ] l)]

include K hk hD O in
/-- Extension by zero of a compatible real factor gives the required
product covering of the actual Levi, with normalized compact weights. -/
theorem residual_cover_of_real_factor
    (θ : l ≃ₗ⁅ℝ⁆ l) (ht : IsCartanInvolution θ)
    (e : (ℂ ⊗[ℝ] l) ≃ₗ⁅ℂ⁆ (B₁))
    (ψ : (ℂ ⊗[ℝ] l) ≃ₗ⁅ℂ⁆ (SO))
    (he : ∀ x, (e (complexificationLieEquiv θ x)).val =
      complexificationLieEquiv P.theta (e x).val)
    (hc : ∀ x, (e (complexificationConjugation l x)).val =
      complexificationConjugation g (e x).val)
    (hm : ∀ x, ExtendsBlock (j₀) (ψ x).val (C.phi (e x).val).val) :
    HasResidualCover C L U := by
  let K₁ := compact K (U₁)
  obtain ⟨P₁,R₁,hP₁,hθ,hi⟩ := O.cartan_factor K U.realAdjoint hk θ e ht he hc
  letI := R₁
  let f := (block (φ) (s₀) (H₀)).incl.comp e.toLieHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨E₁,hE⟩ := L.toRetains.polarization C hD P₁ ψ f hf hm (by rw [hθ]; exact he) hc
  obtain ⟨D₁,C₁,hD₁,hC⟩ := E₁.weight_data K₁.algebraicPoints (generated_connected (U₁))
  obtain ⟨N,R₂,γ₂,K₂,γ,T,hγ,hN,hT⟩ := O.cover K U.realAdjoint hk
    (P₁.pairCoordinatesConjugation hP₁) e rfl hc hi
  refine ⟨(A₁),l,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,finite_type (U₁),
    P₁,R₁,D₁,C₁,K₁,hP₁,(A₂),(B₂),inferInstance,inferInstance,inferInstance,
    inferInstance,N,R₂,γ₂,K₂,γ,T,hγ,hD₁,generated_connected (U₁),generated_connected (U₂),
    hN,?_⟩
  intro x
  change ExtendsBlock (j₀) (C₁.phi x).val (C.phi (T.lie (x,0)).val).val
  rw [hT,hC,hE]
  change ExtendsBlock (j₀) (ψ x).val (C.phi ((e x).val + 0)).val
  rw [add_zero]
  exact hm x

end ClassicalFPP.ABPTV
