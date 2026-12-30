import AlgebraicFPP.OrthogonalCutFactor
import AlgebraicFPP.CompactLeviConnected

/-! A product cover from an orthogonal grading decomposition. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "G" => WithConv (A →ₐ[ℝ] ℝ)

open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type} [Fintype J] [DecidableEq J] {o : J → J}
  {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {F : Type} [CommRing F] [HopfAlgebra ℂ F] {Q : ProperThetaStableParabolic P F}
  {φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix o)}
  {s : Set J}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "H" => ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "σ" => complexificationConjugation g

open ABPTV
namespace OrthogonalCut
local notation "U₁" => summandTangents Q φ s
local notation "U₂" => summandTangents Q φ sᶜ
local notation "L₁" => block φ s (H)
local notation "L₂" => block φ sᶜ (H)
local notation "A₁" => coordinate (U₁)
local notation "A₂" => coordinate (U₂)

variable (C : OrthogonalCut Q φ s)
  [P.pairCoordinates.Presentation] (K : CompactRealization A)
  (hP : P.AdjointDefinedOverReal)
  (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)

open SectionFour SectionSeven
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Q.ambientPair.Presentation]
  {k : Type} [LieRing k] [LieAlgebra ℂ k] [FiniteDimensional ℂ k]
  {M : GKCoordinates (ℂ ⊗[ℝ] coordinate (summandTangents Q φ s)) k} [R₁ : M.Presentation]
  (γ₁ : PairConjugation M) (e : k ≃ₗ⁅ℂ⁆ block φ s Q.grading.val)

include C K hk in
/-- The actual Levi covering. The first summand may be written in
any isomorphic coordinates respecting its real form and compact inclusion.
The complementary algebraic pair is constructed here. -/
theorem cover
    (hγ : γ₁.coordinate = CoordinateConjugation.complexification (A₁))
    (hr : ∀ x, (e (γ₁.lie x)).val = σ (e x).val)
    (ht : ∀ D, (e (M.inclusion D)).val =
      P.inclusion (coordinateTangentMap (restrict (U₁)) D)) :
    ∃ (N : GKCoordinates (ℂ ⊗[ℝ] A₂) (L₂)) (_ : N.Presentation)
      (γ₂ : PairConjugation N) (_ : SectionFive.CompactRealization γ₂)
      (γ : PairConjugation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (g := k × (L₂))
        (productPairCoordinates M N))
      (T : PairCover (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (h := k × (L₂))
        (Q := productPairCoordinates M N) (Q.leviPairConjugation hP) γ),
      ProductConjugationCompatibility (Q₁ := M) (Q₂ := N) γ₁ γ₂ γ ∧ Function.Injective N.inclusion ∧
      ∀ (x : k) (y : L₂), (T.lie (x,y)).val = (e x).val + y.val := by
  letI : Algebra.FiniteType ℂ F := finiteType_levi Q
  obtain ⟨N,R₂,γ₂,hi₂,hγ₂,hσ₂⟩ := C.complement.factor K hP hk
  letI := R₂
  obtain ⟨a⟩ := levi_map Q φ s
  obtain ⟨b⟩ := levi_map Q φ sᶜ
  let j := LieEquiv.ofBijective (join φ s (H) Q.l (mem_levi Q) e)
    (join_bijective φ s (H) Q.l (mem_levi Q) e C.involutive C.opposite
      C.eigenvalue C.diagonal C.separate)
  have hj (x : k) (y : L₂) : (j (x,y)).val = (e x).val + y.val := rfl
  have he (x : k) (y : L₂) : j (γ₁.lie x,γ₂.lie y) =
      (Q.leviPairConjugation hP).lie (j (x,y)) := by
    apply Subtype.ext
    change (j (γ₁.lie x,γ₂.lie y)).val = σ (j (x,y)).val
    rw [hj,hj,hr,hσ₂,map_add]
  have hi (D E) : j (M.inclusion D,N.inclusion E) =
      Q.leviPair.inclusion (coordinateTangentMap a.hom D) +
        Q.leviPair.inclusion (coordinateTangentMap b.hom E) := by
    apply Subtype.ext
    change (j _).val = (Q.leviPair.inclusion (coordinateTangentMap a.hom D)).val +
      (Q.leviPair.inclusion (coordinateTangentMap b.hom E)).val
    rw [hj,ht,hi₂,levi_factor_inclusion a,levi_factor_inclusion b]
  obtain ⟨γ,T,hc,hj'⟩ := (C.splits K hP hk).pair_cover K a b Q.restriction_surjective
    (Q.compactLevi_connected hk) (Q.leviPairConjugation hP) γ₁ γ₂ hγ hγ₂
    (Q.compactLeviCoordinateConjugation_apply hP) j he hi
  refine ⟨N,R₂,γ₂,real_family (compact K (U₂)) γ₂ hγ₂,γ,T,hc,R₂.injective,fun x y ↦ ?_⟩
  rw [hj']
  exact hj x y

end OrthogonalCut

end ClassicalFPP.CompactFactor
