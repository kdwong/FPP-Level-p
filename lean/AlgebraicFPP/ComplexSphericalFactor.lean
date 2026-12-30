import AlgebraicFPP.CompactTypeIndex
import ClassicalFPP.SectionNineFactorIndex

noncomputable section
open Representation Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace ClassicalFPP.SectionNine
open RationalComodule

open ABPTV Langlands.HarishChandra
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
    {Γ : PairConjugation P} {J : HC.{0} R.pair} (K : CompactRealization A)
variable {B k : Type} [CommRing B] [HopfAlgebra ℝ B] [LieRing k] [LieAlgebra ℂ k]
    {P₀ : GKCoordinates (ℂ ⊗[ℝ] B) k} {R₀ : P₀.Presentation}
    {Γ₀ : PairConjugation P₀} {Z : HC.{0} R₀.pair} {θ : CompactType B}

include K in
/-- For a complex factor it suffices to use the spherical result of
Dong and Wong on the compact adjoint type, followed by the multiplicity
inequality of Vogan. Here the former is expressed on the full isotypic
component and the latter on the two spaces of intertwiners. -/
theorem IndexComparison.of_complex_vector
    {B₀ : (inCoordinates (P := P₀) R₀ Z).InvariantHermitianForm Γ₀}
    (F : Factor) {a : ℝ} (hk : F.kind = .complex a)
    (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ) (τ : CompactType A)
    (hJ : CategoryTheory.Simple J) (hH : H.toForm.Nondegenerate)
    (hs : ∃ v : J.obj.V, (∀ k, J.obj.compactAction k v = v) ∧ 0 < (H.toForm v v).re)
    (hadj : ∀ i : Fin F.n, 2 < F.ν i.castSucc - F.ν i.succ →
      ∃ v ∈ τ.isotypic (inCoordinates R J).coaction, (H.toForm v v).re < 0)
    (hv : ∀ r, NegativeIndexAtLeast H.toForm J.obj.compactAction (R.action τ.action) r →
      NegativeIndexAtLeast B₀.toForm Z.obj.compactAction (R₀.action θ.action) r) :
    IndexComparison R₀ Z B₀ θ F :=
  .adjoint hk R J τ H hJ hH hs
    (fun i hi ↦ (compact_type_negative_index K hΓ H τ).mpr (hadj i hi)) hv

end ClassicalFPP.SectionNine
